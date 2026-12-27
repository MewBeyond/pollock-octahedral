"""Build both papers in an empty directory. Uses Tectonic 0.17 and pypdf 6.21.4."""
import argparse
import os
from pathlib import Path
import re
from shutil import copyfile
from subprocess import PIPE, STDOUT, run
from tempfile import TemporaryDirectory

from audit import require

ROOT = Path(__file__).resolve().parents[1]
SOURCES = [ROOT / "paper" / "octahedral.tex", ROOT / "companion" / "checking.tex"]
DIAGNOSTIC = re.compile(r"warning:|error:|overfull|underfull|missing character|^!|"
                        r"undefined (?:references|citations)|multiply defined", re.I | re.M)


def map_credit(source):
    """Map the six Adobe-GB1 CIDs used in the Fandol Song credit line."""
    from pypdf import PdfReader, PdfWriter
    from pypdf.generic import DecodedStreamObject, NameObject

    out = source.with_suffix(".unicode.pdf")
    original = PdfReader(source, strict=True)
    pdf = PdfWriter(clone_from=original)
    pdf.pdf_header = original.pdf_header
    glyphs = dict(zip((0x10AE, 0x10D0, 0x1042, 0x0C0F, 0x0E9B, 0x04EE), "由与一起完成"))
    mappings = "\n".join(f"<{i:04X}> <{ord(c):04X}>" for i, c in sorted(glyphs.items()))
    cmap = f"""/CIDInit /ProcSet findresource begin
12 dict begin
begincmap
/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def
/CMapName /Credit-UCS def
/CMapType 2 def
1 begincodespacerange
<0000> <FFFF>
endcodespacerange
6 beginbfchar
{mappings}
endbfchar
endcmap
CMapName currentdict /CMap defineresource pop
end
end
"""
    pages = set()
    for index, page in enumerate(pdf.pages):
        for ref in page["/Resources"]["/Font"].values():
            font = ref.get_object()
            if "FandolSong-Regular" not in font.get("/BaseFont", ""):
                continue
            pages.add(index)
            if "/ToUnicode" not in font:
                cid = font["/DescendantFonts"][0].get_object()["/CIDSystemInfo"]
                require(cid["/Ordering"] == "GB1" and font["/Encoding"] == "/Identity-H",
                        "unexpected Chinese font")
                stream = DecodedStreamObject()
                stream.set_data(cmap.encode("ascii"))
                font[NameObject("/ToUnicode")] = pdf._add_object(stream)
    require(pages, "missing credit font")
    pdf.write(out)
    check = PdfReader(out, strict=True)
    require(len(pdf.pages) == len(check.pages), "page count changed")
    for before, after in zip(original.pages, check.pages):
        require(before.get_contents().get_data() == after.get_contents().get_data(),
                "page content changed")
    text = "".join(check.pages[i].extract_text() for i in sorted(pages))
    require("".join(text.split()).count("由Gemini4Neon与GPT-6.3Astra一起完成") == 1,
            "incorrect credit text")
    return out


def build(source, output):
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        env = dict(os.environ, SOURCE_DATE_EPOCH="0", TECTONIC_UNTRUSTED_MODE="1")
        if os.name == "nt" and "FONTCONFIG_FILE" not in env:
            config = folder / "fonts.conf"
            config.write_text(
                '<?xml version="1.0"?>\n'
                '<!DOCTYPE fontconfig SYSTEM "urn:fontconfig:fonts.dtd">\n'
                '<fontconfig><dir>WINDOWSFONTDIR</dir>'
                '<cachedir prefix="relative">font-cache</cachedir></fontconfig>\n',
                encoding="utf-8")
            env["FONTCONFIG_FILE"] = str(config)
        p = run(["tectonic", "--keep-logs", "-o", str(folder), source.name],
                cwd=source.parent, env=env, stdout=PIPE, stderr=STDOUT,
                encoding="utf-8", errors="replace")
        require(p.returncode == 0, p.stdout)
        log = (folder / (source.stem+".log")).read_text(encoding="utf-8", errors="replace")
        problems = [line for line in (p.stdout+"\n"+log).splitlines() if DIAGNOSTIC.search(line)]
        require(not problems, problems)
        printed = re.search(r"Output written on .*? \((\d+) pages?,", log)
        pdf = folder / (source.stem+".pdf")
        require(printed and pdf.is_file() and pdf.read_bytes().startswith(b"%PDF-"), "bad PDF")
        mapped = map_credit(pdf)
        if output:
            target = output / pdf.name
            require(not target.exists(), "output file already exists")
            copyfile(mapped, target)
        print("PASS", source.name, printed[1], "pages, verified text map, no TeX diagnostics", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="also write the PDFs into this directory")
    args = parser.parse_args()
    if args.output:
        args.output.mkdir(exist_ok=True, parents=True)
    for document in SOURCES:
        build(document, args.output)
