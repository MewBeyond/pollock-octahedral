// Independent test of the regular-form strategy of Chen Yanxi.
// Only the finite cover is checked here. The regularity input is mathematical.
// Compile as C++20 with signed 128-bit integers. No external input tables.
// Arguments select strips [a,b) inside [0,128); use 0 128 for the full test.
// Every initial box is partitioned into four on failure. A resource cutoff
// leaves a box unproved. At the final level such a failure is fatal.
#include <algorithm>
#include <array>
#include <bitset>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <string_view>
#include <vector>
using namespace std;
using i64 = int64_t;
using big = __int128_t;
using bits = uint64_t;
using tri = array<int,3>;
constexpr int B=17, D=31, K=5, J=8;
constexpr i64 R=i64(1)<<32;
constexpr bits all5=(bits(1)<<50)-1;
constexpr int power(int a,int b) { int r=1; while(b--)r*=a;return r; }
constexpr auto P=[] {
  array<i64,B+K+3> t{1};
  for(size_t i=1;i<t.size();i++) t[i]=t[i-1]*3;
  return t;
}();
void check(bool ok,int line) {
  if(!ok){ fprintf(stderr,"invariant failed on line %d\n",line);abort(); }
}
#define need(x) check((x),__LINE__)
inline big cube(i64 n) { return big(n)*n*n; }
inline int mod(i64 x,int m) { int y=int(x%m);return y<0 ? y+m : y; }
int inverse(i64 a,int m) {
  for(int i=0;i<m;i++) if(a*i%m==1%m)return i;
  need(false);return -1;
}

// Jones and Pall, Table I. Discard entries involving 7, and (1,12,36).
constexpr tri table[]={
  {1,1,1},{1,1,2},{1,1,3},{1,1,4},{1,1,5},{1,1,6},{1,1,8},
  {1,1,9},{1,1,12},{1,1,16},{1,1,24},{1,2,2},{1,2,3},{1,2,4},
  {1,2,5},{1,2,6},{1,2,8},{1,2,10},{1,2,16},{1,2,32},{1,3,3},
  {1,3,4},{1,3,6},{1,3,9},{1,3,10},{1,3,12},{1,3,18},{1,3,30},
  {1,3,36},{1,4,4},{1,4,6},{1,4,8},{1,4,12},{1,4,16},{1,4,24},
  {1,4,36},{1,5,5},{1,5,8},{1,5,10},{1,5,25},{1,5,40},{1,6,6},
  {1,6,9},{1,6,16},{1,6,18},{1,6,24},{1,8,8},{1,8,16},{1,8,24},
  {1,8,32},{1,8,40},{1,8,64},{1,9,9},{1,9,12},{1,9,24},{1,10,30},
  {1,12,12},{1,16,16},{1,16,24},{1,16,48},{1,24,24},{1,24,72},{1,40,120},
  {1,48,144},{2,2,3},{2,3,3},{2,3,6},{2,3,8},{2,3,9},{2,3,12},
  {2,3,18},{2,3,48},{2,5,6},{2,5,10},{2,5,15},{2,6,9},{2,6,15},
  {3,3,4},{3,3,8},{3,4,4},{3,4,12},{3,4,36},{3,8,8},{3,8,12},
  {3,8,24},{3,8,48},{3,8,72},{3,10,30},{3,16,48},{3,40,120},{5,6,15},
  {5,8,24},{5,8,40},{8,9,24},{8,15,24}
};
static_assert(size(table)==95);
template<size_t M> bitset<M> image(tri g) {
  bitset<M> old(1);
  for(int a:g){
    bitset<M> t, seen;
    for(int x=0;x<int(M);x++) {
      int r=int(i64(a)*x*x%M);
      if(!seen[r]) {seen.set(r); t |= (old<<r)|(old>>(M-r)); }
    }
    old=t;
  }
  return old;
}
template<int p,int k,size_t M>
auto lift(const bitset<M>& im,int h){
  // loc[p^i+a] iff *all* lifts of a mod p^i occur for h*g.
  constexpr int m=power(p,k);
  static_assert(M==m*power(p,p==2?4:2));
  bitset<M> scaled;
  for(int r=0;r<int(M);r++) if(im[r])scaled.set(i64(r)*h%M);
  bitset<2*m> loc;
  for(int s=m;s;s/=p){
    for(int a=0;a<s;a++){
      bool good=true;
      for(int r=a;r<int(M);r+=s)if(!scaled[r]){good=false;break;}
      loc[s+a]=good;
    }
  }
  return loc;
}

using Row=array<unsigned char,486>;
struct Factor {
  bitset<512> l2;
  bitset<486> l3;
  unsigned char l5;
};
struct Shape {
  tri f;
  int u, c;
  array<uint16_t,512> code;
};
vector<Shape> shapes;
vector<Row> rows;
map<Row,int> codes;
int intern(Row r) {
  auto [it,add]=codes.emplace(r,int(rows.size()));
  if(add)rows.push_back(r);
  need(rows.size()<65536);
  return it->second;
}
vector<int> quotients(int n) {
  vector<int> out;
  for(int a=1;a*a<=n;a++)if(n%(a*a)==0 && n/(a*a)<=360)out.push_back(n/(a*a));
  return out;
}
bool reduced = false;
// Retain the four families with proved regularity and integral transfers.
bool permitted(tri g) {
  static constexpr tri omit[]={{1,1,16},{1,2,32},{1,3,36},{1,4,16},{1,4,36},{1,8,32},{1,8,64},{1,16,16},{1,48,144},{1,6,16},{1,16,24},{2,3,48},{3,8,48},{1,5,25}};
  return find(begin(omit),end(omit),g)==end(omit);
}
void setup(){
  map<tri,vector<Factor>> candidates;
  need(intern({})==0);
  int included=0;
  for(auto g:table) {
    if(reduced && !permitted(g))continue;
    ++included;
    auto x=image<4096>(g);
    auto y=image<2187>(g);
    auto z=image<125>(g);
    for(int b=0;b<=K;b++) for(int d=0;d<=J;d++){
      int h=int(P[b])<<d;
      auto a1=quotients(g[0]*h),a2=quotients(g[1]*h),a3=quotients(g[2]*h);
      if(a1.empty()||a2.empty()||a3.empty())continue;
      Factor w{lift<2,8>(x,h),lift<3,5>(y,h),static_cast<unsigned char>(lift<5,1>(z,h).to_ulong()>>5)};
      if(!w.l5||!w.l2.any()||!w.l3.any())continue;
      for(int a:a1)for(int c:a2)for(int e:a3){
        tri f{a,c,e};
        sort(f.begin(),f.end());
        if(f[2]>16*f[0]||gcd(gcd(a,c),e)!=1)continue;
        candidates[f].push_back(w);
      }
    }
  }
  need(included==(reduced?81:95));
  for(auto& [f,L]:candidates){
    Shape t{f,f[0]+f[1]+f[2],int(cube(f[0])+cube(f[1])+cube(f[2])),{}};
    map<vector<int>,int> ids;
    for(int i=1;i<512;i++) {
      vector<int> pack;
      for(int z=0;z<int(L.size());z++) if(L[z].l2[i])pack.push_back(z);
      auto [it,add]=ids.emplace(pack,0);
      if(add){
        Row r{};
        for(int z:pack)for(int j=1;j<486;j++)if(L[z].l3[j])r[j]|=L[z].l5;
        it->second=intern(r);
      }
      t.code[i]=uint16_t(it->second);
    }
    shapes.push_back(t);
  }
  fprintf(stderr,"shapes %zu rows %zu\n",shapes.size(),rows.size());
}

// Pull back each subset of F5 to the 50 possible triples (sigma,H,L).
bits five[5][5][5][5][5][32];
void init5() {
  for(int v=1;v<5;v++) for(int q=1;q<5;q++) for(int u=0;u<5;u++)
  for(int c=0;c<5;c++) for(int j=0;j<5;j++){
    bits* f=five[v][q][u][c][j];
    int z=0, vi=inverse(v,5), qi=inverse(12*q,5);
    for(int s:{1,4})for(int h=0;h<5;h++)for(int l=0;l<5;l++){
      int i=mod(qi*(3*l*v+j*(s+6*h*h)-6*h*j*j*vi+2*j*j*j*vi*vi
                        -2*u*q*s-4*c*q*q*q*vi*vi),5);
      for(int a=0;a<32;a++)if((a>>i)&1) f[a]|=bits(1)<<z;
      ++z;
    }
    need(f[31]==all5);
  }
}

i64 iroot(big x) {
  if(x<=0)return 0;
  i64 t=i64(cbrt(double(x)));
  while(cube(t)>x)--t;
  while(cube(t+1)<=x)++t;
  need(cube(t)<=x && x<cube(t+1));
  return t;
}

struct Window {
  i64 lo,hi;
  const Shape *s;
  int d;
};
using Family=array<vector<Window>,B+1>;
Family windows(i64 y,i64 step,int maxb) {
  // j/v - Z must lie in [lo/R,hi/R]. Require u>0 and M<a^3(qW)^2.
  Family out;
  for(auto& s:shapes) {
    int a=s.f[0];
    for(int b=0;b<=maxb;b++){
      i64 q=P[b];
      int d=0;while((4LL<<d)<q*s.f[2])d++;
      for(;d<=D;d++){
        i64 w=q*(R>>d);
        big x=cube(y)-2*s.c*cube(w)-(big(1)<<46);
        if(x<0)continue;
        i64 lo=y-iroot(x);
        big z=cube(y+step)-(2*s.c+6*cube(a))*cube(w);
        i64 hi=min(y-1,y+step-(z<=0?0:iroot(z-1)+1));
        if(hi-lo<step)continue;
        need(0<lo && lo<=hi && hi<y);
        need(cube(y)-cube(y-lo)-2*s.c*cube(w)>=(big(1)<<46));
        need(cube(y+step)-cube(y+step-hi)<=(2*s.c+6*cube(a))*cube(w));
        out[b].push_back({lo,hi,&s,d});
      }
    }
  }
  return out;
}

struct Band {
  i64 lo,hi;
  const Shape* s;
  int d;
};
using Bands=array<vector<Band>,B+1>;
Bands bands(const Family& rows0, i64 z,i64 step,int maxb) {
  Bands out;
  for(int b=0;b<=maxb;b++){
    for(auto& [lo,hi,s,d]:rows0[b]){
      i64 t=R>>d;
      i64 l=(lo+z+step+t-1)/t, h=(hi+z)/t;
      l+=mod(2*s->u-l,4);
      if(l<=h)out[b].push_back({l,h,s,d});
    }
  }
  return out;
}

struct Op {
  const bits* inv;
  const unsigned char *tab;
  int w0,v,qv,u,c;
};
struct Node {
  i64 r;
  int k;
  bool ready = false;
  Node* par;
  bits base=0;
  vector<Op> ops;
  Node* child[3]{};
};
struct Cover {
  const Bands& L;
  int A, cap, maxb, cutoff;
  int nodes=0,visited=0,high=0;
  deque<Node> tree;
  inline static int inv2[B+1]{}, iv[D+1]{};
  int filled=0;
  Cover(const Bands& bands0,int a,int j,int b,int limit) :
    L(bands0),A(a),cap(j),maxb(b),cutoff(limit) {
      if(inv2[0])return;
      for(int i=0;i<=B;i++)inv2[i]=inverse(3*P[i],256);
      for(int i=0;i<=D;i++)iv[i]=inverse(1LL<<i,729);
  }
  bool overflow()const {return visited>cutoff || nodes>cutoff;}
  void fill(Node& t) {
    // j = 2U mod 4, j = v*rho + 2U*q mod 3q. Adjust delta by
    // multiples of 3q until divisible by 4, using (3q)^2 = 1 mod 4.
    int b=t.k;
    if(b>maxb)return;
    i64 q=P[b];
    for(const auto& [lo,hi,s,d]:L[b]){
      i64 v=1LL<<d;
      i64 delta=v*t.r+2*s->u*q-lo;
      delta+=i64(mod(-delta,4)*int((3*q)%4)%4)*3*q;
      i64 j=lo+delta%(12*q);
      if(j<lo)j+=12*q;
      int lam=min({d+1,33-d,cap});
      unsigned scale=1u<<lam;
      for(;j<=hi;j+=12*q){
        unsigned m2=unsigned(((A*j-2*s->u*q)/4)*inv2[b])&(scale-1);
        int id=s->code[scale+m2];
        if(!id)continue;
        need(j%4==2*(s->u%2) && (j-v*t.r-2*s->u*q)%(3*q)==0);
        const auto* tab=rows[id].data();
        const bits* m=five[v%5][q%5][s->u%5][s->c%5][j%5];
        t.base|=m[tab[1]];
        if(t.base==all5)return;
        if(tab[1]!=31){
          int w=mod((j-v*t.r)/q,729);
          t.ops.push_back({m,tab,w,int(v%729),int(q%729)*iv[d]%729,s->u,s->c%729});
        }
      }
    }
  }
  Node* get(Node* p,int a) {
    if(p && p->child[a])return p->child[a];
    int k=p?p->k+1:0;
    Node& t=tree.emplace_back();
    if(p)p->child[a]=&t;
    t.k=k;t.r=(p?p->r:0)+a*P[k]; t.par=p;
    nodes++;
    return &t;
  }

  // Prefix of root rho_i known mod 3^(k+1).  The other roots enter only via
  // H and sigma, known mod 3^m. Each node introduces the options with b=k.
  bits leftover(Node *x,int H,int sigma,int m,bits need5) {
    int k=x->k;
    ++visited;
    high=max(k,high);
    if(x->ready)need5&=~x->base;
    int a=mod(x->r-H,243);
    // Options already tested at precision m remain valid in every descendant.
    for(Node *p=x->par;need5 && p && k-p->k<=m;p=p->par) {
      int mu=k-p->k, scale=int(P[mu]);
      i64 dr=(x->r-p->r)/P[p->k];
      for(const Op& o:p->ops){
        i64 w=mod(o.w0-o.v*dr,729);
        i64 t=(w-2*o.u)/3;
        i64 l=(w*w*w-2*o.c)/3;
        i64 val=t*sigma+2*w*a*a+2*o.qv*w*w*a+2LL*o.qv*o.qv*l;
        // w = (j - v*rho)/q mod 729, a = rho - H mod 243.
        // The last division by three is exact since w = 2*U mod 3 and
        // c = sum of cubes = U mod 3.
        // inv(4) mod 243 is 61.
        int z=mod(val*61,scale);
        need5&=~o.inv[o.tab[scale+z]];
        if(!need5)break;
      }
    }
    if(need5 && !x->ready){ fill(*x);x->ready=true;need5&=~x->base;filled++; }
    return need5;
  }
  bits extensions(Node* t,int H,int sigma,int m,bits open) {
    // Return those states for which a bad extension of this single root exists.
    if(t->k>=maxb+m || overflow())return open;
    bits bad=0;
    for(int a=0;a<3 && bad!=open;a++){
      auto* x=get(t,a);
      auto z=leftover(x,H,sigma,m,open&~bad);
      if(z)bad|=extensions(x,H,sigma,m,z);
    }
    return bad;
  }
  bool split(Node* x,Node* y,Node* z,bits open) {
    if(overflow())return false;
    int k=x->k;
    i64 a=x->r,b=y->r,c=z->r;
    int h=int((a+b+c)/3);
    int sigma=mod(2*(a*b+b*c+c*a)-6LL*h*h,243);
    h%=243;
    for(auto* p:{x,y,z}){
      open=leftover(p,h,sigma,k,open);
      if(!open)return true;
    }
    // With k shared digits, freeze the local test at precision k.
    // All subsequent extensions of different roots are independent.
    // At k=4 a failure still permits a fifth shared digit.
    if(k>=4) {
      for(auto* p:{x,y,z}) {
        open=extensions(p,h,sigma,k,open);
        if(!open)return true;
      }
    }
    if(k>=K || overflow())return false;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int t=0;t<3;t++)
      if(!split(get(x,i),get(y,j),get(z,t),open))return false;
    return true;
  }
  bool passes(){
    auto *x=get(nullptr,0),*y=get(nullptr,1),*z=get(nullptr,2);
    return split(x,y,z,all5);
  }
};

set<int> classes(int cap) {
  set<int> out;
  for(int a=0;a<(2<<cap);a++)out.insert((6*a*a+1)%(2<<cap));
  return out;
}
using Cell=tuple<int,int,int>;
struct Total {
  i64 boxes=0,pass=0,visit=0,nodes=0,fill=0;
  int deepest=0;
};
constexpr int first=6, final_level=18;
int number(const char *s) {
  int v=0;need(*s);
  for(;*s;s++){ need(*s>='0' && *s<='9'); v=10*v+(*s-'0');need(v<=128); }
  return v;
}
void run(int strip) {
  const auto coarse=classes(6),fine=classes(8);
  need(fine.size()==44 && coarse.size()==12);
  array<i64,512> area{};
  vector<Cell> active;
  for(int z=0;z<8<<first;z++)for(int a:coarse)active.emplace_back(strip,z,a);
  for(int e=first;!active.empty();e++){
    need(e<=final_level);
    int cap=e<10?6:8;
    int maxb=e<8?12:(e<10?14:B);
    int cutoff=e==6?1200:e==7?3000:e==8?6000:e==9?18000:e<12?60000:e<14?200000:2000000;
    i64 step=R>>e;
    sort(active.begin(),active.end());
    Total t;
    vector<Cell> next;
    int lastY=-1,lastZ=-1;
    Family fam;
    Bands lanes;
    for(auto [y,z,a]:active) {
      need((y>>(e-first))==strip && z>=0 && z<(8<<e));
      if(y!=lastY) {
        fam=windows(2*R+y*step,step,maxb);
        lastZ=-1;lastY=y;
      }
      if(z!=lastZ){lanes=bands(fam,z*step,step,maxb);lastZ=z;}
      ++t.boxes;
      Cover cover(lanes,a,cap,maxb,cutoff);
      if(cover.passes()) {
        t.pass++;
        for(int f:fine)if((f%(2<<cap))==a)area[f]+=i64(1)<<(2*(final_level-e));
      } else {
        if(e==final_level)fprintf(stderr,"unresolved %d %d %d %d\n",e,y,z,a);
        need(e<final_level);
        for(int i:{0,1})for(int j:{0,1}){
          if(e==9){
            for(int f:fine)if(f%128==a)next.emplace_back(2*y+i,2*z+j,f);
          } else next.emplace_back(2*y+i,2*z+j,a);
        }
      }
      t.visit+=cover.visited; t.nodes+=cover.nodes; t.fill+=cover.filled;
      t.deepest=max(t.deepest,cover.high);
    }
    printf("%d,%d,%lld,%lld,%llu,%lld,%lld,%lld,%d\n",strip,e,
      (long long)t.boxes,(long long)t.pass,(unsigned long long)next.size(),
      (long long)t.visit,(long long)t.nodes,(long long)t.fill,t.deepest);
    fflush(stdout);active.swap(next);
  }
  for(int f:fine)need(area[f]==(i64(8)<<first)<<(2*(final_level-first)));
}
int main(int argc,char**argv) {
  need(argc==3 || argc==4);
  if(argc==4){need(string_view(argv[3])=="--reduced");reduced=true;}
  int a=number(argv[1]),b=number(argv[2]);
  need(a<b && b<=128);
  setup();init5();
  puts("strip,level,boxes,proved,next,visits,nodes,filled,depth");
  for(int i=a;i<b;i++)run(i);
  puts("PASS");
}
