// Independent boundary-bit exhaustive finite audit: no use of the zero theorem,
// exponent abstraction, or analytic exclusions when computing the game values.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=uint32_t;
using namespace std;
vector<vector<uint8_t>> G;
int get(int p,U w){return p?G[p][w>>1]:0;}
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):23;if(N<2 || N>26)return 2;
 G.resize(N+1);
 uint64_t ev=0,od=0,seam=0,coarse=0;
 for(int p=2;p<=N;++p){
  auto &tab=G[p];tab.resize(1u<<(p-2));
  for(U z=0;z<tab.size();++z){
   U w=1u|(z<<1),flags=0;
   for(int j=0;j<p;++j){
    U t=(w&((1u<<j)-1))|((w>>(j+1))<<j);
    int q=p-1;
    while(q>0 && !(t&1)){t>>=1;--q;}
    while(q>0 && ((t>>(q-1))&1)){t&=(1u<<(q-1))-1;--q;}
    flags|=1u<<get(q,t);
   }
   int g=__builtin_ctz(~flags);tab[z]=g;
   array<int,26>a{}; int j=0,d=0;
   for(;j<p;){
    int l=j;U b=w>>j&1;
    while(j<p && ((w>>j&1)==b))++j;
    a[d++]=j-l;
   }
   int k=d/2,L=0,R=0;
   while(L<k&&a[2*L]==1&&(a[2*L+1]&1))++L;
   while(R<k&&a[d-2*R-1]==1&&(a[d-2*R-2]&1))++R;
   int f=min(k,L+R);
   auto fail=[&](const char*s){cerr<<s<<" perimeter "<<p<<" mask "<<w<<" g "<<g<<endl;exit(1);};
   if((g==0)!=(!(p&1)&&!(f&1)))fail("zero rule");
   if(!(p&1)&&k>=6){++ev;if(g==1)fail("even-high g=1");}
   if((p&1)&&k>=7){++od;if(g==2)fail("odd-high g=2");}
   if((p&1)&&k==6){
    ++seam;auto pat=[&](int rev){
      auto e=[&](int h){return a[rev?11-h:h];};
      return e(0)==1&&(e(1)&1)&&e(2)==1&&e(3)>=3&&(e(3)&1)
          &&e(4)==1&&e(5)==1&&e(6)==1&&e(7)==1&&e(8)>=3&&(e(8)&1)
          &&e(9)==1&&!(e(10)&1)&&e(11)==1;
    };
    if((g==2)!=(pat(0)||pat(1)))fail("odd-six template");
   }
   if(k<=5){
    U v=0;int q=0;
    for(int i=0;i<d;++i){
     int x=a[i]>5?4+(a[i]&1):a[i];
     if(!(i&1))v|=((1u<<x)-1)<<q;
     q+=x;
    }
    if(q<p){++coarse;if(min(g,3)!=min(get(q,v),3))fail("small coarse table");}
   }
  }
  cout<<"perimeter "<<p<<": "<<tab.size()<<" raw positions"<<endl;
 }
 cout<<"raw checks even>=6 "<<ev<<", odd>=7 "<<od<<", odd-six "<<seam<<", small coarse refinements "<<coarse<<endl;
}
