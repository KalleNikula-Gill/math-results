#include<cstdio>
#include<cstdlib>
#include<vector>
#include<algorithm>
#include<cstdint>
using namespace std;
using U=__uint128_t;using ll=uint64_t;
inline ll mix(ll x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
inline ll hash128(U x){return mix((ll)x+0x9e3779b97f4a7c15ull*(ll)(x>>64));}
struct Set{
 vector<U> a;int used=0;
 Set(){a.assign(16,0);}
 bool has(U x)const{size_t m=a.size()-1,i=hash128(x)&m;while(a[i]&&a[i]!=x)i=(i+1)&m;return a[i];}
 bool put(U x){size_t m=a.size()-1,i=hash128(x)&m;while(a[i]&&a[i]!=x)i=(i+1)&m;if(a[i])return false;a[i]=x;++used;if(used*1.0/a.size()>0.75){vector<U>b(2*a.size(),0);a.swap(b);used=0;for(U z:b)if(z)put(z);}return true;}
 void clear(){fill(a.begin(),a.end(),0);used=0;}
};
template<int n>struct Work{
 U u[n],inc[n][2];int nei[n][2];
 Work(){for(int i=0;i<n;i++)u[i]=U(1)<<(8*i);
 for(int i=0;i<n;i++)for(int j=0;j<2;j++){int v=(i+n+2*j-1)%n;nei[i][j]=v;inc[i][j]=2*u[i]-u[v];}}
 U canon(U a){
 // each byte is small; maximum orientation determines canonical representative.
 U b=0,t=a;
 for(int i=0;i<n;i++,t>>=8)b=(b<<8)+(unsigned char)t;
 U z=max(a,b);
 for(int i=1;i<n;i++){a=(a>>8)+((a&255)<<(8*(n-1)));b=(b>>8)+((b&255)<<(8*(n-1)));z=max(z,max(a,b));}return z;}
 bool good(U x,const Set&cur){int k=0;for(int i=0;i<n;i++)if(((x>>(8*i))&255)>=1)k++;
 for(int i=0;i<n;i++)if(((x>>(8*i))&255)>=2)
 for(int j=0;j<2;j++)if(!cur.has(canon(x-inc[i][j])))return false;
 return true;}
 void run(){Set cur,nxt;
 for(int s=2;s<256;s++){nxt.clear();
 for(int b=1;b<(1<<n);b++)if(__builtin_popcount(b)==s){U p=0;for(int i=0;i<n;i++)if(b>>i&1)p+=u[i];nxt.put(canon(p));}
 for(U q:cur.a)if(q){
 int mx=(unsigned char)(q>>(8*(n-1)));
 for(int i=0;i<n;i++){int qi=(unsigned char)(q>>(8*i));if(qi+3<mx)continue;
 for(int j=0;j<2;j++){int v=nei[i][j];if(!((q>>(8*v))&255))continue;
 U p=q+inc[i][j],z=canon(p);
 // Fix the incoming construction for every losing p: use the last vertex of the canonical orientation, move to its neighbor vertex 0.
 // Reversal or rotation can map the pivot to any equivalent vertex: match its canonical forward result.
 U parent=canon(z-inc[n-1][1]);if(parent!=q)continue;
 if(nxt.has(z)) continue; if(good(z,cur))nxt.put(z);
 }}}
 printf("%d %d",s,nxt.used);if(nxt.used<=5)for(U z:nxt.a)if(z){printf(" ");for(int i=0;i<n;i++)printf("%d,",(int)(unsigned char)(z>>(8*i)));}puts("");fflush(stdout);
 swap(cur,nxt);if(!cur.used)break;}}
};
int main(int ac,char**av){if(atoi(av[1])==3)Work<3>().run();else if(atoi(av[1])==5)Work<5>().run();else if(atoi(av[1])==7)Work<7>().run();else if(atoi(av[1])==9)Work<9>().run();else if(atoi(av[1])==11)Work<11>().run();else if(atoi(av[1])==13)Work<13>().run();else if(atoi(av[1])==15)Work<15>().run();else {} }