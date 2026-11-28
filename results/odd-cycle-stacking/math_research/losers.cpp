#include<cstdio>
#include<cstdlib>
#include<vector>
#include<unordered_set>
#include<algorithm>
#include<chrono>
#include<cstdint>
using namespace std;
using U=__uint128_t;
unsigned long long mix(unsigned long long x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Hash{size_t operator()(U x)const{return mix((uint64_t)x+0x9e3779b97f4a7c15ull*mix((uint64_t)(x>>64)));}};
int n,b=8,mask;U MAX,unit[20],inc0[20],inc1[20];U canon(U x){U a=x,rev=0;for(int i=0;i<n;i++)rev=(rev<<b)+((x>>(b*i))&mask);for(int i=0;i<n;i++){x=(x>>b)+((x&mask)<<(b*(n-1)));rev=(rev>>b)+((rev&mask)<<(b*(n-1)));a=min(a,min(x,rev));}return a;}
using Set=unordered_set<U,Hash>;
void print(U x){for(int i=0;i<n;i++)printf("%d,",(int)((x>>(b*i))&mask));}
int main(int argc,char**argv){n=atoi(argv[1]);if(argc>2)b=atoi(argv[2]);mask=(1<<b)-1;
for(int i=0;i<n;i++)unit[i]=(U)1<<(b*i);
for(int i=0;i<n;i++)inc0[i]=2*unit[i]-unit[(i+n-1)%n],inc1[i]=2*unit[i]-unit[(i+1)%n];
Set cur,nxt,cand;for(int s=2;s<mask;s++){nxt.clear();cand.clear();
for(int bits=1;bits<(1<<n);bits++)if(__builtin_popcount(bits)==s){U x=0;for(int i=0;i<n;i++)if(bits>>i&1)x+=unit[i];nxt.insert(canon(x));}
for(U x:cur)for(int i=0;i<n;i++)if((x>>(b*i))&mask){int p=(i+1)%n,q=(i+n-1)%n;cand.insert(canon(x+2*unit[p]-unit[i]));cand.insert(canon(x+2*unit[q]-unit[i]));}
for(U x:cand){if(x==(U)s)continue;bool good=1;for(int i=0;i<n&&good;i++)if(((x>>(b*i))&mask)>=2){if(!cur.count(canon(x-inc0[i]))||!cur.count(canon(x-inc1[i])))good=0;}if(good)nxt.insert(x);}
printf("%d %zu %zu ",s,nxt.size(),cand.size());if(nxt.size()<16)for(U x:nxt){print(x);printf(" ");}puts("");fflush(stdout);cur.swap(nxt);if(cur.empty())break;
}}
