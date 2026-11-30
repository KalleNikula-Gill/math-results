#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <thread>
#include <vector>
using namespace std;
using u64=uint64_t;
using i128=__int128_t;
using u128=__uint128_t;
static bool analytic(int p,const vector<int>&F){
 int bits=32-__builtin_clz((unsigned)p);
 int u=(int)sqrt((double)p);
 while(1LL*u*u<p)++u;
 while(1LL*(u-1)*(u-1)>=p)--u;
 u64 D=1,A=1,H=1,W=1;
 for(int f:F)D*=f;
 u64 S=0;
 for(int f:F)S+=D/f;
 H=D;
 for(int i=0;i<(int)F.size();i++){
  int f=F[i],r=(int)F.size()-i-1;
  S=(S-H/f)/f;
  H/=f;
  W*=2;
  A*=f-1;
  if(H<=S)continue;
  u64 b=A*(H-S),c=A*(W*(H*(1+r)-2*S)-(H-S));
  u64 t=(u64)(((i128)p*(b+(i128)c*u))/((i128)b*(p-1)))+1;
  if(28*(i128)b*((p-3)/2)-(i128)c*u*(30+7*bits)>=112*(i128)t*D)return true;
 }
 return false;
}
struct fastmod{
 uint32_t p;u64 inv;
 explicit fastmod(uint32_t prime):p(prime),inv(UINT64_MAX/prime){}
 uint32_t mod(u64 a) const {u64 q=(u64)((u128)a*inv>>64),r=a-q*p;return r>=p?r-p:r;}
 uint32_t pow(uint32_t x,uint32_t e)const{uint32_t r=1;for(;e;e>>=1,x=mod((u64)x*x))if(e&1)r=mod((u64)r*x);return r;}
};
static vector<uint8_t> roots(int p,const vector<int>&F){
 fastmod M(p);uint32_t g=2;
 for(;g<(uint32_t)p;g++)if(all_of(F.begin(),F.end(),[&](int q){return M.pow(g,(p-1)/q)!=1;}))break;
 assert(g<(uint32_t)p);
 vector<uint8_t> R(p);int n=(p-1)/2;
 const uint32_t t=M.mod((u64)g*g);uint32_t z=g;
 for(int i=0;i<n;i++,z=M.mod((u64)z*t))R[z]=1;
 for(int q:F)if(q>2){
   z=M.pow(g,q);const uint32_t u=M.mod((u64)z*z);
   for(int i=0;i<n/q;i++,z=M.mod((u64)z*u))R[z]=0;
 }
 return R;
}
struct rng{
 u64 w;
 uint32_t next(){w^=w<<13;w^=w>>7;w^=w<<17;return (uint32_t)(w>>32);}
 uint32_t index(uint32_t size){return (uint32_t)((u64)next()*size>>32);}
};
template<int eps> struct graph {
 int p,n;
 const vector<int>&sq;
 const vector<uint8_t>&R;
 bool e(int x,int y)const{
  int z=sq[x]+eps*y;
  if constexpr(eps>0){if(z>=p)z-=p;}else{if(z<0)z+=p;}
  return R[z]!=0;
 }
 bool check(const vector<int>& f)const{
  int x=1;for(int i=0;i<n;i++){int y=f[x];if(y<1||y>n||!e(x,y)||(y==1&&i+1<n))return false;x=y;}
  return x==1;
 }
 bool exact()const{
  vector<uint32_t>can(n);
  for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y&&e(x+1,y+1))can[x]|=1u<<y;
  vector<uint32_t> s(1u<<n);s[1]=1;
  for(uint32_t m=1;m<(1u<<n);m+=2)for(uint32_t x=s[m];x;x&=x-1){
   int v=__builtin_ctz(x);
   for(uint32_t y=can[v]&~m;y;y&=y-1){uint32_t b=y&-y;s[m|b]|=b;}
  }
  uint32_t m=(1u<<n)-1,b=0;
  for(uint32_t x=s[m];x;x&=x-1)if(can[__builtin_ctz(x)]&1){b=x&-x;break;}
  if(!b)return false;
  vector<int>f(n+1);int u=1;
  while(m){int v=__builtin_ctz(b);f[v+1]=u;u=v+1;m^=b;
   if(m){uint32_t old=b;b=0;for(uint32_t x=s[m];x;x&=x-1)if(can[__builtin_ctz(x)]&old){b=x&-x;break;}assert(b);}
  }
  return check(f);
 }
 bool greedy(uint64_t seed)const{
  rng Rng{seed};vector<int> pool(n),path;path.reserve(n);iota(pool.begin(),pool.end(),1);
  auto take=[&](int i){path.push_back(pool[i]);pool[i]=pool.back();pool.pop_back();};
  take(Rng.index(pool.size()));
  const int keep=min(64,max(1,n/3));
  while((int)pool.size()>keep){
   int x=path.back(),j=Rng.index(pool.size()),t=0;
   const int cap=min((int)pool.size(),1000);
   while(t<cap&&!e(x,pool[j])){t++;if(++j==(int)pool.size())j=0;}
   if(t==cap)break;
   take(j);
  }
  int m=path.size();
  if(m<3)return false;
  vector<int> f(n+1,0);
  const int first=path[0],last=path[m-1];
  for(int i=0;i<m-1;i++)f[path[i]]=path[i+1];f[last]=first;
  if(!e(last,first)){
   bool good=false;
   const int mid=(m-1)/2;
   for(int t=0;t<4096;t++){
    int i=Rng.index(mid),j=mid+Rng.index(m-1-mid);
    if(e(last,path[i+1])&&e(path[j],first)&&e(path[i],path[j+1])){
     f[last]=path[i+1];f[path[i]]=path[j+1];f[path[j]]=first;good=true;break;
    }
   }
   if(!good)return false;
  }
  for(int x:pool){
   int m=path.size(),j=Rng.index(m),t=0;
   while(t<m&&(!e(path[j],x)||!e(x,f[path[j]]))){t++;if(++j==m)j=0;}
   if(t==m)return false;
   f[x]=f[path[j]];f[path[j]]=x;path.push_back(x);
  }
  return check(f);
 }
 bool solve()const{
  if(n<=23)return exact();
  for(int it=0;it<40;it++){
   u64 seed=(0xb3bcca4ff1d9a2e7ULL*p)^((u64)(it+11)*0x9337b5ff1c1cc1fbULL)^((u64)(eps)*0x79ef5120cd1297aULL);
   if(greedy(seed|1))return true;
  }
  return false;
 }
};
struct Work {int p;vector<int>F;};
int main(int argc,char**argv){
 int M=argc>1?atoi(argv[1]):(1<<25),workers=argc>2?atoi(argv[2]):4;
 if(workers<1||M<13||M>(1<<25))return 2;
 vector<Work>work;
 int covered=0;u64 volume=0;
 {
  vector<int>spf(M+1);
  for(int q=2;q<=M;q++)if(!spf[q]){
   spf[q]=q;
   if(q<=M/q)for(int t=q*q;t<=M;t+=q)if(!spf[t])spf[t]=q;
  }
  for(int p=13;p<=M;p+=2)if(spf[p]==p){
   vector<int>F;for(int x=p-1;x>1;){int q=spf[x];F.push_back(q);do{x/=q;}while(x%q==0);}
   if(analytic(p,F))covered++;
   else {volume+=p;work.push_back({p,move(F)});}
  }
 }
 printf("Analytic-cover primes %d; finite-check primes %zu; sum of their p's %llu; largest %d\n",
  covered,work.size(),(unsigned long long)volume,work.back().p);fflush(stdout);
 sort(work.begin(),work.end(),[](const Work&a,const Work&b){return a.p>b.p;});
 atomic<size_t> pos{0},done{0};atomic<int>bad{0};
 auto run=[&](){
  for(;;){
   size_t j=pos.fetch_add(1);if(j>=work.size())break;
   const auto&[p,F]=work[j];auto r=roots(p,F);
   int n=(p-1)/2;
   vector<int>s(n+1);
   for(int x=1;x<=n;x++){int z=s[x-1]+2*x-1;s[x]=(z>=p?z-p:z);}
   if(p>13&&!graph<1>{p,n,s,r}.solve()){bad++;fprintf(stderr,"FAIL plus p=%d\n",p);}
   if(!graph<-1>{p,n,s,r}.solve()){bad++;fprintf(stderr,"FAIL minus p=%d\n",p);}
   size_t k=done.fetch_add(1)+1;
   if(k%500==0){fprintf(stderr,"%zu/%zu complete p=%d\n",k,work.size(),p);}
  }
 };
 vector<thread> ts;for(int j=0;j<workers;j++)ts.emplace_back(run);
 for(auto&t:ts)t.join();
 printf("%zu finite primes checked in both required signs; %d failures\n",done.load(),bad.load());
 return bad.load()!=0;
}
