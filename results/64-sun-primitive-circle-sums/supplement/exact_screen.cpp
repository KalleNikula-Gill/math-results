// For undirected primitive sum, an exact rational spectral/degree sufficient screen.
// Outputs precisely the primes between 23 and N which it does not certify.
#include <iostream>
#include <vector>
#include <cmath>
#include <cstdint>
using namespace std;using U=uint64_t;using W=unsigned __int128;
U ceildiv(U a,U b){return (a+b-1)/b;}
int main(int argc,char**argv){
 U N=stoull(argv[1]);vector<uint32_t> spf(N+1);vector<U> primes;
 for(U i=2;i<=N;i++){
  if(!spf[i]){spf[i]=i;primes.push_back(i);}
  for(U p:primes){
    if(p>spf[i]||p>N/i)break;
    spf[p*i]=p;
  }
 }
 U total=0,maxp=0,sum=0;U cnt[32]={0};
 for(U p:primes)if(p>19){
  U M=p-1,n=M/2,d=M,u=M,k=0;
  while(u>1){
   U r=spf[u];d=d/r*(r-1);++k;
   do{u/=r;}while(u%r==0);
  }
  U q=sqrtl(p);while(q*q<p)++q;while((q-1)*(q-1)>=p)--q;
  U K=(U(1)<<k)-1;
  U s=ceildiv(p*(1+K*q),M),t=s+ceildiv(p,d);
  bool covered=false;
  if(n>t&&M>(K-1)*q){
    U A=d*(M-(K-1)*q),B=2*M*(1+t);
    covered=(A>=B && W(A-B)*(n-t)>=W(4)*M*s*s);
  }
  if(!covered){++total;++cnt[k];sum+=n;maxp=p;cout<<p<<" "<<d<<" "<<k<<" "<<n<<" "<<s<<" "<<t<<"\n";}
 }
 cerr<<"DONE count "<<total<<" max "<<maxp<<" sum vertices "<<sum<<"; counts by k:";
 for(int j=1;j<=20;j++)if(cnt[j])cerr<<" "<<j<<":"<<cnt[j];
 cerr<<endl;
}
