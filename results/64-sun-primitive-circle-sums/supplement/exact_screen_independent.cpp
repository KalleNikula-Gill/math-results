// Independent all-multiples Euler-totient and omega sieve.
#include <cstdint>
#include <cmath>
#include <iostream>
#include <vector>
using namespace std;using U=uint64_t;using W=__uint128_t;
int main(int argc,char**argv){
 unsigned N=stoul(argv[1]);vector<unsigned> phi(N+1);
 vector<unsigned char> omega(N+1);
 for(unsigned i=0;i<=N;++i)phi[i]=i;
 for(U p=2;p<=N;++p)if(phi[p]==p)
  for(U u=p;u<=N;u+=p){phi[u]-=phi[u]/p;++omega[u];}
 for(U p=23;p<=N;++p)if(phi[p]==p-1){
   U M=p-1,n=M/2,f=phi[M],k=omega[M],K=(1ULL<<k)-1;
   U q=1;
   // binary square-root verification replaces the floating estimate.
   U lo=0,hi=50000;
   while(hi-lo>1){U mid=(lo+hi)/2;if(mid*mid>=p)hi=mid;else lo=mid;}
   q=hi;
   U s=(p*(1+K*q)+M-1)/M,t=s+(p+f-1)/f;
   bool ok=n>t && M>(K-1)*q;
   if(ok){
      W L=W(f)*(M-(K-1)*q)*(n-t);
      W R=W(2)*M*((1+t)*W(n-t)+W(2)*s*s);
      ok=L>=R;
   }
   if(!ok)cout<<p<<" "<<f<<" "<<k<<" "<<n<<" "<<s<<" "<<t<<"\n";
 }
}
