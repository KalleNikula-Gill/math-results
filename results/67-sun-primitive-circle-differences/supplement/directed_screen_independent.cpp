// Independent largest-factor sieve and inequality evaluation, output only p.
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <limits>
using namespace std;using U=uint64_t;using W=__uint128_t;using I=__int128_t;
int main(int argc,char**argv){
 U nmax=stoull(argv[1]);vector<uint32_t> largest(nmax+1);
 for(U p=2;p<=nmax;++p)if(!largest[p])
     for(U j=p;j<=nmax;j+=p)largest[j]=p;
 for(U p=19;p<=nmax;p+=4)if(largest[p]==p){
  U M=p-1,n=M/2,u=M;
  vector<U> f;
  while(u>1){
   U l=largest[u];f.push_back(l);do{u/=l;}while(u%l==0);
  }
  reverse(f.begin(),f.end());
  U lo=0,hi=10000;
  while(hi-lo>1){U m=(hi+lo)/2;if(m*m>=p)hi=m;else lo=m;}
  U q=hi,s=1000000000,base=M;
  I best=-((I)1<<100);
  vector<pair<U,U>> meansmix;
  for(U m=1;m<=f.size();++m){
    base-=base/f[m-1];
    U t=f.size()-m,den=1;
    for(U j=m;j<f.size();++j)den*=f[j];
    U loss=0;for(U j=m;j<f.size();++j)loss+=den/f[j];
    if(loss>=den)continue;
    U mean=base/den*(den-loss);
    U tv=base/den*(1ULL<<m)*((t+1)*den-2*loss);
    U sr=(W(p)*(mean+(tv-mean)*q)+W(M)*mean-1)/(W(M)*mean);
    meansmix.push_back({mean,sr});s=min(s,sr);
    I D=I(M)*(mean-1)-I(tv-2*mean)*q;
    best=max(best,D);
  }
  bool pass=false;U U0=4*(s+1);
  if(n>=4*s+2 && best>=I(2)*M*U0){
    U excess=best/(2*M)-U0;
    if(excess>=4*s)pass=true;
    else {
      U C=n-4*s,max_B=excess/2;
      for(auto [delta,sr]:meansmix){
         if(W(delta)*C<=W(U0-1)*p)continue;
         W x=W(delta)*C-W(U0-1)*p;
         W num=W(sr)*sr*C*delta*delta;
         if(num<W(max_B+1)*x*x){pass=true;break;}
      }
    }
  }
  if(!pass)cout<<p<<"\n";
 }
}
