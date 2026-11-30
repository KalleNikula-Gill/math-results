// Exact analytic screen for the primitive differences, p==3 mod4, p>13.
// Parameters: signed Bonferroni spectral minorants plus directed insertion lemma.
#include <cstdint>
#include <cmath>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;using U=uint64_t;using W=__uint128_t;using I=__int128_t;
struct Rho{U f,v,s;};
U ceildiv(W a,W b){return (a+b-1)/b;}
int main(int argc,char**argv){
 U N=stoull(argv[1]);vector<uint32_t> spf(N+1);vector<U> primes;
 for(U i=2;i<=N;i++){
  if(!spf[i]){spf[i]=i;primes.push_back(i);}
  for(U p:primes){
    if(p>spf[i]||p>N/i)break;spf[p*i]=p;
  }
 }
 U count=0,sum=0,mx=0,cnt[30]{};
 for(U p:primes)if(p>13&&p%4==3){
   U M=p-1,n=M/2,u=M,k=0,rad=1,ff=M;
   vector<U> factors;
   while(u>1){U r=spf[u];factors.push_back(r);rad*=r;ff=ff/r*(r-1);++k;
    do{u/=r;}while(u%r==0);
   }
   U q=sqrtl(p);while(q*q<p)++q;while((q-1)*(q-1)>=p)--q;
   vector<Rho> data;U prefix=1,pf=1,s=-1;
   I dmin=-1;
   for(U m=1;m<=k;++m){
    prefix*=factors[m-1];pf*=factors[m-1]-1;
    U tail=rad/prefix,r=k-m,extras=0;
    for(U j=m;j<k;++j)extras+=tail/factors[j];
    if(extras>=tail)continue;
    U B=tail-extras;
    U f=(M/rad)*pf*B;
    U tv=(M/rad)*pf*(1ULL<<m)*(r ? (r-1)*tail+2*B : 1);
    U sm=ceildiv(W(p)*(f+W(tv-f)*q),W(M)*f);
    I A=I(f)*M-I(M)-I(tv-2*f)*q;
    s=min(s,sm);dmin=max(dmin,A);
    data.push_back({f,tv,sm});
   }
   U U0=4*(s+1),loss=4*s;
   bool ok=(n>=4*s+2);
   if(ok){
      U c=n-4*s;
      for(auto d:data){
        U f=d.f;
        W a=W(f)*c,b=W(U0-1)*p;
        if(a<=b)continue;
        W D=a-b;
        W B=W(d.s)*d.s*c*f*f/(D*D);
        if(B<2*s)loss=min(loss,U(2*B));
      }
      ok=(dmin>=I(2)*M*(U0+loss));
   }
   if(!ok){++count;++cnt[k];mx=p;sum+=n;
     cout<<p<<" "<<ff<<" "<<k<<" "<<n<<" "<<s<<" "<<loss<<"\n";
   }
 }
 cerr<<"DONE count "<<count<<" max "<<mx<<" sum vertices "<<sum<<"; counts by omega:";
 for(int j=1;j<30;++j)if(cnt[j])cerr<<" "<<j<<":"<<cnt[j];
 cerr<<endl;
}
