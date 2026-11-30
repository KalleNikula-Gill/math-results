// Exact greedy square-free walk. Pre-sieve using all squares (multiplicities harmless).
#include <iostream>
#include <vector>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <stdexcept>
using namespace std;using U=uint64_t;using W=__uint128_t;
U isqrt0(U n){U r=sqrtl(n);while(W(r+1)*(r+1)<=n)++r;while(W(r)*r>n)--r;return r;}
struct Sieve{
 U K=0;vector<bool>good,used;
 void resize(U M){
    U old=K;K=M;good.resize(K+1,true);used.resize(K+1,false);good[0]=good[1]=false;
    for(U k=2;k*k<=K;k++){U q=k*k,r=(old/q+1)*q;for(;r<=K;r+=q)good[r]=false;}
 }
 void ensure(U M){if(M>K){U a=K?K:1024;while(a<M)a*=2;resize(a);}}
 bool available(U x){ensure(x);return good[x]&&!used[x];}
};
int main(int argc,char**argv){
 U N=stoull(argv[1]),budget=argc>2?stoull(argv[2]):0;string prefix=argc>3?argv[3]:"";
 Sieve S;S.ensure(2);S.used[2]=true;U x=2,maximum=2,minmissing=3,trials=0,gaps=0;
 vector<U>early;early.push_back(x);
 ofstream out;if(!prefix.empty())out.open(prefix,ios::binary);if(out)out.write((char*)&x,sizeof x);
 auto st=chrono::steady_clock::now();
 for(U j=2;j<=N;j++){
   U r=isqrt0(x+1)+1,b=0,E=0;
   for(;;r++){
      if(W(r)*r>=UINT64_MAX)throw runtime_error("numeric overflow");
      b=r*r-x;++E;if(S.available(b))break;
      if(budget&&b>budget)throw runtime_error("value budget exceeded");
   }
   trials+=E;gaps=max(gaps,E);x=b;S.used[x]=true;maximum=max(maximum,x);
   while(!S.available(minmissing))++minmissing;
   if(j<=50)early.push_back(x);
   if(out)out.write((char*)&x,sizeof x);
   if(j%100000==0)cout<<"STEP "<<j<<" current "<<x<<" minmissing "<<minmissing<<" max "<<maximum
      <<" trials "<<trials<<" max per step "<<gaps<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
 }
 cout<<"PREFIX";for(auto x:early)cout<<" "<<x;cout<<endl;
 cout<<"DONE "<<N<<" current "<<x<<" minmissing "<<minmissing<<" max "<<maximum<<" trials "<<trials<<" max per step "<<gaps<<endl;
 cout<<"UNUSED first:";U j=0;for(U v=minmissing;j<100;v++)if(S.available(v)){cout<<" "<<v;j++;}cout<<endl;
}
