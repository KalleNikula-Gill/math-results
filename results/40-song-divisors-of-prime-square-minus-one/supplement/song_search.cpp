#include <gmp.h>
#include <vector>
#include <iostream>
#include <chrono>
#include <cstdint>
#include <algorithm>
#include <cstdlib>
using namespace std;
using U=uint64_t;
U pw(U a,U e,U p){U r=1;for(;e;e>>=1,a=a*a%p)if(e&1)r=r*a%p;return r;}
vector<int> primes(int N){vector<char>S(N+1);vector<int>A;for(int p=2;p<=N;p++)if(!S[p]){A.push_back(p);if(p*(U)p<=N)for(U q=p*(U)p;q<=N;q+=p)S[q]=1;}return A;}
struct Local{uint32_t l;vector<uint32_t> U,V;uint32_t minus1,minus2;};
int main(int argc,char**v){
 int N=atoi(v[1]),L=atoi(v[2]);auto E=primes(N),Q=primes(L);
 vector<Local>A;uint64_t tested=0,pass=0,prime1=0,prime2=0;
 string mode=argc>3?v[3]:"plus";mpz_t P,p,X,Z;
 mpz_inits(P,p,X,Z,nullptr);auto start=chrono::steady_clock::now();
 if(mode=="minus"){
  vector<uint8_t>ok(N+1,1);
  for(int l:Q){
   if(l==2||l==3)continue;
   U a=(l+1ULL)/3; // unused: use actual reciprocal below
   U z=pw(3,l-2,l),w=1;int ord=0;
   do{if(w==z){
    int r0=ord+3;
    for(int r=r0;r<=N;r+=l-1)if(r>=5&&r>31)ok[r]=0;
    r0--;
    for(int r=r0;r<=N;r+=l-1)if(r>=5&&r>31)ok[r]=0;
    }
    ++ord;w=2*w%l;
   }while(ord<l-1);
  }
  for(int r:E)if(r>=5&&ok[r]){
   tested++;mpz_set_ui(X,3);mpz_mul_2exp(X,X,r-3);mpz_sub_ui(P,X,1);mpz_mul_2exp(p,X,1);mpz_sub_ui(p,p,1);
   if(!mpz_probab_prime_p(P,10))continue;
   prime1++;
   if(!mpz_probab_prime_p(p,12))continue;
   printf("HIT MINUS r %d N %d\n",r,4*r);gmp_printf("P %Zd\np %Zd\n",P,p);fflush(stdout);
   if(r!=5)return 0;
  }
 }else{
 auto V=E;E.erase(remove_if(E.begin(),E.end(),[](int p){return p<5;}),E.end());
 for(int l:Q){
  if(l==2||l==3)continue;
  Local f;f.l=l;f.minus1=l-1;f.minus2=(l-1)/2;
  for(int u:E)f.U.push_back(pw(2,u-3,l));
  for(int w:V)f.V.push_back(pw(3,w-1,l));
  A.push_back(move(f));
 }
 vector<pair<int,int>> pairs;
 for(int i=0;i<E.size();i++)for(int j=0;j<V.size();j++)pairs.emplace_back(i,j);
 sort(pairs.begin(),pairs.end(),[&](auto a,auto b){return E[a.first]+V[a.second]<E[b.first]+V[b.second];});
 for(auto [i,j]:pairs){
  int u=E[i],w=V[j];tested++;
  bool ok=true;for(const auto&f:A){U y=(U)f.U[i]*f.V[j]%f.l;
   if((y==f.minus1||y==f.minus2)&&u+w>27){ok=false;break;}
  }
  if(!ok)continue;
  pass++;mpz_ui_pow_ui(X,3,w-1);mpz_mul_2exp(X,X,u-3);mpz_add_ui(P,X,1);mpz_mul_2exp(p,X,1);mpz_add_ui(p,p,1);
  if(!mpz_probab_prime_p(P,16))continue;
  prime1++;if(!mpz_probab_prime_p(p,16))continue;
  cout<<"HIT PLUS u "<<u<<" v "<<w<<" N "<<2LL*u*w<<endl;
  gmp_printf("P %Zd\np %Zd\n",P,p);fflush(stdout);
  if(2LL*u*w!=30&&2LL*u*w!=42&&2LL*u*w!=70&&2LL*u*w!=182&&2LL*u*w!=518)return 0;
  prime2++;
 }
 }
 cout<<"complete mode "<<mode<<" bound "<<N<<" trial primes to "<<L<<" pairs "<<tested<<" post-sieve "<<pass<<" one prime "<<prime1<<" both "<<prime2<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 mpz_clears(P,p,X,Z,nullptr);
}
