// Deterministic finite certificate generator (fixed integer PRNG seed).
// Every constructed cycle is verified exactly, independently of search heuristics.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <stdexcept>
#include <string>
using namespace std;
using U=uint64_t;using W=unsigned __int128;
U rng;
U next_u(){
  U z=(rng+=0x9e3779b97f4a7c15ULL);
  z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
  z=(z^(z>>27))*0x94d049bb133111ebULL;
  return z^(z>>31);
}
unsigned rand_index(unsigned n){return (W(next_u())*n)>>64;}
unsigned mpow(U x,unsigned e,unsigned p){
 U a=1;
 for(;e;e>>=1,x=x*x%p)if(e&1)a=a*x%p;
 return a;
}
vector<unsigned> prime_factors(unsigned n){
 vector<unsigned>a;
 for(unsigned i=2;i<=n/i;++i)if(n%i==0){
  a.push_back(i);do{n/=i;}while(n%i==0);
 }
 if(n>1)a.push_back(n);
 return a;
}
struct Graph{
 unsigned p,n,g=0;vector<unsigned> qr,fac;vector<unsigned char> primitive;
 Graph(unsigned p):p(p),n((p-1)/2),qr(n),fac(prime_factors(p-1)),primitive(p,0){
  for(unsigned a=2;a<p;++a)
   if(all_of(fac.begin(),fac.end(),[&](unsigned q){return mpow(a,(p-1)/q,p)!=1;})){g=a;break;}
  if(!g)throw runtime_error("no primitive generator");
  vector<bool> copied(p-1,true);copied[0]=false;
  for(unsigned r:fac)for(unsigned i=r;i<p-1;i+=r)copied[i]=false;
  U a=1;
  for(unsigned i=0;i<p-1;++i){primitive[a]=copied[i];a=a*g%p;}
  if(a!=1)throw runtime_error("generator order check");
  unsigned b=0;
  for(unsigned i=1;i<=n;++i){
   b+=2*i-1;if(b>=p)b-=p;qr[i-1]=b;
  }
 }
 bool edge(unsigned a,unsigned b,bool diff)const{
  if(diff)return primitive[a>=b?a-b:a+p-b];
  return primitive[a+b>=p?a+b-p:a+b];
 }
 U solve(bool diff,int rounds=24){
  vector<unsigned> q=qr,w(n);
  for(int trial=0;trial<rounds;++trial){
   rng=U(p)*0x137d49aee2a4a03bULL+trial*0x9e3779b97f4a7c15ULL+U(diff);
   q=qr;
   for(unsigned i=n-1;i>0;--i)swap(q[i],q[rand_index(i+1)]);
   bool tri=false;
   for(unsigned it=0;it<20000&&!tri;++it){
    unsigned a=rand_index(n),b=rand_index(n),c=rand_index(n);
    if(a==b||a==c||b==c||!edge(q[a],q[b],diff)||!edge(q[b],q[c],diff)||!edge(q[c],q[a],diff))continue;
    // Put the three exact values consecutively without index aliasing.
    unsigned A=q[a],B=q[b],C=q[c];
    for(unsigned i=0;i<n;++i)if(q[i]==A){swap(q[i],q[0]);break;}
    for(unsigned i=1;i<n;++i)if(q[i]==B){swap(q[i],q[1]);break;}
    for(unsigned i=2;i<n;++i)if(q[i]==C){swap(q[i],q[2]);break;}
    tri=true;
   }
   if(!tri)continue;
   w[0]=1;w[1]=2;w[2]=0;
   unsigned m=3,last=3,lim=n;
   while(m<n){
    if(m==lim){
     if(m==last)break;
     last=m;lim=n;
    }
    unsigned v=q[m], idx=m;
    auto check=[&](unsigned u){return edge(q[u],v,diff)&&edge(v,q[w[u]],diff);};
    if(m>128){
     for(unsigned cc=0;cc<768;++cc){
      unsigned u=rand_index(m);
      if(check(u)){idx=u;break;}
     }
    }
    if(idx==m)for(unsigned i=0;i<m;++i)if(check(i)){idx=i;break;}
    if(idx<m){w[m]=w[idx];w[idx]=m;++m;}
    else swap(q[m],q[--lim]);
   }
   if(m<n)continue;
   unsigned curr=0;
   U sig=0xcbf29ce484222325ULL;
   for(unsigned j=0;j<n;++j){
    if(curr>=n||(j&&curr==0)||w[curr]>=n||!edge(q[curr],q[w[curr]],diff))
     throw runtime_error("exact cycle verification failed");
    sig=(sig^q[curr])*0x100000001b3ULL;curr=w[curr];
   }
   if(curr!=0)throw runtime_error("closure check failed");
   return sig==0?1:sig;
  }
  return 0;
 }
};
int main(int argc,char**argv){
 if(argc<4)return 2;
 string file=argv[1],mode=argv[2];
 unsigned index=stoul(argv[3]),total=argc>4?stoul(argv[4]):1;
 unsigned minimum=argc>5?stoul(argv[5]):23;
 ifstream in(file);unsigned p,d,k,n,s,t,ii=0;unsigned failed=0,done=0;
 while(in>>p>>d>>k>>n>>s>>t){
  if(p<minimum)continue;
  if(ii++%total!=index)continue;
  if(mode=="diff1"&&p%4!=1)continue;
  if(mode=="diff3"&&p%4!=3)continue;
  // Exact independent prime check on each certified input.
  bool prime=p>2;
  for(unsigned z=2;z<=p/z&&prime;++z)if(p%z==0)prime=false;
  if(!prime)throw runtime_error("invalid prime input");
  Graph G(p);
  U h=G.solve(mode!="sum");
  if(!h){++failed;cout<<"FAIL "<<p<<" "<<mode<<endl;}
  else cout<<p<<" "<<mode<<" "<<h<<endl;
  ++done;
 }
 cout<<"DONE "<<index<<"/"<<total<<" processed "<<done<<" failed "<<failed<<endl;
 return failed?1:0;
}
