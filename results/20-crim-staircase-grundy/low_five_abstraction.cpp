#include <bits/stdc++.h>
using namespace std;
struct W{
 unsigned char a[16]{};
 int n=0;
 int odd()const{int s=0;for(int i=0;i<n;++i)s^=(a[i]&1);return s;}
 int total()const{int s=0;for(int i=0;i<n;++i)s+=a[i];return s;}
 int f()const{
  int l=0,r=0,k=n/2;
  while(l<k&&a[2*l]==1&&(a[2*l+1]&1))++l;
  while(r<k&&a[n-1-2*r]==1&&(a[n-2-2*r]&1))++r;
  return min(k,l+r);
 }
 W play(int d)const{
  if(a[d]>1){ W q=*this;--q.a[d];return q;}
  W q;q.n=n-2;
  if(d==0){for(int i=0;i<q.n;++i)q.a[i]=a[i+2];return q;}
  if(d==n-1){for(int i=0;i<q.n;++i)q.a[i]=a[i];return q;}
  for(int i=0;i<d-1;++i)q.a[i]=a[i];q.a[d-1]=a[d-1]+a[d+1];
  for(int i=d;i<q.n;++i)q.a[i]=a[i+2];
  return q;
 }
 void show()const{for(int i=0;i<n;i+=2)cout<<"("<<int(a[i])<<","<<int(a[i+1])<<") ";cout<<endl;}
 void clip(int p){
  for(int i=0;i<n;++i){
   if(p==0&&a[i]>2)a[i]=4-(a[i]&1);
   if(p==1&&a[i]>3)a[i]=4+(a[i]&1);
  }
 }
 size_t key(int p)const{
  size_t x=0;for(int i=0;i<n;++i)x=x*(4+p)+(a[i]-1);return x;
 }
};

static int B;
static vector<uint8_t> gs[8];
static W rep(W w){
 for(int i=0;i<w.n;++i)if(w.a[i]>B)w.a[i]=B-((B^w.a[i])&1);
 return w;
}
static size_t key(W const&w){
 size_t z=0;
 for(int i=0;i<w.n;++i)z=z*B+(w.a[i]-1);
 return z;
}
static int low(W w);
static int optlow(W const&w){
 if(!w.n || (!w.odd()&&!(w.f()&1)))return 0;
 int mask=0;
 for(int i=0;i<w.n;++i){
  mask|=1<<low(w.play(i));
  if((mask&7)==7)return 3;
 }
 return __builtin_ctz(unsigned(~mask|8));
}
static int low(W w){
 if(!w.n || (!w.odd()&&!(w.f()&1)))return 0;
 w=rep(w);
 auto z=key(w);
 auto &v=gs[w.n/2][z];
 if(v==4)v=optlow(w);
 return v;
}
static long long tested;
static void check(W&w,int i){
 if(i==w.n){
  if(!w.odd()&&!(w.f()&1))return;
  ++tested;
  int x=low(w),y=optlow(w);
  if(x!=y){
   cout<<"FAILED clipped low flags: candidate="<<x<<" refined="<<y<<" perimeter="<<w.total()<<endl;
   w.show();rep(w).show();exit(1);
  }
  return;
 }
 for(int a=1;a<=B+2;++a){
  w.a[i]=a;
  check(w,i+1);
 }
}
int main(){
 B=5;
 int K=5;
 for(int k=1;k<=K;++k){
  size_t M=1;
  for(int j=0;j<2*k;++j)M*=B;
  gs[k].assign(M,4);
  W w;w.n=2*k;
  tested=0;
  check(w,0);
  cout<<"k="<<k<<" tested exact types "<<tested<<endl;
  if(k%2==1){
   W s;s.n=2*k;for(int i=0;i<s.n;++i)s.a[i]=1;
   if(low(s)!=1){cout<<"failed small odd stair "<<k<<endl;return 1;}
  }
 }
}
