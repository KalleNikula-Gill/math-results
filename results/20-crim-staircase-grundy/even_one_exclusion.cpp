#include <bits/stdc++.h>
using namespace std;
struct W{
 unsigned char a[64]{};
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
  if(d==0){copy(a+2,a+n,q.a);return q;}
  if(d==n-1){copy(a,a+n-2,q.a);return q;}
  copy(a,a+d-1,q.a);q.a[d-1]=a[d-1]+a[d+1];
  copy(a+d+2,a+n,q.a+d);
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
static vector<unsigned char> mem[2][9];
static bool pred(W w);
static bool step(W const&w){
 if(w.n==0||(!w.odd()&&!(w.f()&1)))return false;
 for(int i=0;i<w.n;++i)if(pred(w.play(i)))return false;
 return true;
}
static bool pred(W w){
 int p=w.odd(),k=w.n/2;
 if(!k||(!p&&!(w.f()&1)))return false;
 if(!p&&k>=6)return false;
 w.clip(p);
 auto z=w.key(p);
 if(mem[p][k][z]<2)return mem[p][k][z];
 return mem[p][k][z]=step(w);
}
static long long countv[9];
static void cover(W&w,int d,int spare,int k){
 if(d==w.n){
  if(w.odd()||w.f()%2==0)return;
  ++countv[k];
  bool ans1=pred(w),ans2=step(w);
  bool all_l=true;
  for(int j=0;j<w.n;j+=2)all_l&=(w.a[j]==1&&(w.a[j+1]&1));
  if(k==5&&ans1&&(w.f()<5||(all_l&&w.a[w.n-1]>1))){
   cout<<"SEAM PROPERTY FAIL: ";w.show();exit(1);
  }
  if(ans1!=ans2){
   cout<<"FAIL k="<<k<<" candidate="<<ans1<<" refinement="<<ans2<<" total="<<w.total()<<endl;
   w.show();W q=w;q.clip(0);q.show();exit(1);
  }
  return;
 }
 for(int x=1;x<=6;++x){
  w.a[d]=x;
  cover(w,d+1,spare,k);
 }
}

// For odd words above the explicitly tabulated seam, the only possible
// value-one successors are endpoint peels, conditional on smaller even words.
static pair<int,int> lr(W const&w){
 int l=0,r=0,k=w.n/2;
 while(l<k&&w.a[2*l]==1&&(w.a[2*l+1]&1))++l;
 while(r<k&&w.a[w.n-1-2*r]==1&&(w.a[w.n-2-2*r]&1))++r;
 return {l,r};
}
static W crop(W const&w,int l,int r){
 W q;q.n=w.n-2*(l+r);
 copy(w.a+2*l,w.a+w.n-2*r,q.a);
 return q;
}
static bool oddflag(W w){
 assert(w.odd());
 int k=w.n/2;
 if(k<=6)return pred(w);
 auto [l,r]=lr(w);
 int d=k-l-r;
 assert(d>0);
 if(d>=7)return !((l+r)&1);
 w.clip(1);
 if(d==6)return pred(crop(w,l,r))^((l+r)&1);
 bool ar[32][32]={};
 for(int t=0;t<=l+r;++t){
  int a=max(0,t-r),b=min(t,l);
  for(int i=a;i<=b;++i){
   int j=t-i;
   if(d+t<=6)ar[i][j]=pred(crop(w,l-i,r-j));
   else ar[i][j]=!( (i&&ar[i-1][j]) || (j&&ar[i][j-1]) );
  }
 }
 return ar[l][r];
}
static long long fullcnt[31],blockcnt[31];
static void verify_large(W const&w,bool full,int l=0,int r=0){
 int k=w.n/2;
 if(k<7||w.odd()||!(w.f()&1))return;
 if(full)++fullcnt[k];else ++blockcnt[k];
 auto test=[&](int i){
   W q=w.play(i);
   return q.odd()&&oddflag(q);
 };
 if(!full){
  if(l&&test(2*l-1))return;
  if(r&&test(w.n-2*r))return;
 }else{
  if(k>3&&test(k+1))return;
 }
 for(int i=0;i<w.n;++i)if(test(i))return;
 cout<<"LARGE FAIL k="<<k<<" full="<<full<<" l="<<l<<" r="<<r<<endl;
 w.show();exit(1);
}
static void full_enum(W&w,int j,bool seen_r){
 int k=w.n/2;
 if(j==k){verify_large(w,true);return;}
 w.a[2*j]=w.a[2*j+1]=1;
 full_enum(w,j+1,seen_r);
 if(j<6&&!seen_r){
  for(int b:{3,5}){
   w.a[2*j]=1;w.a[2*j+1]=b;
   full_enum(w,j+1,false);
  }
 }
 if(j>=k-6){
  for(int a:{3,5}){
   w.a[2*j]=a;w.a[2*j+1]=1;
   full_enum(w,j+1,true);
  }
 }
}
static void handles(W&w,int l,int r,int q){
 if(q==l+r){verify_large(w,false,l,r);return;}
 bool pref=q<l;
 int j=pref?q:(w.n/2-r+q-l);
 for(int b:{1,3,5}){
  w.a[2*j]=pref?1:b;
  w.a[2*j+1]=pref?b:1;
  handles(w,l,r,q+1);
 }
}
static void core(W&w,int l,int r,int q,int d,int parity){
 if(q==2*d){
  if(parity==0)handles(w,l,r,0);
  return;
 }
 int i=2*l+q;
 for(int v=1;v<=6;++v){
  w.a[i]=v;
  if(q==1&&w.a[i-1]==1&&(v&1))continue; // first core !L
  if(q==2*d-1&&v==1&&(w.a[i-1]&1))continue; // last core !R
  core(w,l,r,q+1,d,parity^(v&1));
 }
}
int main(int argc,char**argv){
 for(int p=0;p<2;++p){
  size_t s=1;
  for(int k=1;k<=6;++k){
   s*=size_t(4+p)*(4+p);
   mem[p][k].assign(s,2);
  }
 }
 {
  for(int k=1;k<=6;++k){
   W w;w.n=2*k;
   for(int b:{1,3,5}){w.a[0]=1;w.a[1]=b;cover(w,2,0,k);}
   cout<<"verified k="<<k<<" f-odd refined inputs="<<countv[k]<<endl;
  }
 }
 for(int i=0;i<=5;++i){
  W w;w.n=12;fill(w.a,w.a+w.n,1);w.a[2*i+1]=2;
  if(pred(w)!=(i>=3)){cout<<"near staircase seed failed"<<endl;return 1;}
 }
 for(int k=7;k<=23;k+=2){
  W w;w.n=2*k;full_enum(w,0,false);
  cout<<"full k="<<k<<" verified "<<fullcnt[k]<<endl;
 }
 for(int d=1;d<=4;++d){
  int cap=(d&1)?7-d:6-d;
  for(int l=1;l<=cap;++l)for(int r=0;r<=l;++r){
   if(((l+r)&1)==0||d+l+r<7)continue;
   W w;w.n=2*(d+l+r);
   core(w,l,r,0,d,0);
   cout<<"blocked d="<<d<<", l="<<l<<", r="<<r<<", cumulative k="<<d+l+r<<" checks "<<blockcnt[d+l+r]<<endl;
  }
 }
 cout<<"ALL VERIFIED"<<endl;
}
