#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int main(int argc, char**argv){
 int limit=atoi(argv[1]);vector<int>prm(limit+2);
 for(int p=2;p<=limit+1;p++)if(!prm[p])for(int v=p;v<=limit+1;v+=p)if(!prm[v])prm[v]=p;
 for(int n=2;n<=limit;n++){
  vector<int>f;
  for(int v:{n-1,n+1})while(v>1){
    int p=prm[v]; f.push_back(p); while(v%p==0)v/=p;
  }
  sort(f.begin(),f.end()); f.erase(unique(f.begin(),f.end()),f.end());
  int b=1, j=0;
  while(j<(int)f.size()&&f[j]<5)b*=f[j++];
  bool ok=false;
  for(;;){
   int q=(n+1)/b,m=q+((n+1)%b!=0), bad=0;
   if(q<=6)break;
   for(int h=j;h<(int)f.size();h++)bad+=3*((m+f[h]-1)/f[h]);
   if(q>=bad+7){ok=true;break;}
   if(j==(int)f.size()||b>(n+1)/f[j])break;
   b*=f[j++];
  }
  if(!ok){printf("%d:",n);for(int p:f)printf(" %d",p);putchar('\n');}
 }
}
