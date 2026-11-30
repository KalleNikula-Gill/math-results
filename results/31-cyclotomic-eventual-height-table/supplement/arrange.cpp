// g++ -O3 -mpopcnt -std=c++17 arrange.cpp -o /tmp/cy53
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

struct Rat {int n,d;};
struct E {int index2,m,eta,base;};
struct W {int n,D,X,a,v,str,raw;};
int mod(int x,int n){int v=x%n;return v<0?v+n:v;}
bool lt(Rat a,Rat b){return a.n*b.d < b.n*a.d;}
using U = uint64_t;

int calculate(int p,int qrem, bool stop_first, int goal) {
    int h=1;while((h*qrem)%p!=1)++h;
    vector<Rat> Y;
    for(int k=1;k<p;++k)
        for(int j=0;j<=p*k;++j)
            Y.push_back({j,p*k});
    sort(Y.begin(),Y.end(),lt);
    Y.erase(unique(Y.begin(),Y.end(),[](Rat a,Rat b){return !lt(a,b)&&!lt(b,a);}),Y.end());
    assert(Y.size()>2 && Y.front().n==0 && Y.back().n==Y.back().d);
    int best=0;W witness{};
    int Wd=2*p; U all=(U(1)<<Wd)-1;
    for(unsigned yi=1;yi<Y.size();++yi){
        Rat l=Y[yi-1],r=Y[yi];
        int mcd=lcm(l.d,r.d);
        int n=l.n*(mcd/l.d)+r.n*(mcd/r.d), D=2*mcd;
        int delta=D/p; assert(delta*p==D);
        int wall=(p-h)*delta;
        array<int,23> ym;
        vector<int> X{0,D};X.reserve(Wd+2);
        for(int m=0;m<p;m++){
            ym[m]=(m*n)%D;
            X.push_back(ym[m]);X.push_back((ym[m]+wall)%D);
        }
        sort(X.begin(),X.end());X.erase(unique(X.begin(),X.end()),X.end());
        assert(X.size()==unsigned(Wd+1)); // all line events distinct at a generic y (wrap m=0 at 0).
        vector<pair<int,unsigned>> H; H.reserve(Wd);
        for(unsigned i=1;i<X.size();++i){
            int x2=X[i-1]+X[i];
            unsigned bits=0;
            for(int m=0;m<p;m++) if(mod(x2-2*ym[m],2*D)<2*wall) bits|=1u<<m;
            H.push_back({x2,bits});
        }
        // Exchanging the two terms for each m replaces a by p-a and negates the result.
        // Reversing the m range then realizes these same pairs with a legal new start and slope.
        for(int a=1;a<=p/2;++a){
            array<E,46> EE;
            for(int m=0;m<p;m++){
                for(int eta=0;eta<2;++eta){
                    int b=(h*a*m+eta*a)%p, key=mod(-ym[m]-b*delta,D);
                    EE[2*m+eta]={2*key,m,eta,b};
                }
            }
            sort(EE.begin(),EE.begin()+Wd,[](E a,E b){return a.index2<b.index2;});
            U emask=0, umPair[23]={}, vmask[23]={};
            for(int i=0;i<Wd;++i){
                E e=EE[i];
                if(i) assert(EE[i-1].index2<e.index2);
                U bit=U(1)<<i;
                umPair[e.m]|=bit;
                if(e.eta)emask|=bit;
                for(int k=0;k<h;++k) vmask[(e.base+k)%p]|=bit;
            }
            for(auto [x2,ubits]:H){
                U ulo=0;
                while(ubits){auto m=__builtin_ctz(ubits);ulo|=umPair[m];ubits&=ubits-1;}
                for(int v=0;v<p;++v){
                    U vl=vmask[v];
                    U active=(~(ulo^vl))&all;
                    U plus=active&(vl^emask), minus=active^plus;
                    if(__builtin_popcountll(plus)<=best && __builtin_popcountll(minus)<=best) continue;
                    // e_m is (E_m + x + v/p) mod 1, so read ascending E cyclically.
                    int rot=mod(-x2-2*v*delta,2*D);
                    int cut=int(lower_bound(EE.begin(),EE.begin()+Wd,rot,[](E x,int val){return x.index2<val;})-EE.begin());
                    if(cut==Wd)cut=0;
                    int z=0, at=0;
                    U fill=active&(~U(0)<<cut);
                    for(int run=0;run<2;++run){
                        while(fill){
                            int j=__builtin_ctzll(fill);fill&=fill-1;
                            z+=(plus>>j&1)?1:-1;
                            if(abs(z)>best){
                                best=abs(z);
                                at=mod(EE[j].index2+x2+2*v*delta,2*D);
                                witness={n,D,x2,a,v,z,at};
                                if(stop_first && best>goal) goto done;
                            }
                        }
                        fill=active&((U(1)<<cut)-1);
                    }
                    assert(z==0);
                }
            }
        }
    }
done:
    auto w=witness;
    cout<<p<<" "<<qrem<<" "<<best<<" "<<Y.size()-1<<" : "<<w.n<<"/"<<w.D<<" "<<w.X<<"/"<<2*w.D
        <<" a "<<w.a<<" v0 "<<w.v<<" s "<<w.raw<<"/"<<2*w.D<<" value "<<w.str<<endl;
    return best;
}
int main(int argc,char**argv){
    int pp=argc>1?atoi(argv[1]):23, rr=argc>2?atoi(argv[2]):0;
    int goal=argc>3?atoi(argv[3]):-1;
    assert(pp==13||pp==17||pp==19||pp==23);
    if(rr) calculate(pp,rr,goal>=0,goal);
    else for(int r=1;r<pp;++r) calculate(pp,r,false,0);
}
