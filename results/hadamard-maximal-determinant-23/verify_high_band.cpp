// Enumerate a high-determinant band of simple normalized Gram matrices.
// Build with c++ -std=c++17 -O3 verify_high_band.cpp -lgmpxx -lgmp -o verify_high_band
#include "order23_common.hpp"
#include <unordered_set>
using Graph = std::vector<unsigned>;

struct GraphInfo {
    std::vector<Vec> groups;  // classes of adjacent vertices with identical closed neighborhoods
    Vec size, pin, color;
    Graph quotient;
    std::string key;
    explicit GraphInfo(const Graph& G,int fixed=0) {
        std::map<std::pair<int,unsigned>,Vec> classes;
        for (int i=0;i<int(G.size());++i) {
            int tag=i<fixed ? i : -1;
            classes[{tag,G[i] | (1u<<i)}].push_back(i);
        }
        for(auto& kv:classes) {
            groups.push_back(kv.second); size.push_back(kv.second.size());
            pin.push_back(kv.first.first);
            color.push_back(pin.back()<0 ? size.back() : 24+pin.back());
        }
        int n=groups.size();
        quotient.resize(n);
        for(int i=0;i<n;++i) for(int j=0;j<n;++j)
            if(i!=j && ((G[groups[i][0]]>>groups[j][0])&1u)) quotient[i]|=1u<<j;
        std::vector<std::string> components;
        unsigned unseen=(1u<<n)-1;
        while(unseen) {
            int first=__builtin_ctz(unseen);
            Vec comp{first}; unseen^=1u<<first;
            for (size_t p=0;p<comp.size();++p) {
                unsigned more=quotient[comp[p]]&unseen;
                unseen^=more;
                while(more) { comp.push_back(__builtin_ctz(more)); more&=more-1; }
            }
            std::map<int,Vec> colors;
            for(int i:comp) colors[color[i]].push_back(i);
            std::vector<Vec> cells;
            for(auto& kv:colors) cells.push_back(kv.second);
            components.push_back(canonical(cells));
        }
        std::sort(components.begin(),components.end());
        for(auto& s:components) {key+=s;key+=';';}
    }

    std::string canonical(std::vector<Vec> cells) const {
        for(;;) {
            std::vector<Vec> next;
            for(auto& cell:cells) {
                std::map<Vec,Vec> split;
                for(int v:cell) {
                    Vec signature;
                    for(auto& color:cells) {
                        int count=0;
                        for(int u:color) count+=(quotient[v]>>u)&1u;
                        signature.push_back(count);
                    }
                    split[signature].push_back(v);
                }
                for(auto& kv:split) next.push_back(kv.second);
            }
            if(next.size()==cells.size()) break;
            cells=std::move(next);
        }
        int idx=-1;
        for(int i=0;i<int(cells.size());++i)
            if(cells[i].size()>1 && (idx<0 || cells[i].size()<cells[idx].size())) idx=i;
        if(idx<0) {
            std::string word;
            for(auto& c:cells) word+=char('A'+color[c[0]]);
            word+='/';
            for(int i=0;i<int(cells.size());++i) for(int j=0;j<i;++j)
                word+=char('0'+((quotient[cells[i][0]]>>cells[j][0])&1u));
            return word;
        }
        std::unordered_set<unsigned> visited;
        std::string best;
        for(int v:cells[idx]) {
            // Vertices with identical open neighborhoods can be interchanged.
            if(!visited.insert(quotient[v]).second) continue;
            auto sub=cells;
            Vec rest=cells[idx];
            rest.erase(std::find(rest.begin(),rest.end(),v));
            sub[idx]={v}; sub.insert(sub.begin()+idx+1,rest);
            auto word=canonical(sub);
            if(best.empty() || word<best) best=std::move(word);
        }
        return best;
    }
};

Graph clique_graph(const Vec& sizes) {
    Graph G;
    for(int s:sizes) {
        unsigned mask=((1u<<s)-1)<<G.size();
        for(int j=0;j<s;++j) G.push_back(mask^(1u<<G.size()));
    }
    return G;
}

Graph remove_vertex(const Graph& G,int k) {
    Graph D;
    for(int i=0;i<int(G.size());++i) if(i!=k)
        D.push_back((G[i]&((1u<<k)-1)) | ((G[i]>>(k+1))<<k));
    return D;
}

i128 signed128(const cpp_int& x) { return x<0 ? -as128(-x) : as128(x); }

struct QuotientAdjugate {
    const Vec& s;
    int d;
    std::vector<std::vector<cpp_int>> A;
    cpp_int last, detD;
    explicit QuotientAdjugate(const GraphInfo& f,const Matrix& K={})
        : s(f.size), d(s.size()), A(d, std::vector<cpp_int>(2*d)) {

        for(int i=0;i<d;++i) for(int j=0;j<d;++j) {
            int cross=(i==j || ((f.quotient[i]>>j)&1u)) ? 3 : -1;
            if(i!=j && f.pin[i]>=0 && f.pin[j]>=0) cross=K[f.pin[i]][f.pin[j]];
            A[i][j]=(i==j?20:0)+cross*s[j];
            A[i][j+d]=(i==j);
        }
        // Fraction-free Gauss-Jordan gives the quotient adjugate on the right.
        last=1;
        for(int k=0;k<d;++k) {
            cpp_int pivot=A[k][k]; assert(pivot>0);
            for(int i=0;i<d;++i) if(i!=k) {
                cpp_int z=A[i][k];
                for(int j=0;j<2*d;++j) if(j!=k)
                    A[i][j]=(A[i][j]*pivot-z*A[k][j])/last;
                A[i][k]=0;
            }
            last=pivot;
        }
        detD=power(20,std::accumulate(s.begin(),s.end(),0)-d)*last;
    }
    cpp_int at(int i,int j,bool same) const {
            cpp_int z=20*A[i][d+j];
            if(same) z+=s[j]*last;
            if(i==j) z-=last;
            cpp_int y=detD*z,den=20*s[j]*last;
            assert(y%den==0);
            return y/den;
    }
};

struct HighBand {
    i64 target;
    i128 target2;
    cpp_int required;
    std::unordered_set<std::string> seen, deletions;
    std::vector<Graph> pending;
    int squares=0, weighted_squares=0;
    bool two_sevens=false, simple_only=false; Vec edit_pattern; std::vector<cpp_int> minimum;
    i64 tested_children=0;
    cpp_int B21;
    Matrix pins;

    explicit HighBand(i64 t,bool pair_search=false,bool just_simple=false) : target(t), target2(i128(t)*t), required(cpp_int(t)*t*scale), two_sevens(pair_search), simple_only(just_simple) {
        for(const auto& b:partitions(21)) B21=std::max(B21,BlockData(b).det);
        // If a 3-pair has distinct external connections, s >= 8/23.
        // At this cutoff its copying gain is strictly positive (see README).
        assert(23*required>9040*B21);
        if(!simple_only) assert(required>20*maximum_deletion());
    }

    void report(const Graph& G,i64 q,int u=-1,int v=-1,int entry=0) {
        std::cout<<"{\"value\":"<<q<<",\"graph\":[";
        for(size_t i=0;i<G.size();++i) {
            if(i) std::cout<<',';
            std::cout<<G[i];
        }
        std::cout<<']';
        if(!pins.empty()) {
            bool first=true;
            std::cout<<",\"exceptions\":[";
            for(int i=0;i<int(pins.size());++i) for(int j=0;j<i;++j)
                if(pins[i][j]!=-1 && pins[i][j]!=3) {
                    if(!first) std::cout<<',';
                    first=false; std::cout<<'['<<i<<','<<j<<','<<pins[i][j]<<']';
                }
            std::cout<<']';
        }
        if(u>=0) std::cout<<",\"exception\":["<<u<<','<<v<<','<<entry<<']';
        std::cout<<"}"<<std::endl;
    }

    void exceptional_children(const Graph& G,const GraphInfo& f,i128 value) {
        // Any child at the threshold has a simple parent by the exact
        // two-row Schur bounds. Only inspect parents large enough to qualify.
        bool minus=target<=692178263 &&
                   9*cpp_int(i64(value))*scale>=11*required-792*B21;
        bool plus=target<=688832869 &&
                  4*cpp_int(i64(value))*scale>=5*required-320*B21;
        if(!minus && !plus) return;
        QuotientAdjugate matrix(f,pins);
        const cpp_int& F=matrix.detD;
        assert(F==cpp_int(i64(value))*scale);
        for(int i=0;i<int(f.size.size());++i) for(int j=0;j<=i;++j) {
            if(i==j && f.size[i]<2) continue;
            bool adjacent=i==j || ((f.quotient[i]>>j)&1u);
            if((adjacent&&!plus)||(!adjacent&&!minus)) continue;
            cpp_int h=matrix.at(i,j,false);
            cpp_int minor=matrix.at(i,i,true)*matrix.at(j,j,true)-h*h;
            assert(minor%F==0);
            int delta=adjacent?4:-4;
            cpp_int child=F+2*delta*h-delta*delta*(minor/F);
            if(child<required) continue;
            assert(child%scale==0);
            i128 test=as128(child/scale),q=integer_root(test);
            if(q*q!=test) continue;
            ++weighted_squares;
            report(G,i64(q),f.groups[i][0],f.groups[j][int(i==j)],adjacent?7:-5);
        }
    }

    void test_two_sevens(const Graph& G,const GraphInfo& f,i128 value) {
        // Repairing a 7 to a 3 gives N_parent >= (5/4) N_child - 80 B21/scale.
        // After two repairs the parent is simple. Evaluate the reverse edits
        // on actual pairs of edges; counts can include isomorphic choices.
        const cpp_int B=B21/scale, threshold1=5*cpp_int(T)*T-320*B;
        const cpp_int N=i64(value);
        if(16*N<5*threshold1-1280*B) return;
        QuotientAdjugate matrix(f,pins);
        assert(matrix.detD==N*scale);
        std::vector<std::vector<cpp_int>> H(23,std::vector<cpp_int>(23));
        Vec owner(23);
        for(int i=0;i<int(f.groups.size());++i) for(int u:f.groups[i]) owner[u]=i;
        std::vector<std::pair<int,int>> edges;
        for(int i=0;i<23;++i) for(int j=0;j<=i;++j) {
            cpp_int a=4*matrix.at(owner[i],owner[j],i==j);
            assert(a%scale==0); H[i][j]=H[j][i]=a/scale;
            if((G[i]>>j)&1u) edges.emplace_back(i,j);
        }
        for(size_t e=0;e<edges.size();++e) {
            auto [i,j]=edges[e];
            cpp_int d=H[i][j]*H[i][j]-H[i][i]*H[j][j];
            assert(d%N==0);
            cpp_int N1=N+2*H[i][j]+d/N;
            if(4*N1<threshold1) continue;
            cpp_int den=N*N,off=H[i][j]+N;
            auto change=[&](int u,int v)->cpp_int {
                cpp_int num=N*N1*H[u][v]+H[j][j]*H[u][i]*H[v][i]
                    +H[i][i]*H[u][j]*H[v][j]
                    -off*(H[u][i]*H[v][j]+H[u][j]*H[v][i]);
                assert(num%den==0); return num/den;
            };
            std::vector<cpp_int> diag(23);
            for(int k=0;k<23;++k) diag[k]=change(k,k);
            for(size_t h=e+1;h<edges.size();++h) {
                auto [k,l]=edges[h]; auto x=change(k,l);
                cpp_int z=x*x-diag[k]*diag[l]; assert(z%N1==0);
                cpp_int N2=N1+2*x+z/N1;
                if(N2<cpp_int(T)*T) continue;
                ++tested_children;
                i128 test=as128(N2),q=integer_root(test);
                if(q*q!=test) continue;
                ++weighted_squares;
                std::cout<<"{\"value\":"<<i64(q)<<",\"graph\":[";
                for(int v=0;v<23;++v){if(v)std::cout<<',';std::cout<<G[v];}
                std::cout<<"],\"exceptions\":[["<<i<<','<<j<<",7],["<<k<<','<<l<<",7]]}"<<std::endl;
            }
        }
    }

    void set_pattern(Vec changes,bool sharpen_mixed=false) {
        edit_pattern=std::move(changes);
        int m=edit_pattern.size();
        minimum.resize(m+1);
        minimum[m]=cpp_int(T)*T;
        const cpp_int b=B21/scale;
        for(int i=m-1;i>=0;--i) {
            if(sharpen_mixed && i==1) {
                // The -5 meets the 7 or remains in its order-21 deletion.
                const cpp_int bminus("1042143554687500");
                cpp_int intersect=(231*minimum[i+1]-14464*b+183)/184;
                cpp_int disjoint=(5*minimum[i+1]-320*bminus+3)/4;
                minimum[i]=std::min(intersect,disjoint);
            } else if(edit_pattern[i]==1) minimum[i]=(5*minimum[i+1]-320*b+3)/4;
            else minimum[i]=(299*minimum[i+1]-20736*b+242)/243;
        }
        assert(cpp_int(target)*target<=minimum[0]);
    }

    void test_pattern(const Graph& G,const GraphInfo& f,i128 value) {
        if(cpp_int(i64(value))<minimum[0]) return;
        using ZMat=std::vector<std::vector<cpp_int>>;
        QuotientAdjugate matrix(f,pins);
        ZMat H(23,std::vector<cpp_int>(23));
        Vec owner(23);
        for(int i=0;i<int(f.groups.size());++i) for(int u:f.groups[i]) owner[u]=i;
        for(int i=0;i<23;++i) for(int j=0;j<=i;++j) {
            cpp_int a=4*matrix.at(owner[i],owner[j],i==j);
            assert(a%scale==0); H[i][j]=H[j][i]=a/scale;
        }
        std::vector<std::pair<int,int>> chosen;
        auto visit=[&](auto&& self,int depth,const ZMat& h,const cpp_int& N,int start)->void {
            int d=edit_pattern[depth];
            for(int i=1;i<23;++i) for(int j=0;j<i;++j) {
                int id=i*23+j;
                if(id<start || int((G[i]>>j)&1u)!=int(d==1)) continue;
                cpp_int diff=h[i][j]*h[i][j]-h[i][i]*h[j][j];
                assert(diff%N==0);
                cpp_int N1=N+2*d*h[i][j]+diff/N;
                if(N1<minimum[depth+1])continue;
                chosen.emplace_back(i,j);
                if(depth+1==int(edit_pattern.size())) {
                    ++tested_children;
                    i128 v=as128(N1),q=integer_root(v);
                    if(q*q==v) {
                        ++weighted_squares;
                        std::cout<<"{\"value\":"<<i64(q)<<",\"graph\":[";
                        for(int u=0;u<23;++u){if(u)std::cout<<',';std::cout<<G[u];}
                        std::cout<<"],\"exceptions\":[";
                        for(int u=0;u<int(chosen.size());++u) {
                            if(u)std::cout<<',';
                            std::cout<<'['<<chosen[u].first<<','<<chosen[u].second<<','
                                     <<(edit_pattern[u]==1?7:-5)<<']';
                        }
                        std::cout<<"]}"<<std::endl;
                    }
                } else {
                    ZMat next(23,std::vector<cpp_int>(23));
                    cpp_int den=N*N,off=h[i][j]+d*N;
                    for(int u=0;u<23;++u) for(int v=0;v<=u;++v) {
                        cpp_int num=N*N1*h[u][v]+h[j][j]*h[u][i]*h[v][i]
                            +h[i][i]*h[u][j]*h[v][j]
                            -off*(h[u][i]*h[v][j]+h[u][j]*h[v][i]);
                        assert(num%den==0); next[u][v]=next[v][u]=num/den;
                    }
                    self(self,depth+1,next,N1,(d==edit_pattern[depth+1])?id+1:0);
                }
                chosen.pop_back();
            }
        };
        visit(visit,0,H,cpp_int(i64(value)),0);
    }

    void admit(Graph G,i128 value) {
        GraphInfo info(G,pins.size());
        if(!seen.insert(info.key).second) return;
        pending.push_back(G);
        if(two_sevens) { test_two_sevens(G,info,value); return; }
        if(!edit_pattern.empty()) { test_pattern(G,info,value); return; }
        if(!simple_only) exceptional_children(G,info,value);
        i128 q=integer_root(value);
        if(q*q!=value) return;
        bool exceptional=false;
        for(const auto& row:pins) for(int a:row) exceptional |= (a==-5 || a==7);
        if(exceptional) ++weighted_squares; else ++squares;
        report(G,i64(q));
    }

    void extensions(const Graph& D,const GraphInfo& f) {
        const Vec& s=f.size;
        int d=s.size();
        QuotientAdjugate matrix(f,pins);
        const cpp_int& detD=matrix.detD;
        auto adj=[&](int i,int j,bool same) { return matrix.at(i,j,same); };
        std::vector<cpp_int> row(d), diag(d);
        std::vector<std::vector<i128>> C(d,std::vector<i128>(d));
        cpp_int total=0;
        for(int i=0;i<d;++i) {
            row[i]=diag[i]=adj(i,i,true);
            for(int j=0;j<d;++j) {
                int m=s[j]-(i==j);
                if(!m) continue;
                cpp_int z=adj(i,j,false);
                row[i]+=m*z;
                cpp_int num=-32*z;
                assert(num%scale==0);
                C[i][j]=signed128(num/scale);
            }
            total+=s[i]*row[i];
        }
        cpp_int base=23*detD-total; assert(base%scale==0);
        i128 N0=signed128(base/scale);
        std::vector<i128> delta(d);
        for(int i=0;i<d;++i) {
            cpp_int z=8*row[i]-16*diag[i];
            assert(z%scale==0); delta[i]=signed128(z/scale);
        }

        // A certified, downward-rounded lower bound on w^T D^{-1} w.
        // On group contrasts D is 20 I. On group constants use
        // D <= diag(24+4*degree), by positivity of the Laplacian and J.
        constexpr i64 units=1<<20;
        if(23*detD<required) return;
        cpp_int wmax=units*(23*detD-required)/detD;
        i64 budget=wmax.get_si();
        std::vector<Vec> cost(d);
        for(int i=0;i<d;++i) {
            int n=s[i], bound=24+4*__builtin_popcount(D[f.groups[i][0]]);
            if(f.pin[i]>=0) for(int a:pins[f.pin[i]])
                if(a==-5 || a==7) bound+=4;
            for(int h=0;h<=n;++h) {
                i64 num=4LL*h*(n-h)*bound+5LL*(4*h-n)*(4*h-n);
                cost[i].push_back(units*num/(5*n*bound));
            }
            int low=*std::min_element(cost[i].begin(),cost[i].end());
            budget-=low;
            for(int& x:cost[i]) x-=low;
        }
        if(budget<0) return;
        Vec h(d);
        auto visit=[&](auto&& self,int i,i128 value,i64 left)->void {
            if(i==d) {
                if(value<target2) return;
                Graph G=D;
                unsigned mask=0;
                for(int j=0;j<d;++j) for(int k=0;k<h[j];++k)
                    mask|=1u<<f.groups[j][k];
                for(int j=0;j<22;++j) if((mask>>j)&1u) G[j]|=1u<<22;
                G.push_back(mask);
                admit(std::move(G),value);
                return;
            }
            i128 v=delta[i];
            for(int j=0;j<i;++j) v+=h[j]*C[i][j];
            for(int k=0;k<=s[i];++k) if(cost[i][k]<=left) {
                h[i]=k;
                self(self,i+1,value+k*v+(k*(k-1)/2)*C[i][i],left-cost[i][k]);
            }
        };
        visit(visit,0,N0,budget);
    }

    void run() {
        if(pins.empty()) {
            for(const Vec& b:partitions(23)) {
                cpp_int value=BlockData(b).det;
                if(value>=required) admit(clique_graph(b),as128(value/scale));
            }
        } else {
            i64 value;
            while(std::cin>>value) {
                Graph G(23);
                for(unsigned& mask:G) std::cin>>mask;
                assert(std::cin && value>=target2);
                admit(std::move(G),value);
            }
        }
        while(!pending.empty()) {
            Graph G=std::move(pending.back()); pending.pop_back();
            GraphInfo info(G,pins.size());
            for(auto& twin:info.groups) if(twin.size()>1) {
                Graph D=remove_vertex(G,twin[0]);
                GraphInfo f(D,pins.size());
                if(deletions.insert(f.key).second) extensions(D,f);
            }
        }
        std::cout<<"{\"cutoff\":"<<target<<",\"graphs\":"<<seen.size()
                 <<",\"deletions\":"<<deletions.size()<<",\"squares\":"<<squares
                 <<",\"exceptional_squares\":"<<weighted_squares<<",\"tested_children\":"<<tested_children<<"}"<<std::endl;
    }
};

int main(int argc,char** argv) {
    i64 target=argc>1?std::stoll(argv[1]):700000000;
    bool pairs=argc>2 && std::string(argv[2])=="--two-sevens";
    if(pairs) assert(target==698675100);
    bool pinned=argc>2 && std::string(argv[2])=="--pinned";
    bool simple=pinned || (argc>2 && std::string(argv[2])=="--simple");
    HighBand search(target,pairs,simple);
    if(pinned) {
        int r; std::cin>>r;
        assert(r>=2 && r<=22);
        search.pins=Matrix(r,Vec(r));
        for(auto& row:search.pins) for(int& a:row) std::cin>>a;
    }
    if(argc>2) {
        std::string mode=argv[2];
        if(mode=="--mixed") { assert(target==698906515); search.set_pattern({-1,-1,1}); }
        else if(mode=="--four-minus") { assert(target==693002646); search.set_pattern({-1,-1,-1,-1}); }
        else if(mode=="--one-of-each") { assert(target==691440705); search.set_pattern({-1,1},true); }
        else assert(pairs || simple);
    }
    search.run();
}
