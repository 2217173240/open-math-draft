// Independent audit. For each fixed arity partition the sorted tuple domain into
// disjoint boxes. Certify a box by density at its low corner or a concrete cover
// at its high corner. At a remaining singleton, search slot sets, NOT words.
// C++17. Run with assertions enabled, no solver data files are read.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using I=std::int64_t;
using M=std::uint64_t;
using namespace std;
I choose_[67][67], unit, target, volume[3], leaves[3], states;
int N,r;
int a[35];
M whole;
array<unordered_set<M>,35> dead;
int firstbit(M m){assert(m);return __builtin_ctzll(m);}
int lastbit(M m){assert(m);return 63-__builtin_clzll(m);}
int size_of(M m){return __builtin_popcountll(m);}
M below(int i){assert(i>=0);return (M(1)<<min(N,i))-1;}
// For the upper corner, try alternating the direction in which we pack labels.
// A successful certificate is rechecked directly, including every pair.
bool witnessed(int count,int mode){
    M holes=whole;
    M group[35]{};
    for(int j=0;j<count && holes;++j){
        int i=j;
        if(mode==2 && j<2 && count>1)i=1-j;
        M candidates=holes;
        while(candidates){
            bool back=(mode==1 && j%2!=0);
            int s=back ? lastbit(candidates) : firstbit(candidates);
            group[i]|=M(1)<<s;
            candidates&=back?below(max(0,s-a[i]+1)):~below(s+a[i]);
        }
        holes^=group[i];
    }
    if(size_of(holes)>r-count)return false;
    for(int j=count;j<r && holes;++j){
        group[j]=holes & (M(0)-holes);holes^=group[j];
    }
    M covered=0;
    for(int j=0;j<r;++j){
        assert(!(covered&group[j]));covered|=group[j];
        for(M s=group[j];s;s&=s-1){
            int t=firstbit(s);
            // No other occurrence in t+1,...,t+p-1.
            assert(((s>>(t+1)) & below((j<count?a[j]:N)-1))==0);
        }
    }
    assert(covered==whole);
    return true;
}
// Exact partition DP on uncovered positions. A feasible solution can enlarge
// this agent's set greedily up to some inclusion-maximal p-separated subset
// by taking slots away from later agents. In such a set, the earliest remaining
// eligible point is selected or blocked by a selected point < p slots to its right.
bool possible(int,M);
bool subsets(int i,M holes,M eligible){
    if(!eligible) return possible(i+1,holes);
    const int p=a[i];
    M starts=eligible & below(firstbit(eligible)+p);
    while(starts){
        int s=firstbit(starts);starts&=starts-1;
        if(subsets(i,holes^(M(1)<<s),eligible&~below(s+p)))return true;
    }
    return false;
}
bool possible(int i,M holes){
    if(size_of(holes)<=r-i)return true;
    if(i==r || a[i]==N)return false;
    if(dead[i].count(holes))return false;
    ++states;
    int cap=0;
    for(int j=i;j<r;++j){
        cap+=1+(lastbit(holes)-firstbit(holes))/a[j];
    }
    if(cap>=size_of(holes) && subsets(i,holes,holes))return true;
    dead[i].insert(holes);
    return false;
}
I combinations(int k,int lo){return choose_[N-lo+k][k];}
void book(int kind,I count){assert(count>0); volume[kind]+=count;++leaves[kind];}
// The first i entries are fixed. The next entry belongs to [lo,hi], and all
// later entries are sorted up to N. Count every completion, including equalities.
void partition_box(int i,int lo,int hi,I mass){
    int k=r-i;
    I count=combinations(k,lo)-combinations(k,hi+1);
    if(mass+k*(unit/lo)<target){book(0,count);return;}
    a[i]=hi;
    if(witnessed(i+1,0) || (i>0 && (witnessed(i+1,1) || witnessed(i+1,2)))){
        book(1,count);return;
    }
    if(lo!=hi){
        int mid=(lo+hi)/2;
        partition_box(i,lo,mid,mass);
        partition_box(i,mid+1,hi,mass);
        return;
    }
    if(k>1){partition_box(i+1,lo,N,mass+unit/lo);return;}
    assert(count==1);
    book(2,1);
    for(auto &s:dead)s.clear();
    if(possible(0,whole))return;
    I value=mass+unit/lo;
    assert(value>=target);
    cout<<(value==target?"tie":"excess")<<" "<<N;
    for(int j=0;j<r;++j)cout<<" "<<a[j];
    cout<<"\n";
}
int main(int argc,char** argv){
    bool edges=argc==2 && string(argv[1])=="--edges";
    assert(argc==1 || edges);
    choose_[0][0]=1;
    for(int i=1;i<67;++i){
        choose_[i][0]=choose_[i][i]=1;
        for(int j=1;j<i;++j)choose_[i][j]=choose_[i-1][j]+choose_[i-1][j-1];
    }
    // All arities r<N and all sorted periods 2..N. A 1 trivially covers.
    // N=1 has just the empty failure. Every positive benchmark beats the empty list.
    if(!edges)cout<<"tie 1\n";
    for(N=edges?32:2;N<=(edges?34:31);++N){
        states=0;whole=below(N);
        unit=1;for(int j=2;j<=N;++j)unit=lcm(unit,I(j));
        assert(unit<=144403552893600LL);
        int k=lastbit(M(N));
        bool second=2*N>=3*(1<<k);
        target=second?2*(unit/((1<<k)+1)):0;
        for(int j=0;j<k-int(second);++j)target+=unit/((1<<j)+1);
        for(int j=0;j<3;++j)volume[j]=leaves[j]=0;
        book(0,1);
        for(r=1;r<N;++r)partition_box(0,2,N,0);
        I total=choose_[2*N-2][N-1];
        assert(total==volume[0]+volume[1]+volume[2]);
        cout<<"summary "<<N<<" "<<total;
        for(int j=0;j<3;++j)cout<<" "<<leaves[j]<<" "<<volume[j];
        cout<<" "<<states<<endl;
    }
}
