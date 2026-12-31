// Independent finite search for the paper's short evaluation table. Compile with C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

namespace {
using Int = std::int64_t;
// lcm(1,...,31). All density comparisons below are exact.
constexpr Int unit = 72201776446800LL;
using Row = std::array<int,31>;
Row a{},ready{};
int N;
Int target, nodes, probes, calls, hits;

int holes(int n) {
    int gaps = 0;
    ready.fill(0);
    for (int t=0;t<N;++t) {
        int i=0;
        while (i<n && ready[i]>t) ++i;
        if (i==n) ++gaps;
        else ready[i]=t+a[i];
    }
    return gaps;
}

// Enumerate legal continuations in increasing order of deviations from greedy.
// Agents of the same period currently free are interchangeable.
bool word(int n, int t, int budget) {
    ++calls;
    if (t==N) return true;
    int last=-1;
    for (int i=0;i<n;++i) {
        if (ready[i]>t || a[i]==last) continue;
        int penalty=last<0 ? 0 : 1;
        if (penalty>budget) break;
        last=a[i];
        int was=ready[i];
        ready[i]=t+a[i];
        bool done=word(n,t+1,budget-penalty);
        ready[i]=was;
        if (done) return true;
    }
    return false;
}

bool covers(int n) {
    ++probes;
    ready.fill(0);
    for (int budget : {1,2,4,8,N}) if (word(n,0,budget)) return true;
    return false;
}

// Visit every sorted list with periods >= 3 which can improve on the benchmark.
// A word with g holes can be filled by any g additional distinct agents.
// A failing extension therefore has at most g-1 more agents.
void visit(int n, int low, Int d) {
    ++nodes;
    int g=holes(n);
    if (g==0) return;
    if (d>target) {
        if (covers(n)) return;
        ++hits;
        std::cout << "candidate " << N;
        for (int i=0;i<n;++i) std::cout << " " << a[i];
        std::cout << "\n";
    }
    if (g==1) return;
    for (int p=low; p<=N && d+(g-1)*(unit/p)>target; ++p) {
        assert(n+1<N);
        a[n]=p;
        visit(n+1,p,d+unit/p);
    }
}
}

int main() {
    for (int i=1;i<=31;++i) assert(unit%i==0);
    for (N=2;N<=31;N++) {
        // Ruler at the leading power b. For N >= 3b/2, lift the failure (3,3).
        int b=1;
        target=0;
        while (b*2<=N) { target+=unit/(b+1); b*=2; }
        if (2*N>=3*b) target+=2*(unit/(b+1))-unit/(b/2+1);
        nodes=probes=calls=hits=0;
        visit(0,3,0);
        std::cout << "summary " << N << " " << nodes << " " << probes << " " << calls << " " << hits << std::endl;
    }
}
