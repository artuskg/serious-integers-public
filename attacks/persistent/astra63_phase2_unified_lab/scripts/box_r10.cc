// Exact lower-rounded LDL enumeration on each last-coordinate slice.
// Inputs are bounded and all pruning inequalities certified by box_r10.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using namespace std;
using i64 = int64_t;
constexpr int R=47,N=66,S=1<<19,D=1<<8;
int k[R][N],u[R][R+1],a[R+1],b[R],e[R],x[R];
i64 nodes[R+1]{};
int hits=0, last;

static void step(int i,i64 budget) {
    ++nodes[i+1];
    if(i<0) {
        int y[N];
        for(int j=0;j<N;++j) {
            int t=1;
            for(int r=0;r<R;++r) t+=x[r]*k[r][j];
            if(t < -2 || t > 2) return;
            y[j]=t;
        }
        ++hits;
        cout<<"hit";
        for(int w:y) cout<<" "<<w;
        cout<<"\n";
        return;
    }
    int z=u[i][R];
    for(int j=i+1;j<R;++j) z+=u[i][j]*x[j];
    const int m=(-z)/S-((-z)%S<0);
    for(int side: {-1,1}) {
        for(int h=m+(side>0);;h+=side) {
            int r=max(0,abs(h*S+z)-e[i]);
            if(r>8*S) break;
            i64 cost=i64(r)*r*a[i];
            if(cost>budget) break;
            if(abs(h)>b[i] || (i==R-1 && h!=last)) continue;
            x[i]=h;
            step(i-1,budget-cost);
        }
    }
}

int main() {
    for(auto &row:k) for(auto &t:row) cin>>t;
    for(auto &row:u) for(auto &t:row) cin>>t;
    for(int &t:a) cin>>t;
    for(int &t:b) cin>>t;
    for(int &t:e) cin>>t;
    if(!(cin>>last)||abs(last)>b[R-1]) return 2;
    step(R-1,i64(258*D-a[R])*S*S);
    cout<<"done "<<last<<" "<<hits;
    for(auto t:nodes) cout<<" "<<t;
    cout<<"\n";
}
