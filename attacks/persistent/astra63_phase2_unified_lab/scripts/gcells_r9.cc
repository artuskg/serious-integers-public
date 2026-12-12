// Prime ten-trace moments on the authenticated oriented chart. Linux, GMP.
#include <gmpxx.h>
#include <iostream>
#include <algorithm>
#include <stdexcept>
#include <cstdlib>
using namespace std;
void verify(bool b){if(!b)throw runtime_error("input chart");}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    constexpr long X=1206000000;
    long p,count=0,prev=0;
    int c;
    char comma;
    auto read=[&](){if(cin>>p>>comma>>c){
        verify(p>prev&&p<=X&&p!=41959&&comma==','&&abs(c)<=4);
        prev=p;return true;}p=X+1;return false;};
    read();
    for(long lo=2,hi;lo<=X;lo=hi+1){
        hi=min(X,lo+2*(lo/16));
        long mid=(lo+hi)/2;
        mpz_class vals[46];
        long m=0;
        while(p<=hi){
            verify(p>=lo&&16*abs(p-mid)<=mid);
            ++count;++m;
            if(abs(c)==1||abs(c)==2){
                mpz_class a=(abs(c)==1?-c:5*c);
                for(auto &x:vals){x+=a;a*=p-mid;}
            }
            read();
        }
        cout<<lo<<" "<<hi<<" "<<mid<<" "<<m;
        for(auto &x:vals)cout<<" "<<x;
        cout<<"\n";
    }
    verify(count==60741361&&p==X+1);
}
