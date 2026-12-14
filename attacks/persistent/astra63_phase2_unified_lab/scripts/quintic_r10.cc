// Quintic permutation character on the frozen oriented 41959 chart.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr long Q=1206000000,Y=20000000,P=41959;
void check(bool ok){if(!ok)throw runtime_error("quintic data");}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    check(argc==3);
    ofstream lg(argv[1]),ds(argv[2]);
    check(lg.good()&&ds.good());
    vector<uint32_t> a(Y+1);a[1]=1;
    auto local=[&](long p,int degree,int times){
        long f=1;
        for(int k=0;k<degree;k++){if(f>Y/p)return;f*=p;}
        for(int k=0;k<times;k++)for(long j=1;j<=Y/f;j++){
            check(a[j*f]<=UINT32_MAX-a[j]);a[j*f]+=a[j];
        }
    };
    local(P,1,3);
    long p,count=0,prev=0;int c;char sep;
    auto read=[&](){
        if(cin>>p>>sep>>c){
            check(p>prev&&p<=Q&&p!=P&&sep==','&&abs(c)<=4);
            prev=p;
        }else{check(cin.eof());p=Q+1;}
    };
    read();
    for(long lo=2,hi;lo<=Q;lo=hi+1){
        hi=min(Q,lo+2*(lo/16));long h=(lo+hi)/2;
        mpz_class m[46];long n=0;
        while(p<=hi){
            check(p>=lo&&16*abs(p-h)<=h);++count;++n;
            int t=abs(c),fix=t==2?5:t==1?2:t==0?1:0;
            if(p<=Y){
                local(p,1,fix);
                if(t==0)local(p,2,2);
                if(t==1)local(p,3,1);
                if(t>=3)local(p,5,1);
            }
            if(fix){
                mpz_class v=fix;
                for(auto& z:m){z+=v;v*=p-h;}
            }
            read();
        }
        lg<<lo<<" "<<hi<<" "<<h<<" "<<n;
        for(auto& z:m)lg<<" "<<z;
        lg<<"\n";
    }
    check(count==60741361&&p==Q+1);lg.flush();check(lg.good());
    for(long lo=1,hi;lo<=Y;lo=hi+1){
        hi=min(Y,lo+2*(lo/16));long h=(lo+hi)/2;
        mpz_class m[116];long n=0;
        for(long j=lo;j<=hi;j++)if(a[j]){
            check(16*abs(j-h)<=h);++n;
            mpz_class v=a[j];
            for(auto& z:m){z+=v;v*=j-h;}
        }
        ds<<lo<<" "<<hi<<" "<<h<<" "<<n;
        for(auto& z:m)ds<<" "<<z;
        ds<<"\n";
    }
    ds.flush();check(ds.good());
}
