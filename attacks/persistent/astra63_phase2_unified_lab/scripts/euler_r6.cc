// Independent Eratosthenes enumeration, then exact class moments in relative bins.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <stdexcept>
#include <cstdlib>
using namespace std;
using Z=mpz_class;
constexpr int D=46;
void need(bool ok){if(!ok)throw runtime_error("prime ledger");}
int main(int argc,char** argv){
    need(argc==2);
    long X=stol(argv[1]);need(86000000<=X && X<41959L*41959);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    vector<int> P;
    for(int i=2;i*i<=X;++i){
        bool ok=true;
        for(int q:P){if(q*q>i)break;if(i%q==0){ok=false;break;}}
        if(ok)P.push_back(i);
    }
    long count=0;
    for(long lo=2,hi;lo<=X;lo=hi+1){
        hi=min(X,lo+2*(lo/16));long h=(lo+hi)/2;
        Z w[9][D];
        for(long start=lo,b;start<=hi;start=b+1){
            b=min(hi,start+1048575);
            vector<unsigned char> good(b-start+1,1);
            for(long q:P){
                if(q*q>b)break;
                for(long i=max(q*q,((start+q-1)/q)*q);i<=b;i+=q)good[i-start]=0;
            }
            for(long i=start;i<=b;i++)if(good[i-start]&&i!=41959){
                long p;int c;char ch;
                need(bool(cin>>p>>ch>>c)&&p==i&&ch==','&&c>=-4&&c<=4&&16*abs(p-h)<=h);
                ++count;
                Z* row=w[c+4];Z x=1;
                for(int j=0;j<D;++j){row[j]+=x;x*=p-h;if(!sgn(x))break;}
            }
        }
        cout<<lo<<' '<<hi<<' '<<h;
        for(int j=0;j<D;++j){
            Z a[4];
            for(int c=-4;c<=4;++c){
                int t=abs(c)<=2?2*c:(c>0?1:-1),v=abs(c)<=2?0:(abs(c)==3?t:-t),b=abs(c)<=2?c:-2*t;
                need((t+5*v-2*b)%5==0);
                Z &z=w[c+4][j];a[0]+=z;a[1]+=t*z;a[2]+=v*z;a[3]+=b*z;
            }
            for(auto &v:a)cout<<' '<<v;
        }
        cout<<'\n';
    }
    cin>>ws;need(cin.eof());cerr<<count<<'\n';
}
