// Independent segmented search on primes congruent to 1 modulo 16.
// Each run is (L,R], endpoints multiples of 16. All products before % are bounded.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using u=uint64_t;
void check(bool ok){if(!ok)std::abort();}
u pw(u a,u k,u p){
    u r=1;
    while(k){if(k&1)r=r*a%p; a=a*a%p; k>>=1;}
    return r;
}
u digit(u a,u p){
    u lo=a,hi=0;
    for(int j=0;j<4;j++){
        u t=lo*lo;
        hi=(t/p+2*(lo*hi%p))%p;
        lo=t%p;
    }
    check(lo+16==p);
    return (hi+1)%p;
}
int main(int argc,char**argv){
    check(argc==3);
    u L=std::strtoull(argv[1],nullptr,10),R=std::strtoull(argv[2],nullptr,10);
    check(L<R && R<=4294967280ULL && L%16==0 && R%16==0);
    std::vector<bool> mark((R-L)/16);
    for(u t=3;t*t<=R;t+=2){
        u j=std::max(t,(L+t)/t);
        while((j*t)%16!=1)++j;
        for(u n=j*t;n<=R;n+=16*t)mark[(n-L)/16]=true;
    }
    u cnt=0,split=0,hits=0,odds=0;
    for(u i=0;i<mark.size();++i){
        u p=L+1+i*16;
        if(p==1||mark[i])continue;
        ++cnt;
        if(pw(p-16,(p-1)/16,p)!=1)continue;
        ++split;
        u m=(p-1)&(1-p),k=(p-1)/m,g=2;
        while(pw(g,(p-1)/2,p)==1)++g;
        check(g<p);
        g=pw(g,k,p);
        u d=0;
        while((1+d*k)%16)++d;
        u a=pw(p-16,(1+d*k)/16,p);
        // Correct the 2-primary discrepancy by repeated squaring, one bit at a time.
        for(u b=m/32;b;b>>=1){
            if(pw(a,16*b,p)!=pw(p-16,b,p))a=a*g%p;
            check(pw(a,16*b,p)==pw(p-16,b,p));
            g=g*g%p;
        }
        check(pw(g,8,p)==p-1 && pw(a,16,p)==p-16);
        u start=a;
        for(int h=0;h<16;++h){
            check(a && (h==0||a!=start));
            if(!digit(a,p)){
                ++hits;
                odds+=a&1;
                std::printf("%lu %lu\n",p,a);
            }
            a=a*g%p;
        }
        check(a==start);
    }
    std::printf("0 %lu %lu %lu %lu %lu %lu\n",L,R,cnt,split,hits,odds);
}
