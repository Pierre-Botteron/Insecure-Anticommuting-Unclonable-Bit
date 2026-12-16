#include <cstdint>
// Complex fixed-point products. Python checks the input range before calling.
using I=std::int64_t;
using Wide=__int128;
constexpr Wide D=Wide(1)<<48;
extern "C" int product(int m,int n,int k,const I *a,const I *bt,I *out){
    for(int i=0;i<m;i++) for(int j=0;j<n;j++){
        auto x=a+2LL*k*i, y=bt+2LL*k*j;
        Wide r=0,s=0;
        for(int t=0;t<2*k;t+=2){
            r+=Wide(x[t])*y[t]-Wide(x[t+1])*y[t+1];
            s+=Wide(x[t])*y[t+1]+Wide(x[t+1])*y[t];
        }
        r=(r+(r<0?-D/2:D/2))/D;
        s=(s+(s<0?-D/2:D/2))/D;
        constexpr Wide lim=Wide(1)<<60;
        if(r>lim || r< -lim || s>lim || s< -lim) return 1;
        *out++=I(r); *out++=I(s);
    }
    return 0;
}
extern "C" void sqnorm(int n,const I *v,std::uint64_t *a){
    Wide s=0;
    for(int i=0;i<2*n;i++) s+=Wide(v[i])*v[i];
    a[0]=s;
    a[1]=s>>64;
}
