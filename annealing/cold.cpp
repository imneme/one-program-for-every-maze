#include <iostream>
#include <random>
#include <string>
#include <cmath>
using namespace std;
using U=unsigned; U maze[192],go[4][192],states[150][192]; int delta[]={1,5,-1,-5};string dirs="ESWN";
U shift(U a,int d){return d>0?a<<d:a>>-d;}
void init(){int n=0;for(U mask=0;mask<4096;mask++)if(__builtin_popcount(mask)==8){U m=0,k=0;for(int i=0;i<25;i++){int p=i%5%2+i/5%2;if(!p||(p==1&&(mask>>k++&1)))m|=1u<<i;}U a=1;for(int i=0;i<17;i++)a|=m&((a<<5)|(a>>5)|((a<<1)&~0x108421u)|((a>>1)&~0x1084210u));if(a!=m)continue;maze[n]=m;states[0][n]=1<<24;for(int j=0;j<4;j++)go[j][n]=m&shift(m,-delta[j])&~(j==0?0x1084210u:j==2?0x108421u:0);n++;}cerr<<n<<endl;}
int score(string const&s,int from){int n=s.size();for(int i=from;i<n;i++){int j=dirs.find(s[n-i-1]);for(int k=0;k<192;k++){U x=states[i][k],g=go[j][k];states[i+1][k]=(x&~g)|(shift(x,-delta[j])&g);}}int v=0;for(int k=0;k<192;k++){U b=maze[k]^states[n][k];v+=__builtin_popcount(b)+3*(b!=0);}return v;}
int main(){init();string best;cin>>best;cerr<<score(best,0)<<endl;mt19937 r(789);for(int run=0;run<150;run++){string s=best;s.erase(r()%s.size(),1);int v=score(s,0),valid=s.size();for(int t=0;t<20000&&v;t++){string a=s;int n=a.size(),i=r()%n,j=i;switch(r()%4){case 0:j=r()%n;swap(a[i],a[j]);break;case 1:j=r()%n;a.erase(i,1);a.insert(j,1,dirs[r()%4]);break;default:a[i]=dirs[r()%4];}if(a==s)continue;int f=n-1-max(i,j);int w=score(a,min(valid,f));double temp=0.08+2*pow(1-t/20000.,3);if(w<=v||r()/4294967296.<exp((v-w)/temp)){v=w;s=a;valid=n;}else valid=f;}if(!v){best=s;cout<<s.size()<<' '<<s<<endl;}}}
