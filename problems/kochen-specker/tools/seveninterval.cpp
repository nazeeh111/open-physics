// Check all simple, unbranched interval contradictions for a list of
// exposed rows. Print precisely the remaining rows for other proofs.
#define main standard_main
#include "cosines.cpp"
#undef main
int main(){
    char name;
    int n,t,row,pending=0,index=0;
    while(cin>>name>>n>>t>>row){
        assert(n==N&&name=='C'&&t==7&&row>0&&row<=20);
        ++index;Check C;Data first;
        for(auto& a:C.adj)assert(cin>>hex>>a);
        cin>>dec;
        C.init(first);
        if(!C.impossible(first)){cout<<index<<'\n';++pending;}
    }
    assert(cin.eof()&&!cin.bad());cout.flush();assert(cout);
    cerr<<"Read "<<index<<" graphs, "<<pending<<" need further proofs"<<endl;
    return 0;
}
