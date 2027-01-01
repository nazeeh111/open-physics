// Shared C++ constants and proof reader for the finite grid checks.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Use assertions
#endif
using Vec=array<int,3>;
using Row=vector<int>;

static constexpr Vec ck31[]={
    {0,0,1},{0,1,0},{1,0,0},{0,1,-1},{0,1,1},{1,-1,0},{1,0,-1},{1,0,1},{1,1,0},
    {1,-1,-1},{1,-1,1},{1,1,-1},{1,1,1},
    {0,1,-2},{0,1,2},{0,2,-1},{0,2,1},{1,-2,0},{1,0,-2},{1,2,0},{2,-1,0},{2,0,1},{2,1,0},
    {1,-2,-1},{1,-2,1},{1,-1,-2},{1,1,-2},{1,2,-1},{1,2,1},{2,-1,1},{2,1,1}
};

struct Rup {
    vector<Row> clauses;
    int variables=0;
    int check(istream& data=cin,int length=-1){
        int id=0,steps=0;
        vector<int> truth(variables+1);
        int last=int(clauses.size())-1;
        while(length<0||steps<length){
            data>>ws;
            if(data.peek()==EOF)break;
            assert(data>>id);
            assert(id>last&&id<1000000);
            clauses.resize(id+1);
            int x;
            fill(truth.begin(),truth.end(),0);
            while(true){
                assert(data>>x);if(x==0)break;
                assert(-variables<=x&&x<=variables);
                int v=abs(x);assert(!truth[v]||truth[v]==-x);
                clauses[id].push_back(x);
                truth[v]=-x;
            }
            bool closed=false;
            while(true){
                assert(data>>x);if(!x)break;
                assert(x>0&&x<id&&!clauses[x].empty());
                if(closed)continue;
                int next=0;
                for(int v:clauses[x]){
                    int val=truth[abs(v)];
                    if(!val){
                        assert(!next||next==v);
                        next=v;
                    }else assert(val==-v);
                }
                if(!next)closed=true;
                else truth[abs(next)]=next;
            }
            assert(closed);
            last=id;++steps;
        }
        assert((length<0?data.eof():steps==length)&&steps>0&&clauses[last].empty());
        cout<<"Verified "<<steps<<" steps, final empty clause "<<last<<endl;
        return steps;
    }
};
