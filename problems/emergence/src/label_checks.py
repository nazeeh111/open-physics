"""Preflight the scalar timing grid of the original matched-readout experiment."""
def valid_grid(spec):
    for c in spec['cells']:
        g=c['times']
        if not g or len(g)!=spec['checks'] or any(not isinstance(x,int) for x in g):
            raise ValueError('Grid must contain the specified positive number of integer checks.')
        if g[-1]!=c['T'] or min(g)<1 or any(b<=a for a,b in zip(g,g[1:])):
            raise ValueError('Grid must be strictly increasing and end at the last update.')
        if not 0<c['prefix']<c['T']:
            raise ValueError('A proper prefix is needed for this study.')
    return True

if __name__=='__main__':
    from ledger import verify
    print('Verified sorted-prefix grid',valid_grid(verify('46-labelorder')))
