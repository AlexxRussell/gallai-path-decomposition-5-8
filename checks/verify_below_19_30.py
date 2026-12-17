"""Path-number sanity and stress checks. Alexander J. D. Russell, ORCID 0009-0005-1759-4460."""
import sys
if not __debug__: sys.exit(1)
from collections import Counter, defaultdict
from itertools import combinations, product, permutations
from fractions import Fraction
from pathlib import Path
from random import Random
from time import perf_counter

Z = (1, 2, 3, 4, 5)
CORE = frozenset(range(6))
MATE = {1:2, 2:1, 3:4, 4:3}
STATS = Counter()


def edge(u,v):
    assert u != v
    return (u,v) if u < v else (v,u)


def graph(paths):
    edges = [edge(u,v) for p in paths for u,v in zip(p,p[1:])]
    assert len(set(edges)) == len(edges), "non-simple input"
    return frozenset(edges)


def check(paths, target, budget):
    """Independent of the rotation algorithm and side indexing."""
    assert len(paths) <= budget
    edges, ends, inc = Counter(), Counter(), Counter()
    for p in paths:
        assert len(p) >= 2 and len(p) == len(set(p))
        inc.update(p)
        ends.update((p[0], p[-1]))
        for j in range(1,len(p)):
            edges[tuple(sorted([p[j-1],p[j]]))] += 1
    assert all(u < v for u,v in target)
    assert all(m == 1 for m in edges.values()) and edges == Counter(target)
    deg = Counter(v for e in target for v in e)
    assert sum(ends.values()) == 2*len(paths)
    for v,d in deg.items():
        assert 2*inc[v] == d + ends[v] and d % 2 == ends[v] % 2
    STATS['audits'] += 1
    return ends


def table(paths):
    tab = defaultdict(list)
    for i,p in enumerate(paths):
        tab[p[0]].append((i,0))
        tab[p[-1]].append((i,1))
    return tab


def setup(paths):
    paths = tuple(map(tuple, paths))
    h = graph(paths)
    p = check(paths,h,len(paths))
    deg = Counter(v for e in h for v in e)
    assert set(combinations(Z,2)) <= h and all((0,z) not in h for z in Z)
    assert all(deg[v] % 2 for v in CORE | {v for e in h if CORE.intersection(e) for v in e})
    g = h | {(0,z) for z in Z}
    return paths, g, p


def forest(paths, c, starts, fixed=False):
    """Return all root to leaf routes. None designates success."""
    tab = table(paths)
    stack = [(s, ()) for s in starts]
    seen, incoming = set(), set()
    count = len(stack)
    leaves = []
    es = graph(paths)
    for i,j in starts:
        assert edge(c,paths[i][-j]) not in es
    while stack:
        side, route = stack.pop()
        assert side not in seen
        seen.add(side)
        i,j = side
        p = paths[i][::-1] if j else paths[i]
        assert p[0] != c
        route = route + (side,)
        if c not in p:
            leaves.append((route,None))
            continue
        b = p[p.index(c)-1]
        assert b not in incoming
        incoming.add(b)
        choices = tab[b][:1] if fixed else tab[b]
        if not choices:
            leaves.append((route,b))
        else:
            count += len(choices)-1
            stack.extend((s,route) for s in reversed(choices))
    assert count == len(leaves)
    assert len({v for _,v in leaves if v is not None}) == sum(v is not None for _,v in leaves)
    STATS['longest'] = max([STATS['longest']] + [len(w) for w,_ in leaves])
    STATS['nodes'] += len(seen)
    return leaves


def edit(paths, g, missing, c, routes):
    """Never edit input lists in place. Record the intended graph independently."""
    marks, delta = set(), Counter()
    new = set(missing)
    for route,b in routes:
        i,j = route[0]
        a = paths[i][-j]
        assert edge(a,c) in new
        new.remove(edge(a,c))
        delta[a] -= 1
        delta[c if b is None else b] += 1
        if b is not None:
            assert edge(b,c) in g - missing and edge(b,c) not in new
            new.add(edge(b,c))
        assert not marks.intersection(route)
        marks.update(route)
    out = []
    for i,p in enumerate(paths):
        l,r = (i,0) in marks, (i,1) in marks
        if not l and not r:
            q = p
        elif c in p:
            j = p.index(c)
            left,right = p[:j],p[j+1:]
            q = (left[::-1] if l else left) + (c,) + (right[::-1] if r else right)
        else:
            assert l != r
            q = (c,)+p if l else p+(c,)
        out.append(q)
    out = tuple(out)
    expect = Counter(v for p in paths for v in (p[0],p[-1]))
    expect.update(delta)
    assert min(expect.values()) >= 0
    assert len(out) == len(paths)
    assert check(out, g-new, len(paths)) == +expect
    if all(b is not None for _,b in routes):
        assert all(set(a) == set(b) for a,b in zip(paths,out))
    return out, frozenset(new)

def base(kill=False, connected=False):
    ps = [[0,6],[1,21,13,3,23,14,4,24,12,2],[3,43,31,1,41,32,2,42,34,4],
          [5,7,51,1,52,2,53,3,54,4,8],[7,9]]
    ps += [[10*u+v,u,v,10*v+u] for u,v in combinations(range(1,5),2)]
    ps += [[50+v,5,v,60+v] for v in range(1,5)]
    if kill:
        ps[1][5:5] = [62,5,61]
        ps[2][5:5] = [64,5,63]
    if connected:
        ps[0] = [0,7,6]
        ps += [[70,0,71],[72,0,73]]
    return ps


def paired(paths):
    tab = table(paths)
    first = {z:tab[z][0] for z in Z}
    routes = forest(paths,0,list(first.values()),True)
    assert all(b is None for _,b in routes)
    by_start = {w[0]:(w,b) for w,b in routes}
    choices = {z:by_start[first[z]] for z in Z}
    groups = defaultdict(list)
    for z,(w,_) in choices.items():
        groups[w[-1][0]].append(z)
    return choices, [v for v in groups.values() if len(v)==2]


def stages(paths):
    paths,g,p = setup(paths)
    first,pairs = paired(paths)
    assert len(pairs) == 2
    for u,v in product(*pairs):
        keep = set(Z)-{u,v}
        p3,m = edit(paths,g,{(0,z) for z in Z},0,[first[z] for z in sorted(keep)])
        assert m == {(0,u),(0,v)}
        for a,b in ((u,v),(v,u)):
            first_routes = forest(p3,a,table(p3)[0])
            assert any(y is None for _,y in first_routes)
            for r,y in first_routes:
                if y is not None:
                    continue
                p4,m4 = edit(p3,g,m,a,[(r,None)])
                assert m4 == {(0,b)}
                yield a,b,keep,r,p4,g


def permuted():
    return [[0,6],[1,51,13,3,23,15,5,25,14,4,24,52,2],
            [3,53,31,1,41,35,5,45,32,2,42,54,4],
            [5,7,21,1,43,3,12,2,34,4,8],[7,9]] + [
                [10*u+v,u,v,10*v+u] for u,v in combinations(Z,2)]


def tagged(width=20, metadata=False):
    """Return paths, optionally with the row tags for the closure test."""
    from itertools import combinations, count
    assert width >= 20
    z = (1, 2, 3, 4, 5)
    labels = count(100)
    index = frozenset(z[:-1])
    groups = [frozenset(s) for size in range(3)
              for s in combinations(sorted(index), size)]
    tags = tuple(t for t in groups for _ in range(width))
    rows = range(len(tags))
    pool = {t: iter([r for r in rows if tags[r] == t]) for t in groups}
    q = [next(pool[frozenset()]) for _ in range(3)]
    p = {i: next(pool[index & {i}]) for i in z}
    special = {next(pool[index & {i, j}]): (i, j)
               for i, j in combinations(z, 2)}
    ends = [[next(labels), next(labels)] for _ in rows]
    for i in z:
        ends[p[i]][0] = i
    alpha = dict(zip(z, [v for r in q for v in ends[r]]))
    used = [set(v) for v in ends]
    port = {}
    for i in z:
        port[p[i], 0, 0] = alpha[i]
        used[p[i]].add(alpha[i])

    # A port is a slot on side 0 or 1 of a center, in the row's fixed order.
    for c in (*z, 0):
        for d in groups:
            part = [r for r in rows if tags[r] - {c} == d]
            if not part:
                continue
            candidates = [v for r in part for v in ends[r] if v not in z
                          and (c or v not in alpha.values())]
            slots = []
            for r in part:
                if c == 0 and r in q:
                    continue
                for side in (0, 1):
                    if not side and (ends[r][0] == c or (r, c, 0) in port):
                        continue
                    if r in special and special[r][1-side] == c:
                        continue
                    slots.append((r, c, side))
            assert len(candidates) == len(slots) + int(c == 0 and not d)
            # Each edge of this matching avoids a repeated label in a row.
            owner = {}
            def augment(slot, seen):
                for v in candidates:
                    if v in seen or v in used[slot[0]]:
                        continue
                    seen.add(v)
                    if v not in owner or augment(owner[v], seen):
                        owner[v] = slot
                        return True
                return False
            for slot in slots:
                assert augment(slot, set())
            for v, slot in owner.items():
                port[slot] = v
                used[slot[0]].add(v)

    paths = []
    private = []
    for r in rows:
        first, last = ends[r]
        order = list(special.get(r, ()))
        if first in z:
            order.append(first)
        order += [i for i in z if i not in order]
        if r not in q:
            order.append(0)
        pieces = [] if first in z else [[first]]
        for c in order:
            block = [c]
            if (r, c, 0) in port:
                block.insert(0, port[r, c, 0])
            if (r, c, 1) in port:
                block.append(port[r, c, 1])
            if r in special and c == special[r][1]:
                pieces[-1].extend(block)
            else:
                pieces.append(block)
        pieces.append([last])
        row = list(pieces[0])
        for block in pieces[1:]:
            separator = next(labels)
            row.extend([separator, *block])
            private.append([separator, next(labels)])
        paths.append(row)
    paths += [[0, 6], *private]
    if metadata:
        return paths, tags
    return paths


def closure(paths,tags,t):
    active = {i for i,tag in enumerate(tags) if t not in tag}
    ends = table(paths)
    u = CORE-{t}
    assert all(i in active for c in u for i,_ in ends[c])
    for i in active:
        p = paths[i]
        assert CORE <= set(p)
        for a,b in zip(p,p[1:]):
            for c,v in ((a,b),(b,a)):
                if c in u and v not in u:
                    assert v not in CORE and len(ends[v])==1 and ends[v][0][0] in active


def cut_private(ps,row,z):
    k = ps[row].index(z)
    i = next(i for i,r in enumerate(ps) if r[0]==z and len(r)==2)
    assert k and k+1<len(ps[row])
    ps[i],ps[row] = ps[row][:k]+ps[i],ps[row][k:]


def immediate(ps,center,g):
    leaves = CORE-{center}
    routes = forest(ps,center,[table(ps)[v][0] for v in sorted(leaves)],True)
    assert len(routes)==5 and len({w[-1][0] for w,_ in routes})==5
    assert all(y is None for w,y in routes)
    out,m = edit(ps,g,{edge(center,v) for v in leaves},center,routes)
    assert not m
    check(out,g,len(ps))


def alternative_tagged(ps):
    paths,g,_ = setup(ps)
    h = graph(paths)
    t = len(ps)
    cuts = ps.copy()
    for i in Z:
        r = next(j for j,p in enumerate(cuts) if p[0]==i)
        cut_private(cuts,r,cuts[r][2])
        check(cuts,h,t)
    immediate(tuple(map(tuple,cuts)),0,g)
    # Re-center at 1, keeping the minimum budget. Separate four edge pieces.
    for v in (2,3,4,5):
        r = next(j for j,p in enumerate(cuts) if p[3:5]==[1,v])
        cut_private(cuts,r,cuts[r][1])
        cut_private(cuts,r,cuts[r][5])
        check(cuts,h,t)
    # Replace the four edges on the short pieces, concatenating disjoint arms.
    ones, zeros, rest = [], [], []
    for p in cuts:
        if p==[0,6]:
            zeros.append(p)
        elif len(p)==7 and p[2]==1 and p[3] in (2,3,4,5):
            ones.append(p[2::-1])
            zeros.append([0]+p[3:])
        else:
            rest.append(p)
    assert len(ones)==4 and len(zeros)==5
    rest.extend((ones[0][::-1]+ones[1][1:],ones[2][::-1]+ones[3][1:]))
    u,v,w,z,a = next((u,v,w,z,a) for u,v,w,z,a in permutations(zeros)
                      if not set(u[1:]) & set(v[1:]) and not set(w[1:]) & set(z[1:]))
    rest.extend((u[::-1]+v[1:],w[::-1]+z[1:],a))
    alt = g-{edge(1,i) for i in CORE-{1}}
    counts = check(rest,alt,t)
    assert set(counts.values())=={1}
    immediate(tuple(map(tuple,rest)),1,g)
    print('Tagged solution by separator cuts, original and alternate centers 0 and 1, budget',t)


def one(paths,g,c,u):
    r = next(t for t in forest(paths,c,table(paths)[u]) if t[1] is None)
    out,missing = edit(paths,g,{edge(c,u)},c,[r])
    assert not missing
    return out


def parity_decomposition(edges):
    """Construct paths on a graph with at most one positive even vertex.
    Uses the one-defect special case of the mixed partition induction."""
    todo = []
    g = edges
    nxt = 1+max(v for e in g for v in e)
    while g:
        degree = Counter(v for e in g for v in e)
        evens = [v for v in degree if degree[v]%2==0]
        assert len(evens)<=1
        if evens:
            b = evens[0]
            a = min(v for e in g if b in e for v in e if v!=b)
            todo.append((g,a,b,None))
            g = g-{edge(a,b)}
        else:
            a,b = min(g)
            if max(degree[a],degree[b])==1:
                todo.append((g,a,b,-1))
                g = g-{(a,b)}
            else:
                if degree[b]==1:
                    a,b = b,a
                todo.append((g,a,b,nxt))
                g = (g-{edge(a,b)})|{edge(a,nxt)}
                nxt += 1
    ps = ()
    for g,a,b,leaf in reversed(todo):
        if leaf is None:
            ps = one(ps,g,a,b)
        elif leaf == -1:
            ps = ps+((a,b),)
        else:
            q = next(p for p in ps if leaf in p)
            ps = tuple(p for p in ps if leaf not in p)
            if len(q)==2:
                ps = ps+((a,b),)
            else:
                cut = tuple(v for v in q if v!=leaf)
                ps = ps+(cut,)
                check(ps,g-{edge(a,b)},len(ps))
                ps = one(ps,g,b,a)
        check(ps,g,len({v for e in g for v in e})//2)
    return ps


def table_audit(body):
    """Independently enumerate cyclic orders, retaining the possible cuts."""
    import re
    seen = set()
    for row in re.findall(r'~~~text\n(.*?)~~~',body,re.S):
        if row.startswith('r '):
            continue
        tokens = row.split()
        assert len(tokens)%3==0
        for q,u,v in zip(tokens[0::3],tokens[1::3],tokens[2::3]):
            r = len(q)
            labels = '12345678'[:r]
            assert (r,q) not in seen
            seen.add((r,q))
            assert all(''.join(sorted(p))==labels for p in (q,u,v))
            assert (u[0],v[0])==('1',str(r)) and {u[-1],v[-1]}=={q[0],q[-1]}
            def links(p):
                return Counter(edge(a,b) for a,b in zip(p,p[1:]))
            assert links(u)+links(v)==links(labels)+links(q)
            # Realize every link with a distinct subdivision vertex.
            # This includes every possible repeated pair on the label set.
            routes = defaultdict(list)
            expected = set()
            fresh = 100
            for path in (labels,q):
                for a,b in zip(path,path[1:]):
                    routes[edge(a,b)].append(fresh)
                    expected.update((edge(int(a),fresh),edge(int(b),fresh)))
                    fresh += 1
            out = []
            for path in (u,v):
                p = [int(path[0])]
                for a,b in zip(path,path[1:]):
                    p.extend([routes[edge(a,b)].pop(),int(b)])
                p.append(fresh)
                out.append(p)
                expected.add(edge(int(path[-1]),fresh))
            check(out,expected,2)
    # Check recuts in the typeset display by the same expansion and multiset rules.
    pattern = r'(\d{8})&(\d{8})&(\d{8})&(\d{8})'
    recuts = re.findall(pattern,body)
    assert len(recuts)==5
    special = {(8,'27614583')}
    for orig,q,u,v in recuts:
        assert orig in q+q or orig in (q+q)[::-1]
        assert abs(int(q[0])-int(q[-1]))==1
        assert sorted(q)==sorted(u)==sorted(v)==list('12345678')
        assert (u[0],v[0])==('1','8') and {u[-1],v[-1]}=={q[0],q[-1]}
        assert links(u)+links(v)==links('12345678')+links(q)
        special.add((8,orig))
        # Actual straight path with each cycle link subdivided.
        routes=defaultdict(list)
        target=set()
        for x,y in zip('1234567','2345678'):
            routes[edge(x,y)].append([])
            target.add((int(x),int(y)))
        for i,(x,y) in enumerate(zip(q,q[1:]),10):
            routes[edge(x,y)].append([i])
            target.update([(int(x),i),(int(y),i)])
        out=[]
        for row in [u,v]:
            line=[int(row[0])]
            for x,y in zip(row,row[1:]):
                line+=routes[edge(x,y)].pop()+[int(y)]
            line.append(17)
            target.add((int(row[-1]),17))
            out.append(line)
        check(out,target,2)
    assert len(special)==6 and not seen & special
    need = set()
    for r in range(4,9):
        for perm in permutations(range(2,r+1)):
            cycle = (1,)+perm
            links = [(a,b) for a,b in zip(cycle,cycle[1:]+cycle[:1])]
            adj = [min(a,b) for a,b in links if abs(a-b)==1]
            if 1 in adj or r-1 in adj:
                continue
            for k,(a,b) in enumerate(links):
                if 1 in (a,b) or r in (a,b):
                    continue
                if adj and (abs(a-b)!=1 or min(a,b,r-a+1,r-b+1)!=min(min(i,r-i) for i in adj)):
                    continue
                word = cycle[k+1:]+cycle[:k+1]
                if word[0]>word[-1]:
                    word = word[::-1]
                mirror = tuple(r+1-i for i in reversed(word))
                word = min((word,mirror),key=lambda w:(w[0]+w[-1],w))
                need.add((r,''.join(map(str,word))))
    assert need == seen|special, (sorted(need-seen-special)[:6],sorted(seen-need)[:6])
    totals=[]
    for st,values,n in re.findall(r'^\|(\d\d)\|([0-9, ]+)\|(\d+)\|$',body,re.M):
        tally=Counter(q[1] for r,q in need if r==8 and q[0]+q[-1]==st)
        assert [tally[k] for k in '12345678' if k not in st]==list(map(int,values.split(',')))
        assert sum(tally.values())==int(n)
        totals.append(int(n))
    assert len(totals)==9 and sum(totals)==1195
    print('Eight contacts: 1195 orders = 1189 direct + 5 recut + 1 exceptional. Subtotals', totals)
    print('Cycle link tables, independent coverage and expanded simple witnesses',Counter(r for r,q in seen))



def harder():
    rows = permuted()
    rows[4] = [7,8,5,9]
    for pi in range(5,15):
        ij,i,j,ji = rows[pi]
        a,b,m,l,r,u,d,k = range(1000+8*pi,1008+8*pi)
        if j != 5:
            rows[pi] = [ij,a,5,b,i,j,ji]
            rows.extend([[b,m,5,l,ij,i,r],[a,ji,5,u],[m,ij,5,d],[l,k]])
        else:
            w = MATE[i]
            rows[pi] = [ij,a,w,b,i,5,ji]
            rows.extend([[b,ji,w,r],[a,u]])
    return rows



def matchings(xs):
    if not xs:
        yield ()
        return
    for i in range(1,len(xs)):
        for m in matchings(xs[1:i]+xs[i+1:]):
            yield ((xs[0],xs[i]),*m)


def params(g):
    adj = defaultdict(set)
    for a,b in g:
        assert a < b
        adj[a].add(b)
        adj[b].add(a)
    odd = {a for a in adj if len(adj[a])%2}
    left = set(adj)
    sets = 0
    while left:
        visit = [left.pop()]
        for a in visit:
            news = left & adj[a]
            left -= news
            visit.extend(news)
        evens = set(visit) - odd
        sets += len(evens)==3 and all(len(evens & adj[v])>=2 for v in visit)
    return len(adj), len(odd), sets, 5*len(adj)-len(odd)+sets


def full_case(rng,n,seven=False,density=.9):
    # Choose arbitrary edges among all old vertices, then complete parities
    # by the fan at the last outside vertex.
    m = 6+seven
    assert n%2==seven and n>m
    g = {e for e in combinations(range(n-1),2) if e[1]<m or rng.random()<density}
    d = Counter(v for e in g for v in e)
    for i in range(n-1):
        if d[i]%2!=(i>=m):
            g.add((i,n-1))
    if seven:
        g.add((6,n))
    return frozenset(g)


def direct(ps,g,m):
    """All orders, orientations and successful One routes, with shared prefixes."""
    def rec(p,missing):
        if not missing:
            check(p,g,len(ps))
            return {()}
        count = set()
        tab = table(p)
        for a,b in sorted(missing):
            for c,u in ((a,b),(b,a)):
                routes = forest(p,c,tab[u])
                found = set()
                for w,y in routes:
                    if y is not None:
                        assert y in CORE and not tab[y]
                        STATS['stops after '+str(3-len(missing))]+=1
                        continue
                    nxt,left = edit(p,g,missing,c,[(w,y)])
                    assert {v for v in CORE if not table(nxt)[v]}=={v for v in CORE if not tab[v]}|{u}
                    found.update(rec(nxt,left))
                count.update(((c,u),)+r for r in found)
        return count
    return len(rec(ps,frozenset(m)))


def sample_match(seed=583,trials=4):
    rng = Random(seed)
    ms = list(matchings(tuple(range(6))))
    assert len(set(ms))==15
    hist = Counter()
    for i in range(trials):
        n = 8+2*(i%4)
        g = full_case(rng,n,density=rng.choice([.55,.83,.95,1]))
        for m in ms:
            h = g-set(m)
            assert tuple(a-b for a,b in zip(params(g),params(h)))==(0,-6,0,6)
            ps = parity_decomposition(h)
            assert set(check(ps,h,n//2).values())=={1}
            ways = direct(ps,g,m)
            if not ways and not hist[0]:
                print("Direct UNKNOWN",m,ps)
            hist[ways]+=1
    print("All 15 matchings, 48 orders with orientations per input, histogram",sorted(hist.items()))
    print(STATS)

def bounded(p,g,m,blocks=0):
    """Any successful One or Block with at most this many spent blocks."""
    if not m:
        check(p,g,len(p))
        return p
    tab=table(p)
    options=[]
    for a,b in sorted(m):
        for x,s in ((a,b),(b,a)):
            for w,y in forest(p,x,tab[s]):
                if y is None or blocks:
                    options.append((x,w,y))
    for x,w,y in sorted(options,key=lambda opt: opt[-1] is not None):
        q,left=edit(p,g,m,x,[(w,y)])
        sol=bounded(q,g,left,blocks-int(y is not None))
        if sol:
            return sol
    return None


def simultaneous(p,g,m):
    """Compute each One on the same lists, editing disjoint path sets only."""
    ways=[]
    for a,b in sorted(m):
        opts=[]
        for x,s in ((a,b),(b,a)):
            for w,y in forest(p,x,table(p)[s]):
                if y is None:
                    opts.append((x,w,{i for i,_ in w}))
        ways.append(opts)
    for selection in product(*ways):
        if sum(len(idx) for _,_,idx in selection)!=len(set().union(*(i for _,_,i in selection))):
            continue
        out=list(p)
        for x,w,idx in selection:
            q,_=edit(p,g,m,x,[(w,None)])
            for i in idx:
                out[i]=q[i]
        check(out,g,len(p))
        return tuple(out)
    return None


def hybrid(ps,g,x,leaves,ab):
    star={edge(x,l) for l in leaves}
    missing=star|{ab}
    for c,s in (ab,ab[::-1]):
        for w,y in forest(ps,c,table(ps)[s]):
            assert y is None
            p,m=edit(ps,g,missing,c,[(w,y)])
            assert m==star
            start=[table(p)[z][0] for z in sorted(leaves)]
            routes=forest(p,x,start,True)
            assert sum(b is not None for _,b in routes)<=1
            chosen={}
            for path,b in routes:
                chosen[path[-1][0] if b is None else -1]=(path,b)
            q,rest=edit(p,g,m,x,list(chosen.values()))
            answer=bounded(q,g,rest,1)
            if answer:
                return answer
    return None


def clip(p,g,n):
    assert sum(n in q for q in p)==1
    out=[]
    for q in p:
        if n in q:
            assert n in (q[0],q[-1])
            q=q[1:] if q[0]==n else q[:-1]
        if len(q)>1:
            out.append(q)
    check(out,g-{(6,n)},len(p))


def bad_first():
    def digits(row):
        return tuple(tuple(map(int,w)) for w in row.split())
    p=digits('0567243 51649 7035214 628 237401')
    m={(0,2),(1,3),(4,5)}
    g=graph(p)|m
    assert graph(p)&m==set()
    assert set(check(p,g-m,5).values())=={1}
    assert direct(p,g,m)==3
    target=digits('05672431 61549 7035214 04628 473201')
    check(target,g,5)
    for c,u,record in [(0,2,'0342765 051649 7041253 628 473201'),
                       (2,0,'7650243 251649 5307214 628 237401')]:
        routes=forest(p,c,table(p)[u])
        assert len(routes)==1 and routes[0][-1] is None
        q,left=edit(p,g,m,c,routes)
        assert q==digits(record)
        assert bounded(q,g,left,0) is None
        # Full tree of subsequent direct routes, including branches at surplus ends.
        possible=[]
        for a,b in sorted(left):
            for x,y in ((a,b),(b,a)):
                possible.extend((x,y,w) for w,stop in forest(q,x,table(q)[y]) if stop is None)
        assert len(possible)==1
        x,y,w=possible[0]
        assert (x,y)==((5,4) if c==0 else (1,3))
        r,last=edit(q,g,left,x,[(w,None)])
        a,b=next(iter(last))
        stops=[sorted(stop for _,stop in forest(r,h,table(r)[z])) for h,z in [(a,b),(b,a)]]
        assert stops==([[2],[2]] if c==0 else [[0,3],[3]])
    q=p
    for c,u in [(1,3),(4,5),(0,2)]:
        hit=next(r for r in forest(q,c,table(q)[u]) if r[1] is None)
        q,m=edit(q,g,m,c,[hit])
    assert q==target and not m
    print('Ten-vertex direct obstruction: both first orientations of 02 fail, alternate 13 45 02 verified')


def hostile():
    rng=Random(3019583)
    totals=Counter()
    cases=[(False,8),(False,10),(True,9),(True,11)]
    for seven,n in cases:
        g=full_case(rng,n,seven,.84)
        old=g-{(6,n)} if seven else g
        for x in range(6):
            for ab in combinations(sorted(CORE-{x}),2):
                leaves=CORE-{x,*ab}
                dropped={edge(x,l) for l in leaves}|{ab}
                h=g-dropped
                assert tuple(a-b for a,b in zip(params(old),params(h)))==((-1,-8,0,3) if seven else (0,-6,0,6))
                p=parity_decomposition(h)
                assert set(check(p,h,(n+seven)//2).values())=={1}
                sol=hybrid(p,g,x,leaves,ab)
                totals['hybrid inputs']+=1
                if sol:
                    totals['hybrid witnesses']+=1
                    check(sol,g,len(p))
                    if seven:clip(sol,g,n)
                else:totals['hybrid bounded UNKNOWN']+=1
        if seven:
            for m in matchings(tuple(range(6))):
                h=g-set(m)
                assert tuple(a-b for a,b in zip(params(old),params(h)))==(-1,-8,0,3)
                p=parity_decomposition(h)
                assert set(check(p,h,(n+1)//2).values())=={1}
                totals['K7 matchings']+=1
                totals['K7 successful orientation orders']+=direct(p,g,m)
                sol=bounded(p,g,set(m),1)
                if sol:
                    clip(sol,g,n)
                    totals['matching clips']+=1
                else:totals['K7 bounded UNKNOWN']+=1
    print('Hybrid and pendant',dict(totals))

    # Arbitrary intersections from dense odd graphs, then randomized
    # endpoint-preserving splices. Check graph and endpoints after each.
    counts=Counter()
    for i in range(120):
        n=8+2*(i%6)
        g=full_case(rng,n,density=rng.uniform(.4,1))
        m=rng.choice(list(matchings(tuple(range(6)))))
        h=g-set(m)
        order=list(range(n))
        rng.shuffle(order)
        p=parity_decomposition({edge(order[a],order[b]) for a,b in h})
        p=tuple(tuple(order.index(v) for v in q) for q in p)
        ends=check(p,h,n//2)
        assert set(ends.values())=={1}
        for _ in range(15):
            a=rng.randrange(len(p))
            q=p[a][::rng.choice([-1,1])]
            if len(q)<3:continue
            cut=rng.randrange(1,len(q)-1)
            b,j=table(p)[q[cut]][0]
            t=p[b][::-1] if j else p[b]
            if set(q[:cut]) & set(t):continue
            out=list(p)
            out[a],out[b]=q[:cut]+t,q[cut:]
            p=tuple(out)
            assert check(p,h,len(p))==ends
            counts['accepted splices']+=1
        ways=direct(p,g,m)
        counts['tested']+=1
        if not ways:
            counts['direct UNKNOWN']+=1
        if simultaneous(p,g,set(m)):
            counts['simultaneous']+=1
        # Force a real Block whenever the first insertion permits one.
        a,b=m[0]
        r=forest(p,a,table(p)[b])[0]
        q,left=edit(p,g,set(m),a,[r])
        for x,y in (m[1],m[1][::-1],m[2],m[2][::-1]):
            bad=next((route for route in forest(q,x,table(q)[y]) if route[1] is not None),None)
            if bad:
                assert bad[1]==b
                q2,left2=edit(q,g,left,x,[bad])
                counts['forced Block']+=1
                witness=bounded(q2,g,left2,1)
                if witness:
                    check(witness,g,len(p))
                    counts['forced Block then solved']+=1
                else:counts['forced Block then UNKNOWN']+=1
                break
    print('Randomized relabels and separator exchanges',dict(counts))
    # New reduced graph and new parity decomposition at each centre.
    for name,src in [('Base',base()),('Perm',permuted()),('Hard',harder())]:
        _,g,_=setup(src)
        tally=Counter()
        for x in range(6):
            missing={edge(x,y) for y in CORE-{x}}
            p=parity_decomposition(g-missing)
            assert set(check(p,g-missing,len(src)).values())=={1}
            sol=bounded(p,g,missing,0)
            tally['centre success' if sol else 'centre UNKNOWN']+=1
        for m in matchings(tuple(range(6))):
            p=parity_decomposition(g-set(m))
            sol=bounded(p,g,set(m),1)
            tally['matching success' if sol else 'matching UNKNOWN']+=1
        print(name,dict(tally))
    rows,tags=tagged(metadata=True)
    h=graph(rows)
    p=check(rows,h,1743)
    assert (len(p),len(h),len(rows))==(3486,7186,1743) and set(p.values())=={1}
    seen=set()
    for i,j,keep,r,p,g in stages(rows):
        seen.add((i,j))
        closure(p,tags,i)
        for a,b in ((0,j),(j,0)):
            for w,stop in forest(p,a,table(p)[b]):
                assert stop in CORE-{i}
                q,m=edit(p,g,{edge(0,j)},a,[(w,stop)])
                closure(q,tags,i)
    assert len(seen)==8
    print('Tagged 3486/7186/1743, checked closure and first Block for all 8 orders')
    alternative_tagged(rows)


def control_tests():
    target={(1,2),(2,3),(3,4)}
    check([[1,2,3],[3,4]],target,2)
    negative=[
        ([[1,2],[2,3],[3,4]],target,2), # budget
        ([[1,2,3,4],[4]],target,2), # empty
        ([[1,2,3,1]],{(1,2),(2,3),(1,3)},1), # repeat
        ([[1,2,3,4],[3,2]],target,2), # double
        ([[1,2,3]],target,1), # missing
        ([[1,2,3,5]],target,1), # forbidden
        ([[1,2,3,4]],target|{(2,1)},1), # malformed
        ([[]],set(),1)]
    for rows,g,b in negative:
        try:
            check(rows,g,b)
        except AssertionError:
            continue
        raise RuntimeError('accepted a corrupted witness')
    print('Rejected corruptions',len(negative),'of',len(negative))


def path_cases():
    def lists(paths,cycles,outputs):
        ref=[tuple(w) for w in paths]+[tuple(w+w[0]) for w in cycles]
        target=graph(ref)
        assert all(len(w)==len(set(w)) and len(w)>=3 for w in cycles)
        check(outputs,target,len(paths)+len(cycles))
    lists(['tabcdz'],['adtcz'],['badzct','bcdtaz'])
    for h in range(1,6):
        x='12345'[:h]
        lists(['tabcdz'],['cadb'+x],['tadcb1','zdbac'+x[::-1]])
    # Five common contacts. Include endpoints to test the extensions.
    contacts='ABCDE'
    tails=['rA','sB','tC']
    paths=[u+v for u,v in zip(tails,['051423','102534','213045'])]
    tr=str.maketrans('ABC012345','BCA120453')
    w='A2B3C5D0E4'
    paths.extend((w,w.translate(tr),w.translate(tr).translate(tr)))
    target=graph(tails)|{edge(v,w) for v,w in combinations('012345',2)}
    target|={edge(v,w) for v in contacts for w in '012345'}
    check(paths,target,6)
    print('Four-cycle special paths, five common contacts and linkage tests passed')


def integer_parts(d,limit=6):
    if not d:
        yield ()
    else:
        for i in range(min(d,limit),0,-1):
            for p in integer_parts(d-i,i):
                yield (i,)+p


def payments():
    F=Fraction
    alpha=F(5,8)
    assert [F(19,30)-alpha,F(12,19)-alpha,F(17,27)-alpha]==[F(1,120),F(1,152),F(1,216)]
    eps=F(1,1000)
    A,beta=76-eps,F(55,6)
    assert alpha<A/120==F(25333,40000)<F(19,30)
    assert 16*2==10*3+2
    def L(m):return max(0,120*(m+1)-A*(2*m+1)+15*(2*m-2))
    def weight(D):return max(0,120-6*(A-60)-max(6,D-5)*(A-75))
    seven=120-7*(A-60)
    assert seven==8+7*eps and weight(10)==18+12*eps
    assert weight(10)-seven==10+5*eps and A+60-L(1)>120
    assert L(6)==2+13*eps and L(7)==15*eps and L(8)==0
    assert A+6*beta>120 and 16*beta>120
    for m in range(1,501):
        n=2*m+1
        assert L(m)==max(0,14-2*m+n*eps)<=15
        assert 5*n-(2*m-2)+1==8*(m+1)
        assert 10*n-(2*m-2)+2*(m==1)>=16*(m+1)
        assert A*n-beta*(2*m-2)+(240-3*A)*(m==1)>=120*(m+1)
        assert 5*n-(2*m-2)-1>=8*m
        if m>=2:
            for centres in [1,2]:
                bound=2*m-2-2*centres
                assert 5*n-bound-centres>=8*(m+1)
                assert A*n-15*bound-centres*weight(10)>=120*(m+1)
                assert 5*n-(2*m-8)-1>=8*(m+1)
    for i in range(1,4):
        assert 5+6-i>=8
    for p,q in product(range(10),repeat=2):
        assert 6*p+7*q+2*p+q==8*(p+q)
    for k1,k2 in product([5,6],repeat=2):
        flip=k1+k2+int(k1==6)+int(k2==6)
        assert flip-1>=8 and all((k-(k==6))//2<=2 for k in [k1,k2])
    minima={10:4,12:4,14:3,16:2,18:1}
    low=F(100)
    minpay={}
    for D in range(10,4001,2):
        assert weight(D)>=weight(D+2)
        assert 6*(A-60)+max(6,D-5)*(A-75)+weight(D)>=120
        h0=minima.get(D,0)
        for h in range(h0):
            k=D-h
            gain=k-(h%2)
            assert 10+gain>=16
            assert [D//2,(D-1)//2,(D-1)//2,(D-4)//2][h] <= [9,7,6,4][h]
        need=h0+F(max(0,D-h0-8),3)
        assert need>=4
        if D<=20:minpay[D]=need
        odd={10:4,12:3,14:2,16:3}.get(D,2)
        leaves={12:1,14:2,18:6}.get(D,0)
        charge=max(F(weight(D),6),seven/7)
        assert charge<=odd*F(5,6)+leaves*F(3,7)
        if D==14:
            assert charge-3*F(5,6)==F(1,400)
            assert charge<=3*F(5,6)+F(3,7)
        for h in range(odd,min(D,odd+6)+1):
            need_leaves={(12,3):1,(14,2):2,(14,3):1,(18,2):6}.get((D,h),0)
            assert charge<=h*F(5,6)+need_leaves*F(3,7)
    for k in range(4,10001):
        a=k+k%2
        t=k//2
        r7=(t+6)//7
        r8=(t+7)//8
        r9=(t+8)//9
        if k in (4,6):assert 4+k>=8*r7
        if k>=7:assert a>=8*r7
        if k>=9:
            margin=2*a-16*r9-F(k,3)
            low=min(low,margin)
            assert margin>=0
        charge=L(6)*(F(8,6)+F(1,7)) if k==9 else k*L(6)/6
        if k==9 or 11<=k<=16:
            assert 15*a-120*r8>=charge+3*k
        if k>=8:
            B=30*t-120*r8
            assert B>=0 and B+3>=charge
        if k>=18 and k%2==0:
            assert A+k*beta>=120*r8
            if t%8 in [0,1]:assert k*beta>=120*((t-1+7)//8)
            else:assert A+(k-2)*beta>=120*(1+(t-7+7)//8)
    assert L(6)*(F(8,6)+F(1,7))<3 and L(7)/6<L(6)/7
    parts=[p for d in range(1,7) for p in integer_parts(d)]
    assert [p for p in parts if sum(x>=2 for x in p)>2]==[(2,2,2)]
    print('Potential checks m=1..500, D=10..4000 even, k=4..10000, partitions',len(parts))
    print('Main minimum star margin',low,'representative payments',dict(minpay))
    print('Seed charges order 13, 15 and k=9',L(6),L(7),L(6)*(F(8,6)+F(1,7)))
    print('Rates',alpha,'<',A/120,'<',F(19,30),'improvement',F(19,30)-alpha)


def hygiene():
    root=Path(__file__).resolve().parent
    audited=[]
    for f in sorted(root.rglob('*')):
        if not f.is_file() or '__pycache__' in f.parts or f.suffix=='.pyc':
            continue
        s=f.read_text(encoding='utf-8')
        assert chr(0x2014) not in s,f
        assert ('-'*3) not in s,f
        if f.suffix=='.py':
            assert 'import sys\nif not __debug__: sys.exit(1)' in s
        audited.append(str(f.relative_to(root)))
    print('U+2014 and triple-hyphen count 0, checks tree',audited)


if __name__=='__main__':
    start=perf_counter()
    control_tests()
    path_cases()
    bad_first()
    tables_file=Path(__file__).with_name('packet9_tables.md')
    table_audit(tables_file.read_text(encoding='utf-8'))
    payments()
    print('Seed 583, all 15 matchings in each of 60 dense examples')
    sample_match(trials=60)
    print('Seed 3019583')
    hostile()
    print('Combined counters',dict(STATS))
    print('Bounded search misses are UNKNOWN. No solver verdict is used.')
    hygiene()
    print('PASS, runtime %.3f seconds'%(perf_counter()-start))
