import time

INF = float("inf")
# ---------------- DATA ----------------
LOK = ["A", "B", "P1", "P2", "P3", "P4", "P5"]
IDX = {n: i for i, n in enumerate(LOK)}
BERAT = {"P1": 20, "P2": 50, "P3": 40, "P4": 70, "P5": 30}
TRUK = {"A": [("Truck 1", 200), ("Truck 2", 150)], "B": [("Truck 1", 200), ("Truck 2", 150)]}
SPEED, UNLOAD_MIN, FIXED, PER_KM, START = 30.0, 10.0, 50000, 10000, 8.0
EDGES = {("A","P1"):5, ("A","P2"):10, ("A","P3"):12, ("A","P4"):8, ("A","P5"):15,
         ("B","P1"):10, ("B","P2"):15, ("B","P3"):6, ("B","P4"):5, ("B","P5"):9,
         ("P1","P2"):5, ("P1","P4"):6, ("P1","P5"):8,
         ("P2","P4"):7, ("P2","P5"):9, ("P3","P4"):10, ("P3","P5"):2}   # selain ini = "-" (tidak ada jalan langsung)

def raw_matrix():
    n = len(LOK); D = [[INF] * n for _ in range(n)]
    for i in range(n): D[i][i] = 0
    for (a, b), w in EDGES.items(): D[IDX[a]][IDX[b]] = D[IDX[b]][IDX[a]] = w
    return D

def floyd_warshall(D):
    n = len(D); D = [r[:] for r in D]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if D[i][k] + D[k][j] < D[i][j]: D[i][j] = D[i][k] + D[k][j]
    return D

def kruskal_mst(D, V):
    parent = {v: v for v in V}
    def find(x):
        while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x]
        return x
    out = []
    for w, a, b in sorted((D[V[i]][V[j]], V[i], V[j]) for i in range(len(V)) for j in range(i + 1, len(V))):
        ra, rb = find(a), find(b)
        if ra != rb: parent[ra] = rb; out.append((a, b))
    return out

def min_weight_matching(D, odd):
    k = len(odd)
    if k > 14:
        left, pairs = set(odd), []
        while left:
            a = left.pop(); b = min(left, key=lambda x: D[a][x]); left.remove(b); pairs.append((a, b))
        return pairs
    memo = {}  # memoization manual: mask -> (biaya, pasangan)

    def f(mask):
        if mask in memo: return memo[mask]
        if mask == (1 << k) - 1: return 0, ()
        i = next(x for x in range(k) if not mask >> x & 1)
        best = (INF, ())
        for j in range(i + 1, k):
            if mask >> j & 1: continue
            c, rest = f(mask | 1 << i | 1 << j);
            c += D[odd[i]][odd[j]]
            if c < best[0]: best = (c, ((odd[i], odd[j]),) + rest)
        memo[mask] = best
        return best
    return list(f(0)[1])

def euler_circuit(V, edges, start):       # Hierholzer
    adj = {v: [] for v in V}
    for a, b in edges: adj[a].append(b); adj[b].append(a)
    stack, circ = [start], []
    while stack:
        v = stack[-1]
        if adj[v]: u = adj[v].pop(); adj[u].remove(v); stack.append(u)
        else: circ.append(stack.pop())
    return circ

def tour_len(D, depot, order):
    p = [depot] + list(order) + [depot]
    return sum(D[a][b] for a, b in zip(p, p[1:]))

def christofides(D, depot, custs):
    if not custs: return 0, []
    V = [depot] + list(custs)
    mst = kruskal_mst(D, V)                                           # 1. MST
    deg = {v: 0 for v in V}
    for a, b in mst: deg[a] += 1; deg[b] += 1
    odd = [v for v in V if deg[v] % 2]                                # 2. simpul berderajat ganjil
    circ = euler_circuit(V, mst + min_weight_matching(D, odd), depot) # 3-4. matching minimum + sirkuit Euler
    seen, order = set(), []
    for v in circ:                                                    # 5. shortcut
        if v not in seen: seen.add(v); order.append(v)
    order = [v for v in order if v != depot]
    return tour_len(D, depot, order), order


def alokasi_awal(D, slots, weight, depots):
    """Greedy gudang terdekat yang sadar kapasitas + BFD."""
    groups = [[] for _ in slots]; load = [0] * len(slots); gagal = []
    for c in sorted(weight, key=lambda c: -weight[c]):                # terberat dulu
        for d in sorted(depots, key=lambda d: D[IDX[d]][IDX[c]]):     # gudang terdekat dulu
            fits = [s for s, (dn, _, cap) in enumerate(slots)
                    if dn == d and load[s] + weight[c] <= cap]
            if fits:
                s = min(fits, key=lambda s: slots[s][2] - load[s] - weight[c])  # sisa ruang terkecil
                groups[s].append(c); load[s] += weight[c]
                break
        else:
            gagal.append(c)                                           # tidak muat di gudang mana pun
    return groups, gagal

def biaya_plan(D, slots, groups):
    """Biaya total = sum(Rp50.000 + Rp10.000 x jarak rute) untuk tiap truk yang berisi."""
    return sum((FIXED + christofides(D, IDX[d], [IDX[c] for c in g])[0] * PER_KM) if g else 0
               for (d, n, cap), g in zip(slots, groups))

# ---------------- Local Search setelah BFD: relocate dan swap antar truk ----------------
def local_search(D, slots, groups, weight):
    groups = [list(g) for g in groups]
    load = lambda t: sum(weight[c] for c in groups[t])
    best = biaya_plan(D, slots, groups); langkah = 0; improved = True
    while improved:
        improved = False
        for a in range(len(slots)):
            for c in list(groups[a]):
                for b in range(len(slots)):                      # relocate c: a -> b
                    if b == a or load(b) + weight[c] > slots[b][2]: continue
                    groups[a].remove(c); groups[b].append(c)
                    cost = biaya_plan(D, slots, groups)
                    if cost < best - 1e-9: best = cost; langkah += 1; improved = True; break
                    groups[b].remove(c); groups[a].append(c)
                if improved: break
                for b in range(a + 1, len(slots)):               # swap c (di a) dengan e (di b)
                    for e in list(groups[b]):
                        if load(a) - weight[c] + weight[e] > slots[a][2]: continue
                        if load(b) - weight[e] + weight[c] > slots[b][2]: continue
                        groups[a].remove(c); groups[b].remove(e); groups[a].append(e); groups[b].append(c)
                        cost = biaya_plan(D, slots, groups)
                        if cost < best - 1e-9: best = cost; langkah += 1; improved = True; break
                        groups[a].remove(e); groups[b].remove(c); groups[a].append(c); groups[b].append(e)
                    if improved: break
                if improved: break
            if improved: break
    return groups, best, langkah

def plan_dari(slots, groups):
    plan = {}
    for (d, n, cap), g in zip(slots, groups): plan.setdefault(d, []).append((n, cap, g))
    return plan

# ---------------- Greedy jadwal: semua truk berangkat bersamaan ----------------
def hm(h):
    m = int(round(h * 60));
    return f"{m // 60:02d}:{m % 60:02d}"

def jadwal(D, depot, order):
    if len(order) > 1 and D[depot][order[-1]] < D[depot][order[0]]: order = order[::-1]
    t, prev, stops = START, depot, []
    for c in order:
        t += D[prev][c] / SPEED + UNLOAD_MIN / 60; stops.append((c, t)); prev = c
    return order, stops, t + D[prev][depot] / SPEED

def solusi(D, plan, judul):
    total_km = total_cost = fin = 0; trucks = 0
    print(f"\n=== {judul} ===")
    for dep, lst in plan.items():
        for nama, cap, g in lst:
            if not g: continue
            km, order = christofides(D, IDX[dep], [IDX[c] for c in g])
            order, stops, back = jadwal(D, IDX[dep], order)
            load = sum(BERAT[c] for c in g); cost = FIXED + km * PER_KM
            print(f"Gudang {dep} - {nama}: {dep} -> {' -> '.join(LOK[c] for c in order)} -> {dep}")
            print(f"   jarak {km:g} km | muatan {load}/{cap} kg ({load/cap:.0%}) | biaya Rp{cost:,.0f}")
            print("   jadwal: " + ", ".join(f"{LOK[c]}@{hm(t)}" for c, t in stops) + f", kembali {hm(back)}")
            total_km += km; total_cost += cost; fin = max(fin, back); trucks += 1
    print(f"TOTAL jarak {total_km:g} km | biaya Rp{total_cost:,.0f} | selesai {hm(fin)} ({fin-START:.2f} jam) | truk dipakai {trucks}")
    return total_km, total_cost, fin

def main():
    if sum(BERAT.values()) > sum(c for d in TRUK for _, c in TRUK[d]):
        print("Tidak ada solusi (total berat melebihi total kapasitas)");
        return
    raw = raw_matrix()
    D = floyd_warshall(raw)
    print("Jarak yang berubah setelah Floyd-Warshall:")
    for i in range(len(LOK)):
        for j in range(i + 1, len(LOK)):
            if raw[i][j] != D[i][j]:
                print(f"  {LOK[i]}-{LOK[j]}: {raw[i][j]:g} -> {D[i][j]:g}")
    print("\nMatriks jarak lengkap (km):")
    print("      " + " ".join(f"{n:>3}" for n in LOK))
    for i, n in enumerate(LOK): print(f"{n:>4}  " + " ".join(f"{D[i][j]:>3g}" for j in range(len(LOK))))

    custs = [IDX[c] for c in BERAT]; depots = ["A", "B"]
    slots = [(d, n, c) for d in depots for n, c in TRUK[d]]
    print(f"\nTotal berat {sum(BERAT.values())} kg")

    depots = ["A", "B"]
    ...
    # 1+2. Greedy gudang terdekat yang sadar kapasitas + BFD
    awal, gagal = alokasi_awal(D, slots, BERAT, depots)
    if gagal:
        print("Tidak ada solusi. Paket tak terangkut:", gagal);
        return
    print("\nAlokasi awal (Greedy gudang + BFD):",
          {f"{d}-{n}": g for (d, n, _), g in zip(slots, awal)})

    # 3. Local Search
    gl, _, langkah = local_search(D, slots, awal, BERAT)
    solusi(D, plan_dari(slots, gl), f" Greedy gudang + BFD + Local Search ({langkah} langkah) + Christofides")
    #print(f"Execution time: {timer_end - timer_start:.4f} seconds")

if __name__ == "__main__":
    main()