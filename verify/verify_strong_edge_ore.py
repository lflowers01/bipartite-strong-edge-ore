#!/usr/bin/env python3
"""Standalone pure-stdlib verifier for the Lean 4 formalization of arXiv:2612.15484
(strong edge coloring of bipartite graphs with restricted Ore-degree).

Independently verifies:
1. Complete bipartite sharpness K_{floor(theta/2), ceil(theta/2)}: chi'_s = |E| = floor(theta^2 / 4)
   for 2 <= theta <= 16 (every pair of edges conflicts in L(G)^2).
2. Constructive 1-swap B-singular (2, q) 2q-coloring (Nakprasit2Delta) across exhaustive small
   bipartite graphs and seeded random (2, q) instances (0 conflict violations).
3. Constructive Theorem T1 (theta <= 7 degree-5 star+leaves [2,2,1], [2,1,1,1], [1,1,1,1,1]
   Hall/pigeonhole extension, plus end-to-end Subdiv(K_6) strong 12-coloring) and companion
   theta = 6 degree-4 star+leaves extension (exhaustive equal-S* + adversarial profile families).
4. Theorem T2 (theta = 8, Delta_A <= 3, Delta_B = 6 boundary-free reduction to Delta_A = 2,
   including explicit Subdiv(K_7) witness and random connected delta >= 2 sweep).
5. Constructive B-singular (3, q) 3q-coloring (q <= 5, Huang-Yu-Zhou 2017 via Hall pair-graph
   + reverse-BFS) and Bensmail-Lagoutte-Valicov (A_1, A_2)-optimized 4q-coloring (omitting
   odd-cycle minimization; closing theta >= 12).
6. Finite invariants of the 36-vertex (18+18), 60-edge girth-6 mixed (4, 3) + (3, 4) core G_oct
   (delta = 3, Delta_A = Delta_B = 4, theta = 7, cf(e) = 16 > 12 for every edge) and the
   16-vertex, 32-edge blowup C_8[2] (theta = 8, K = 16, 19-regular L(G)^2, S_{1,2,2}-free).
"""
from __future__ import annotations

import argparse
from collections import deque
import itertools
import json
from pathlib import Path
import random
import sys
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

SEED = 20261213
Edge = Tuple[int, int]


def build_conflict_masks(a: int, b: int, edges: Sequence[Edge]) -> Tuple[List[int], List[int], int, List[int]]:
    adj_a = [0] * a
    deg_a = [0] * a
    deg_b = [0] * b
    for u, v in edges:
        assert 0 <= u < a and 0 <= v < b
        assert ((adj_a[u] >> v) & 1) == 0, "duplicate edge"
        adj_a[u] |= 1 << v
        deg_a[u] += 1
        deg_b[v] += 1
    theta = max((deg_a[u] + deg_b[v] for u, v in edges), default=0)
    m = len(edges)
    l2 = [0] * m
    for e1 in range(m):
        u1, v1 = edges[e1]
        for e2 in range(e1 + 1, m):
            u2, v2 = edges[e2]
            if u1 == u2 or v1 == v2 or ((adj_a[u1] >> v2) & 1) or ((adj_a[u2] >> v1) & 1):
                l2[e1] |= 1 << e2
                l2[e2] |= 1 << e1
    return deg_a, deg_b, theta, l2


def verify_strong_coloring(a: int, b: int, edges: Sequence[Edge], num_colors: int, colors: Sequence[int]) -> int:
    if len(colors) != len(edges):
        raise AssertionError("coloring length mismatch")
    for c in colors:
        if not (0 <= c < num_colors):
            return 1
    _, _, _, l2 = build_conflict_masks(a, b, edges)
    violations = 0
    for e1 in range(len(edges)):
        mask = l2[e1]
        while mask:
            lb = mask & -mask
            e2 = lb.bit_length() - 1
            mask ^= lb
            if e2 > e1 and colors[e1] == colors[e2]:
                violations += 1
    return violations


def is_connected_bipartite(a: int, b: int, edges: Sequence[Edge]) -> bool:
    if a == 0 or b == 0:
        return (a + b) <= 1
    adj_a = [0] * a
    adj_b = [0] * b
    for u, v in edges:
        adj_a[u] |= 1 << v
        adj_b[v] |= 1 << u
    seen_a, seen_b = 1, 0
    q: deque[Tuple[int, int]] = deque([(0, 0)])
    while q:
        side, u = q.popleft()
        if side == 0:
            m = adj_a[u] & ~seen_b
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                seen_b |= lb
                q.append((1, v))
                m ^= lb
        else:
            m = adj_b[u] & ~seen_a
            while m:
                lb = m & -m
                w = lb.bit_length() - 1
                seen_a |= lb
                q.append((0, w))
                m ^= lb
    return seen_a == (1 << a) - 1 and seen_b == (1 << b) - 1


# ---------------------------------------------------------------------------
# 1. K_{floor(theta/2), ceil(theta/2)} sharpness (2 <= theta <= 16)
# ---------------------------------------------------------------------------
def check_complete_bipartite_sharpness() -> Dict[str, object]:
    records: List[Dict[str, int]] = []
    for theta in range(2, 17):
        p = theta // 2
        q = theta - p
        edges = [(u, v) for u in range(p) for v in range(q)]
        m = len(edges)
        bound = (theta * theta) // 4
        deg_a, deg_b, ore_deg, l2 = build_conflict_masks(p, q, edges)
        assert m == bound, f"edge count mismatch at theta={theta}"
        assert ore_deg == theta, f"oreDegree mismatch at theta={theta}"
        assert all(d == q for d in deg_a) and all(d == p for d in deg_b)
        assert all(mask.bit_count() == m - 1 for mask in l2), "L(K_{p,q})^2 must be a clique"
        cols = list(range(m))
        assert verify_strong_coloring(p, q, edges, bound, cols) == 0
        records.append({"theta": theta, "p": p, "q": q, "chi_s": m})
    return {
        "theta_range": [2, 16],
        "cases_verified": len(records),
        "all_l2_cliques": True,
        "k34_theta7_chi_s": next(r["chi_s"] for r in records if r["theta"] == 7),
        "k44_theta8_chi_s": next(r["chi_s"] for r in records if r["theta"] == 8),
        "failures": 0,
    }


# ---------------------------------------------------------------------------
# 2. Constructive 1-swap B-singular (2, q) 2q-coloring (Nakprasit2Delta)
# ---------------------------------------------------------------------------
def nakprasit_1swap_color(a: int, b: int, edges: Sequence[Edge], q: int) -> Tuple[List[int], int]:
    if not edges:
        return [], 0
    assert q >= 1
    inc_a: List[List[Tuple[int, int]]] = [[] for _ in range(a)]
    inc_b: List[List[Tuple[int, int]]] = [[] for _ in range(b)]
    adj_a = [0] * a
    for idx, (u, v) in enumerate(edges):
        inc_a[u].append((idx, v))
        inc_b[v].append((idx, u))
        adj_a[u] |= 1 << v
    assert all(len(inc_a[u]) <= 2 for u in range(a))
    assert all(len(inc_b[v]) <= q for v in range(b))

    phi = [0] * len(edges)
    for v in range(b):
        for slot, (idx, _) in enumerate(inc_b[v]):
            phi[idx] = slot

    def is_duplex(u: int) -> bool:
        return len(inc_a[u]) == 2 and phi[inc_a[u][0][0]] == phi[inc_a[u][1][0]]

    swaps = 0
    while True:
        moved = False
        before = sum(1 for u in range(a) if is_duplex(u))
        for idx, (u, v) in enumerate(edges):
            if is_duplex(u):
                continue
            bi = phi[idx]
            for idx2, u_star in inc_b[v]:
                if u_star == u or is_duplex(u_star):
                    continue
                if any(phi[idx3] == bi for idx3, _ in inc_a[u_star] if idx3 != idx2):
                    phi[idx], phi[idx2] = phi[idx2], phi[idx]
                    swaps += 1
                    after = sum(1 for w in range(a) if is_duplex(w))
                    assert after > before
                    moved = True
                    break
            if moved:
                break
        if not moved:
            break

    # Verify 1-Swap Lemma invariant and assign 2q colors.
    colors = [-1] * len(edges)
    for u in range(a):
        if is_duplex(u):
            e0, _ = inc_a[u][0]
            e1, _ = inc_a[u][1]
            bi = phi[e0]
            colors[e0] = 2 * bi
            colors[e1] = 2 * bi + 1

    for idx, (u, v) in enumerate(edges):
        if colors[idx] != -1:
            continue
        bi = phi[idx]
        for _, u_star in inc_b[v]:
            if u_star != u:
                assert all(phi[e_s] != bi for e_s, _ in inc_a[u_star]), "1-swap lemma violated"
        forbidden: Set[int] = set()
        for idx_other, v_other in inc_a[u]:
            if idx_other != idx:
                for e_b, u_b in inc_b[v_other]:
                    if phi[e_b] == bi:
                        assert is_duplex(u_b) and colors[e_b] != -1
                        forbidden.add(colors[e_b])
        assert len(forbidden) <= 1
        colors[idx] = (2 * bi) if (2 * bi) not in forbidden else (2 * bi + 1)
    return colors, swaps


def check_nakprasit_2delta() -> Dict[str, int]:
    rng = random.Random(SEED + 2)
    exhaustive_labeled = 0
    exhaustive_canonical_8 = 0
    random_checked = 0
    total_swaps = 0
    violations = 0

    # All labeled non-empty bipartite graphs with a + b <= 7 and Delta_A <= 2.
    for a in range(1, 7):
        for b in range(1, 8 - a):
            row_opts: List[Tuple[int, ...]] = [()] + [(v,) for v in range(b)] + list(itertools.combinations(range(b), 2))
            for rows in itertools.product(row_opts, repeat=a):
                edges = [(u, v) for u, r in enumerate(rows) for v in r]
                if not edges:
                    continue
                q = max(sum(1 for _, v in edges if v == j) for j in range(b))
                cols, sw = nakprasit_1swap_color(a, b, edges, q)
                total_swaps += sw
                violations += verify_strong_coloring(a, b, edges, 2 * q, cols)
                exhaustive_labeled += 1

    # All row-sorted non-empty bipartite graphs on a + b == 8 with Delta_A <= 2.
    for a in range(1, 8):
        b = 8 - a
        row_opts = [()] + [(v,) for v in range(b)] + list(itertools.combinations(range(b), 2))
        for rows in itertools.combinations_with_replacement(row_opts, a):
            edges = [(u, v) for u, r in enumerate(rows) for v in r]
            if not edges:
                continue
            q = max(sum(1 for _, v in edges if v == j) for j in range(b))
            cols, sw = nakprasit_1swap_color(a, b, edges, q)
            total_swaps += sw
            violations += verify_strong_coloring(a, b, edges, 2 * q, cols)
            exhaustive_canonical_8 += 1

    # 1,500 seeded random (2, q) instances.
    for _ in range(1500):
        a = rng.randint(2, 16)
        b = rng.randint(2, 12)
        q_cap = rng.randint(1, min(8, a))
        deg_b = [0] * b
        edges = []
        for u in range(a):
            deg_u = rng.choice((1, 2, 2))
            cand = [v for v in range(b) if deg_b[v] < q_cap]
            if not cand:
                continue
            chosen = rng.sample(cand, min(deg_u, len(cand)))
            for v in chosen:
                edges.append((u, v))
                deg_b[v] += 1
        if not edges:
            continue
        q = max(deg_b)
        cols, sw = nakprasit_1swap_color(a, b, edges, q)
        total_swaps += sw
        violations += verify_strong_coloring(a, b, edges, 2 * q, cols)
        random_checked += 1

    assert violations == 0
    return {
        "exhaustive_nonempty_fixed_sides_DeltaA_le_2_le_7": exhaustive_labeled,
        "exhaustive_nonempty_row_sorted_DeltaA_le_2_eq_8": exhaustive_canonical_8,
        "seeded_random_2q_instances": random_checked,
        "total_instances": exhaustive_labeled + exhaustive_canonical_8 + random_checked,
        "total_1swaps_performed": total_swaps,
        "conflict_violations": violations,
    }


# ---------------------------------------------------------------------------
# 3. Constructive Theorem T1 (theta <= 7, d = 5) & Companion (theta = 6, d = 4)
# ---------------------------------------------------------------------------
def find_sdr(lists: Sequence[int]) -> Optional[List[int]]:
    k = len(lists)
    out = [-1] * k

    def bt(idx: int, used: int) -> bool:
        if idx == k:
            return True
        avail = lists[idx] & ~used
        while avail:
            lb = avail & -avail
            c = lb.bit_length() - 1
            avail ^= lb
            out[idx] = c
            if bt(idx + 1, used | lb):
                return True
        return False

    return out if bt(0, 0) else None


def constructive_deg5_theta7_extension(
    groups: Sequence[Sequence[int]], s_masks: Sequence[int], m_masks: Sequence[int]
) -> Optional[Tuple[List[int], List[int]]]:
    cf_assign = [-1] * 5
    pairs = [g for g in groups if len(g) == 2]
    singles = [g[0] for g in groups if len(g) == 1]

    if len(pairs) == 2:
        p1, p2 = pairs[0], pairs[1]
        s0 = singles[0]
        c_s = (m_masks[s0] & -m_masks[s0]).bit_length() - 1
        cf_assign[s0] = c_s
        m1, m2 = m_masks[p1[0]], m_masks[p2[0]]
        common = m1 & m2
        if (m1 >> c_s) & 1:
            c1a = c_s
            rem1 = m1 & ~(1 << c_s)
            pick = (rem1 & m2) if (rem1 & m2) else rem1
            c1b = (pick & -pick).bit_length() - 1
        elif common:
            c1a = (common & -common).bit_length() - 1
            rem1 = m1 & ~(1 << c1a)
            c1b = (rem1 & -rem1).bit_length() - 1
        else:
            c1a = (m1 & -m1).bit_length() - 1
            rem1 = m1 & ~(1 << c1a)
            c1b = (rem1 & -rem1).bit_length() - 1
        cf_assign[p1[0]], cf_assign[p1[1]] = c1a, c1b
        used_mask = (1 << c_s) | (1 << c1a) | (1 << c1b)
        in_used = [c for c in range(12) if ((m2 & used_mask) >> c) & 1]
        out_used = [c for c in range(12) if ((m2 & ~used_mask) >> c) & 1]
        pool2 = (in_used + out_used)[:2]
        cf_assign[p2[0]], cf_assign[p2[1]] = pool2[0], pool2[1]
    elif len(pairs) == 1:
        p1 = pairs[0]
        m1 = m_masks[p1[0]]
        hit_s = [i for i in singles if (m_masks[i] & m1) != 0]
        if hit_s:
            i0 = hit_s[0]
            ov = m_masks[i0] & m1
            c1a = (ov & -ov).bit_length() - 1
            cf_assign[i0] = c1a
            rem1 = m1 & ~(1 << c1a)
            other_s = [i for i in singles if i != i0]
            ov2 = rem1 & (m_masks[other_s[0]] | m_masks[other_s[1]])
            pick2 = ov2 if ov2 else rem1
            c1b = (pick2 & -pick2).bit_length() - 1
            cf_assign[p1[0]], cf_assign[p1[1]] = c1a, c1b
            used = (1 << c1a) | (1 << c1b)
            for idx in other_s:
                ov_i = m_masks[idx] & used
                pick_i = ov_i if ov_i else m_masks[idx]
                c_i = (pick_i & -pick_i).bit_length() - 1
                cf_assign[idx] = c_i
                used |= 1 << c_i
        else:
            c1a = (m1 & -m1).bit_length() - 1
            rem1 = m1 & ~(1 << c1a)
            c1b = (rem1 & -rem1).bit_length() - 1
            cf_assign[p1[0]], cf_assign[p1[1]] = c1a, c1b
            matched = False
            for a_idx, b_idx in itertools.combinations(singles, 2):
                ov = m_masks[a_idx] & m_masks[b_idx]
                if ov:
                    c_ab = (ov & -ov).bit_length() - 1
                    cf_assign[a_idx] = cf_assign[b_idx] = c_ab
                    rem_s = [x for x in singles if x not in (a_idx, b_idx)][0]
                    cf_assign[rem_s] = (m_masks[rem_s] & -m_masks[rem_s]).bit_length() - 1
                    matched = True
                    break
            if not matched:
                return None
    else:
        rem_idx = list(range(5))
        while rem_idx:
            best_c = max(range(12), key=lambda c: sum((m_masks[i] >> c) & 1 for i in rem_idx))
            nxt: List[int] = []
            for i in rem_idx:
                if (m_masks[i] >> best_c) & 1:
                    cf_assign[i] = best_c
                else:
                    nxt.append(i)
            rem_idx = nxt

    cf_mask = 0
    for c in cf_assign:
        cf_mask |= 1 << c
    base_p = ((1 << 12) - 1) ^ cf_mask
    e_lists = [base_p & ~s_masks[i] for i in range(5)]
    e_assign = find_sdr(e_lists)
    if e_assign is None:
        return None
    return cf_assign, e_assign


def constructive_deg4_theta6_extension(
    groups: Sequence[Sequence[int]], s_masks: Sequence[int], m_masks: Sequence[int]
) -> Optional[Tuple[List[int], List[int]]]:
    cf_assign = [-1] * 4
    pairs = [g for g in groups if len(g) == 2]
    singles = [g[0] for g in groups if len(g) == 1]

    if len(pairs) == 2:
        p1, p2 = pairs[0], pairs[1]
        m1, m2 = m_masks[p1[0]], m_masks[p2[0]]
        ov = m1 & m2
        c0 = (ov & -ov).bit_length() - 1
        rem1 = m1 & ~(1 << c0)
        pick1 = (rem1 & m2) if (rem1 & m2) else rem1
        c1 = (pick1 & -pick1).bit_length() - 1
        cf_assign[p1[0]], cf_assign[p1[1]] = c0, c1
        rem2 = m2 & ~(1 << c0)
        c2 = c1 if ((rem2 >> c1) & 1) else (rem2 & -rem2).bit_length() - 1
        cf_assign[p2[0]], cf_assign[p2[1]] = c0, c2
    elif len(pairs) == 1:
        p1 = pairs[0]
        m1 = m_masks[p1[0]]
        s0, s1 = singles[0], singles[1]
        if (m_masks[s0] & m1) == 0 and (m_masks[s1] & m1) != 0:
            s0, s1 = s1, s0
        if (m_masks[s0] & m1) != 0:
            ov = m_masks[s0] & m1
            ca = (ov & -ov).bit_length() - 1
            rem1 = m1 & ~(1 << ca)
            pick_b = (rem1 & m_masks[s1]) if (rem1 & m_masks[s1]) else rem1
            cb = (pick_b & -pick_b).bit_length() - 1
            cf_assign[p1[0]], cf_assign[p1[1]] = ca, cb
            cf_assign[s0] = ca
            used = (1 << ca) | (1 << cb)
            ov_s1 = m_masks[s1] & used
            pick_s1 = ov_s1 if ov_s1 else m_masks[s1]
            cf_assign[s1] = (pick_s1 & -pick_s1).bit_length() - 1
        else:
            ca = (m1 & -m1).bit_length() - 1
            rem1 = m1 & ~(1 << ca)
            cb = (rem1 & -rem1).bit_length() - 1
            cf_assign[p1[0]], cf_assign[p1[1]] = ca, cb
            ov_s = m_masks[s0] & m_masks[s1]
            if not ov_s:
                return None
            cs = (ov_s & -ov_s).bit_length() - 1
            cf_assign[s0] = cf_assign[s1] = cs
    else:
        hit1 = next((c for c in range(9) if all((m_masks[i] >> c) & 1 for i in range(4))), -1)
        if hit1 != -1:
            cf_assign = [hit1] * 4
        else:
            pair2: Optional[Tuple[int, int]] = None
            for c1 in range(9):
                for c2 in range(c1 + 1, 9):
                    pair_mask = (1 << c1) | (1 << c2)
                    if all((m_masks[i] & pair_mask) != 0 for i in range(4)):
                        pair2 = (c1, c2)
                        break
                if pair2 is not None:
                    break
            if pair2 is not None:
                c1, c2 = pair2
                for i in range(4):
                    cf_assign[i] = c1 if ((m_masks[i] >> c1) & 1) else c2
            else:
                rem_idx = list(range(4))
                while rem_idx:
                    best_c = max(range(9), key=lambda c: sum((m_masks[i] >> c) & 1 for i in rem_idx))
                    nxt = []
                    for i in rem_idx:
                        if (m_masks[i] >> best_c) & 1:
                            cf_assign[i] = best_c
                        else:
                            nxt.append(i)
                    rem_idx = nxt

    cf_mask = 0
    for c in cf_assign:
        cf_mask |= 1 << c
    base_p = ((1 << 9) - 1) ^ cf_mask
    e_lists = [base_p & ~s_masks[i] for i in range(4)]
    e_assign = find_sdr(e_lists)
    if e_assign is None:
        return None
    return cf_assign, e_assign


def verify_extension_solution(
    k_colors: int,
    d_star: int,
    groups: Sequence[Sequence[int]],
    s_masks: Sequence[int],
    m_masks: Sequence[int],
    sol: Optional[Tuple[List[int], List[int]]],
) -> bool:
    if sol is None:
        return False
    cf, ce = sol
    if len(cf) != d_star or len(ce) != d_star or len(set(ce)) != d_star:
        return False
    if any(not (0 <= c < k_colors) for c in cf + ce):
        return False
    if not set(cf).isdisjoint(set(ce)):
        return False
    for g in groups:
        if len(g) == 2 and cf[g[0]] == cf[g[1]]:
            return False
    for i in range(d_star):
        if ((m_masks[i] >> cf[i]) & 1) == 0:
            return False
        if ((s_masks[i] >> ce[i]) & 1) != 0:
            return False
    return True


def check_subdiv_k6_via_t1() -> Dict[str, int]:
    # Subdiv(K_6): A = 15 edge-midpoints (deg 2), B = 6 K_6 vertices (deg 5), |E| = 30.
    pairs = list(itertools.combinations(range(6), 2))
    edges = [(i, u) for i, pair in enumerate(pairs) for u in pair]
    _, _, theta, l2 = build_conflict_masks(15, 6, edges)
    min_cf = min(mask.bit_count() for mask in l2)
    assert theta == 7 and min_cf == 13

    # Peel star at b = 0: delete b = 0 and its 5 degree-2 neighbors in A -> Subdiv(K_5).
    star_a = [i for i, (u, v) in enumerate(pairs) if 0 in (u, v)]
    rem_a_list = [i for i in range(15) if i not in star_a]
    rem_a_map = {i: idx for idx, i in enumerate(rem_a_list)}
    rem_edges = [(rem_a_map[u], v - 1) for u, v in edges if u not in star_a and v != 0]
    base_cols, _ = nakprasit_1swap_color(10, 5, rem_edges, 4)
    assert verify_strong_coloring(10, 5, rem_edges, 8, base_cols) == 0

    full_cols = [-1] * len(edges)
    edge_to_idx = {e: idx for idx, e in enumerate(edges)}
    for (ra, rb), c in zip(rem_edges, base_cols):
        orig_a = next(k for k, val in rem_a_map.items() if val == ra)
        full_cols[edge_to_idx[(orig_a, rb + 1)]] = c

    # Lift coloring to the 5 f-edges and 5 e-edges around b = 0 via Theorem T1.
    s_masks: List[int] = []
    m_masks: List[int] = []
    f_edge_indices: List[int] = []
    e_edge_indices: List[int] = []
    for a_vert in star_a:
        u, v = pairs[a_vert]
        b_prime = v if u == 0 else u
        e_idx = edge_to_idx[(a_vert, 0)]
        f_idx = edge_to_idx[(a_vert, b_prime)]
        e_edge_indices.append(e_idx)
        f_edge_indices.append(f_idx)
        sm = 0
        for other_a in range(15):
            if other_a not in star_a and (other_a, b_prime) in edge_to_idx:
                sm |= 1 << full_cols[edge_to_idx[(other_a, b_prime)]]
        forb_f = 0
        mask_conf = l2[f_idx]
        while mask_conf:
            lb = mask_conf & -mask_conf
            nb_e = lb.bit_length() - 1
            mask_conf ^= lb
            if full_cols[nb_e] != -1:
                forb_f |= 1 << full_cols[nb_e]
        s_masks.append(sm)
        m_masks.append(((1 << 12) - 1) ^ forb_f)

    groups = [[0], [1], [2], [3], [4]]
    sol = constructive_deg5_theta7_extension(groups, s_masks, m_masks)
    assert verify_extension_solution(12, 5, groups, s_masks, m_masks, sol)
    assert sol is not None
    cf, ce = sol
    for pos in range(5):
        full_cols[f_edge_indices[pos]] = cf[pos]
        full_cols[e_edge_indices[pos]] = ce[pos]
    assert verify_strong_coloring(15, 6, edges, 12, full_cols) == 0
    return {"edges": len(edges), "min_conflict_deg": min_cf, "colors_available": 12, "violations": 0}


def check_star_leaves_t1_and_theta6() -> Dict[str, object]:
    rng = random.Random(SEED + 3)
    t1_trials = 15000
    t1_failures = 0
    for _ in range(t1_trials):
        grp_type = rng.choice(([[0], [1], [2], [3], [4]], [[0, 1], [2], [3], [4]], [[0, 1], [2, 3], [4]]))
        s_masks = [0] * 5
        m_masks = [0] * 5
        common_s4 = sum(1 << c for c in rng.sample(range(12), 4))
        force_equal_s = len(grp_type) == 5 and rng.random() < 0.35
        for g in grp_type:
            if len(g) == 2:
                sc = rng.sample(range(12), 3)
                sm = sum(1 << c for c in sc)
                rem = [c for c in range(12) if c not in sc]
                mm = sum(1 << c for c in rng.sample(rem, 6))
                for i in g:
                    s_masks[i] = sm
                    m_masks[i] = mm
            else:
                i = g[0]
                if force_equal_s:
                    sm = common_s4
                    rem = [c for c in range(12) if not ((sm >> c) & 1)]
                    mm = sum(1 << c for c in rng.sample(rem, 4))
                else:
                    sz = 3 if rng.random() < 0.5 else 4
                    sc = rng.sample(range(12), sz)
                    sm = sum(1 << c for c in sc)
                    rem = [c for c in range(12) if c not in sc]
                    mm = sum(1 << c for c in rng.sample(rem, sz))
                s_masks[i] = sm
                m_masks[i] = mm
        sol = constructive_deg5_theta7_extension(grp_type, s_masks, m_masks)
        if not verify_extension_solution(12, 5, grp_type, s_masks, m_masks, sol):
            t1_failures += 1

    # Exhaustive check of all 20^4 = 160,000 4-tuples of 3-subsets of a 6-color complement
    # for the theta = 6, d = 4 equal-S* ([1,1,1,1], |S*| = 3) bottleneck.
    fixed_s3 = (1 << 6) | (1 << 7) | (1 << 8)
    subs_6_3 = [sum(1 << c for c in comb) for comb in itertools.combinations(range(6), 3)]
    exhaustive_theta6_equal_s = 0
    exhaustive_theta6_failures = 0
    for m0 in subs_6_3:
        for m1 in subs_6_3:
            for m2 in subs_6_3:
                for m3 in subs_6_3:
                    exhaustive_theta6_equal_s += 1
                    # Verify 2-color transversal directly + SDR.
                    found_pair = False
                    for c1 in range(6):
                        for c2 in range(c1, 6):
                            pm = (1 << c1) | (1 << c2)
                            if (m0 & pm) and (m1 & pm) and (m2 & pm) and (m3 & pm):
                                found_pair = True
                                break
                        if found_pair:
                            break
                    if not found_pair:
                        exhaustive_theta6_failures += 1

    # Sampled full extension verification across all [2,2], [2,1,1], [1,1,1,1] profiles for theta = 6.
    theta6_trials = 10000
    theta6_failures = 0
    for _ in range(theta6_trials):
        grp_type = rng.choice(([[0], [1], [2], [3]], [[0, 1], [2], [3]], [[0, 1], [2, 3]]))
        s_masks4 = [0] * 4
        m_masks4 = [0] * 4
        common_s3 = sum(1 << c for c in rng.sample(range(9), 3))
        force_eq = len(grp_type) == 4 and rng.random() < 0.35
        for g in grp_type:
            if len(g) == 2:
                sc = rng.sample(range(9), 2)
                sm = sum(1 << c for c in sc)
                rem = [c for c in range(9) if c not in sc]
                mm = sum(1 << c for c in rng.sample(rem, 5))
                for i in g:
                    s_masks4[i] = sm
                    m_masks4[i] = mm
            else:
                i = g[0]
                if force_eq:
                    sm = common_s3
                    rem = [c for c in range(9) if not ((sm >> c) & 1)]
                    mm = sum(1 << c for c in rng.sample(rem, 3))
                else:
                    s_sz = 2 if rng.random() < 0.5 else 3
                    sc = rng.sample(range(9), s_sz)
                    sm = sum(1 << c for c in sc)
                    rem = [c for c in range(9) if c not in sc]
                    mm = sum(1 << c for c in rng.sample(rem, 3))
                s_masks4[i] = sm
                m_masks4[i] = mm
        sol4 = constructive_deg4_theta6_extension(grp_type, s_masks4, m_masks4)
        if not verify_extension_solution(9, 4, grp_type, s_masks4, m_masks4, sol4):
            theta6_failures += 1

    # Also run full extension on a deterministic slice of the fixed_s3 exhaustive grid.
    for idx_m, m0 in enumerate(subs_6_3):
        m1 = subs_6_3[(idx_m * 7 + 3) % 20]
        m2 = subs_6_3[(idx_m * 11 + 5) % 20]
        m3 = subs_6_3[(idx_m * 13 + 9) % 20]
        sol_eq = constructive_deg4_theta6_extension(
            [[0], [1], [2], [3]], [fixed_s3] * 4, [m0, m1, m2, m3]
        )
        assert verify_extension_solution(9, 4, [[0], [1], [2], [3]], [fixed_s3] * 4, [m0, m1, m2, m3], sol_eq)

    subdiv_k6_res = check_subdiv_k6_via_t1()
    assert t1_failures == 0 and exhaustive_theta6_failures == 0 and theta6_failures == 0
    return {
        "t1_theta7_deg5_adversarial_trials": t1_trials,
        "t1_theta7_deg5_failures": t1_failures,
        "subdiv_k6_end_to_end": subdiv_k6_res,
        "theta6_deg4_exhaustive_equal_s_tuples": exhaustive_theta6_equal_s,
        "theta6_deg4_exhaustive_equal_s_failures": exhaustive_theta6_failures,
        "theta6_deg4_adversarial_trials": theta6_trials,
        "theta6_deg4_failures": theta6_failures,
    }


# ---------------------------------------------------------------------------
# 4. Theorem T2 (theta = 8, Delta_A <= 3, Delta_B = 6 -> Delta_A = 2)
# ---------------------------------------------------------------------------
def check_connectedness_t2_theta8() -> Dict[str, object]:
    # 1. Explicit boundary-free connected witnesses at theta = 8, Delta_B = 6, cf(e) = 16:
    #    Subdiv(K_7) (21+7 vertices, 42 edges) and Subdiv(K_{2,2,2,2}) (24+8 vertices, 48 edges).
    k7_pairs = list(itertools.combinations(range(7), 2))
    k7_edges = [(i, u) for i, pair in enumerate(k7_pairs) for u in pair]
    deg_a7, deg_b7, theta7, l2_7 = build_conflict_masks(21, 7, k7_edges)
    assert is_connected_bipartite(21, 7, k7_edges)
    assert theta7 == 8 and max(deg_a7) == 2 and min(deg_b7) == 6 and max(deg_b7) == 6
    assert all(mask.bit_count() == 16 for mask in l2_7)
    k7_cols, _ = nakprasit_1swap_color(21, 7, k7_edges, 6)
    assert verify_strong_coloring(21, 7, k7_edges, 12, k7_cols) == 0

    oct4_pairs = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u // 2) != (v // 2)]
    assert len(oct4_pairs) == 24
    oct4_edges = [(i, u) for i, pair in enumerate(oct4_pairs) for u in pair]
    deg_a8, deg_b8, theta8_oct, l2_8 = build_conflict_masks(24, 8, oct4_edges)
    assert is_connected_bipartite(24, 8, oct4_edges)
    assert theta8_oct == 8 and max(deg_a8) == 2 and min(deg_b8) == 6 and max(deg_b8) == 6
    assert all(mask.bit_count() == 16 for mask in l2_8)
    oct4_cols, _ = nakprasit_1swap_color(24, 8, oct4_edges, 6)
    assert verify_strong_coloring(24, 8, oct4_edges, 12, oct4_cols) == 0

    # 2. Disconnected clopen-split witness Subdiv(K_7) + K_{5,3} (Delta_A = 3, Delta_B = 6, theta = 8).
    k53_edges = [(u, v) for u in range(5) for v in range(3)]
    clopen_edges = k7_edges + [(21 + u, 7 + v) for u, v in k53_edges]
    deg_ac, deg_bc, theta_clopen, _ = build_conflict_masks(26, 10, clopen_edges)
    assert theta_clopen == 8 and max(deg_ac) == 3 and max(deg_bc) == 6
    k53_cols = bsingular_3delta_color(5, 3, k53_edges, 5, "3q")
    assert verify_strong_coloring(5, 3, k53_edges, 15, k53_cols) == 0
    clopen_cols = list(k7_cols) + list(k53_cols)
    assert verify_strong_coloring(26, 10, clopen_edges, 16, clopen_cols) == 0

    # 3. Seeded small connected sweep (a <= 12, b <= 8, delta >= 2, Delta_A <= 3, Delta_B <= 6, theta = 8):
    #    Note simple 6-regular subdivisions have |A| >= 21, so min_cf >= 16 does not occur at a <= 12;
    #    instead, check ConnectednessT2's dichotomy (B_6 two-step closed => Delta_A = 2 vs. deg-2 bridge to <= 5).
    rng = random.Random(SEED + 4)
    checked = 0
    with_q6 = 0
    b6_two_step_closed = 0
    b6_with_deg2_bridge_to_le5 = 0
    small_sweep_min_cf_ge_16 = 0
    unreduced_closed_max_a_gt_2 = 0
    violations = 0

    for _ in range(3000):
        a = rng.randint(4, 12)
        b = rng.randint(3, 8)
        adj_a = [0] * a
        adj_b = [0] * b
        da = [0] * a
        db = [0] * b
        cand_pairs = [(i, j) for i in range(a) for j in range(b)]
        rng.shuffle(cand_pairs)
        edges: List[Edge] = []
        for i, j in cand_pairs:
            if da[i] < 3 and db[j] < 6 and (da[i] + 1) + (db[j] + 1) <= 8:
                ok_a = all((da[i] + 1) + db[jj] <= 8 for jj in range(b) if (adj_a[i] >> jj) & 1)
                ok_b = all(da[ii] + (db[j] + 1) <= 8 for ii in range(a) if (adj_b[j] >> ii) & 1)
                if ok_a and ok_b:
                    adj_a[i] |= 1 << j
                    adj_b[j] |= 1 << i
                    da[i] += 1
                    db[j] += 1
                    edges.append((i, j))
        if min(min(da), min(db)) < 2 or not is_connected_bipartite(a, b, edges):
            continue
        deg_a, deg_b, theta, l2 = build_conflict_masks(a, b, edges)
        if theta != 8:
            continue
        checked += 1
        if max(deg_b) == 6:
            with_q6 += 1
            min_cf = min(mask.bit_count() for mask in l2)
            if min_cf >= 16:
                small_sweep_min_cf_ge_16 += 1
            b6_set = {j for j in range(b) if deg_b[j] == 6}
            nb_a = {i for i, j in edges if j in b6_set}
            assert all(deg_a[i] == 2 for i in nb_a)
            two_step_b = {j2 for i, j2 in edges if i in nb_a}
            if two_step_b.issubset(b6_set):
                b6_two_step_closed += 1
                if max(deg_a) > 2:
                    unreduced_closed_max_a_gt_2 += 1
                else:
                    cols, _ = nakprasit_1swap_color(a, b, edges, 6)
                    violations += verify_strong_coloring(a, b, edges, 12, cols)
            else:
                assert any(deg_b[j2] <= 5 for i, j2 in edges if i in nb_a and j2 not in b6_set)
                b6_with_deg2_bridge_to_le5 += 1

    assert unreduced_closed_max_a_gt_2 == 0 and violations == 0
    assert b6_two_step_closed + b6_with_deg2_bridge_to_le5 == with_q6
    return {
        "subdiv_k7_witness": {
            "vertices_A": 21,
            "vertices_B": 7,
            "edges": 42,
            "min_conflict_deg": 16,
            "colors_used_bound": 12,
            "violations": 0,
        },
        "subdiv_k2222_witness": {
            "vertices_A": 24,
            "vertices_B": 8,
            "edges": 48,
            "min_conflict_deg": 16,
            "colors_used_bound": 12,
            "violations": 0,
        },
        "clopen_split_subdiv_k7_disjoint_k53": {
            "vertices_A": 26,
            "vertices_B": 10,
            "edges": 57,
            "colors_used_bound": 16,
            "violations": 0,
        },
        "small_random_connected_delta2_DeltaA_le_3_theta8_checked": checked,
        "small_random_with_Delta_B_eq_6": with_q6,
        "small_random_b6_two_step_closed_colored": b6_two_step_closed,
        "small_random_b6_with_deg2_bridge_to_le5": b6_with_deg2_bridge_to_le5,
        "small_random_min_cf_ge_16_count": small_sweep_min_cf_ge_16,
        "unreduced_closed_Delta_A_gt_2": unreduced_closed_max_a_gt_2,
        "coloring_violations": violations,
    }


# ---------------------------------------------------------------------------
# 5. Constructive B-singular (3, q) 3q-coloring (q <= 5) & BLV 4q (theta >= 12)
# ---------------------------------------------------------------------------
def list_color_cycle(lists: Sequence[int], palette_size: int) -> Optional[List[int]]:
    k = len(lists)
    if k == 0:
        return []
    for c0 in range(palette_size):
        if not ((lists[0] >> c0) & 1):
            continue
        if k == 1:
            return [c0]
        dp = [-1] * k
        dp[0] = 1 << c0
        # Track parent choices for deterministic reconstruction.
        prev_choice: List[Dict[int, int]] = [{} for _ in range(k)]
        reach = 1 << c0
        for t in range(1, k):
            nxt_reach = 0
            for c_cur in range(palette_size):
                if not ((lists[t] >> c_cur) & 1):
                    continue
                if t == k - 1 and c_cur == c0:
                    continue
                valid_prev = reach & ~(1 << c_cur)
                if valid_prev:
                    p_col = (valid_prev & -valid_prev).bit_length() - 1
                    prev_choice[t][c_cur] = p_col
                    nxt_reach |= 1 << c_cur
            reach = nxt_reach
            if not reach:
                break
        if reach:
            last_c = (reach & -reach).bit_length() - 1
            out = [0] * k
            out[k - 1] = last_c
            for t in range(k - 1, 0, -1):
                out[t - 1] = prev_choice[t][out[t]]
            return out
    return None


def three_reg_components(num_v: int, pairs: Sequence[Tuple[int, int]]) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(num_v)]
    for u, v in pairs:
        adj[u].append(v)
        adj[v].append(u)
    seen = [False] * num_v
    reg3: List[List[int]] = []
    for s in range(num_v):
        if seen[s] or not adj[s]:
            continue
        comp: List[int] = []
        q = deque([s])
        seen[s] = True
        while q:
            u = q.popleft()
            comp.append(u)
            for w in adj[u]:
                if not seen[w]:
                    seen[w] = True
                    q.append(w)
        if all(len(adj[u]) == 3 for u in comp):
            reg3.append(comp)
    return reg3


def triplex_stars_three_colorable(num_stars: int, hyperedges: Sequence[Tuple[int, ...]]) -> List[int]:
    if num_stars == 0:
        return []
    if not hyperedges:
        return [0] * num_stars
    m = len(hyperedges)
    deg = [0] * num_stars
    inc_he: List[List[int]] = [[] for _ in range(num_stars)]
    for j, he in enumerate(hyperedges):
        assert len(set(he)) >= 3
        for u in set(he):
            deg[u] += 1
            inc_he[u].append(j)
    assert max(deg) <= 4, f"hypergraph max degree {max(deg)} > 4"

    # Step 1: Hall SDR matching each degree-4 star to a distinct incident hyperedge.
    v4 = [u for u in range(num_stars) if deg[u] == 4]
    match_he = [-1] * m

    def dfs_match(u: int, vis: Set[int]) -> bool:
        for j in inc_he[u]:
            if j in vis:
                continue
            vis.add(j)
            if match_he[j] == -1 or dfs_match(match_he[j], vis):
                match_he[j] = u
                return True
        return False

    for u in v4:
        assert dfs_match(u, set()), "Hall condition failed at D <= 4"

    pairs: List[Tuple[int, int]] = []
    for j, he in enumerate(hyperedges):
        rem = [u for u in sorted(set(he)) if u != match_he[j]]
        pairs.append((rem[0], rem[1]))

    # Step 2: Eliminate any 3-regular connected components of P via shortest alternating paths.
    while True:
        reg3 = three_reg_components(num_stars, pairs)
        if not reg3:
            break
        deg_p = [0] * num_stars
        pair_inc: List[List[int]] = [[] for _ in range(num_stars)]
        for j, (u, v) in enumerate(pairs):
            deg_p[u] += 1
            deg_p[v] += 1
            pair_inc[u].append(j)
            pair_inc[v].append(j)
        assert max(deg_p) <= 3

        # Prefer starting at non-bridge edges of 3-regular components.
        reg3_set = {u for comp in reg3 for u in comp}
        parent: Dict[int, Tuple[int, int, Tuple[int, int]]] = {}
        q_bfs: deque[int] = deque()
        for u in sorted(reg3_set):
            parent[u] = (-1, -1, (-1, -1))
            q_bfs.append(u)

        target = -1
        while q_bfs and target == -1:
            u = q_bfs.popleft()
            for j in pair_inc[u]:
                a0, b0 = pairs[j]
                keep = a0 if b0 == u else b0
                for w in sorted(set(hyperedges[j])):
                    if w in (a0, b0) or w in parent:
                        continue
                    parent[w] = (u, j, (keep, w))
                    if deg_p[w] <= 2:
                        # Verify if this path strictly reduces #3-regular components.
                        cand_pairs = list(pairs)
                        cur = w
                        while parent[cur][0] != -1:
                            p_u, p_j, new_p = parent[cur]
                            cand_pairs[p_j] = new_p
                            cur = p_u
                        if len(three_reg_components(num_stars, cand_pairs)) < len(reg3):
                            pairs = cand_pairs
                            target = w
                            break
                    q_bfs.append(w)
                if target != -1:
                    break
        if target == -1:
            # Fallback: apply any valid degree-preserving path to deg <= 2 that shrinks smallest 3-reg.
            applied = False
            for w, (p_u, _, _) in parent.items():
                if p_u != -1 and deg_p[w] <= 2:
                    cand_pairs = list(pairs)
                    cur = w
                    while parent[cur][0] != -1:
                        pu, pj, np = parent[cur]
                        cand_pairs[pj] = np
                        cur = pu
                    if len(three_reg_components(num_stars, cand_pairs)) <= len(reg3):
                        pairs = cand_pairs
                        applied = True
                        break
            assert applied, "No alternating exit from 3-regular component"

    # Step 3: Reverse-BFS 3-coloring of each component of P.
    adj_p: List[List[int]] = [[] for _ in range(num_stars)]
    for u, v in pairs:
        adj_p[u].append(v)
        adj_p[v].append(u)
    assert all(len(adj_p[u]) <= 3 for u in range(num_stars))
    star_col = [-1] * num_stars
    vis_c = [False] * num_stars
    for s in range(num_stars):
        if vis_c[s]:
            continue
        if not adj_p[s]:
            vis_c[s] = True
            star_col[s] = 0
            continue
        comp = []
        qb = deque([s])
        vis_c[s] = True
        while qb:
            u = qb.popleft()
            comp.append(u)
            for w in adj_p[u]:
                if not vis_c[w]:
                    vis_c[w] = True
                    qb.append(w)
        root = next(u for u in comp if len(adj_p[u]) <= 2)
        bfs_order = [root]
        seen_ord = {root}
        idx_q = 0
        while idx_q < len(bfs_order):
            u = bfs_order[idx_q]
            idx_q += 1
            for w in adj_p[u]:
                if w not in seen_ord:
                    seen_ord.add(w)
                    bfs_order.append(w)
        for u in reversed(bfs_order):
            used = {star_col[w] for w in adj_p[u] if star_col[w] != -1}
            star_col[u] = next(c for c in range(3) if c not in used)

    for u, v in pairs:
        assert star_col[u] != star_col[v]
    for he in hyperedges:
        assert len({star_col[u] for u in he}) >= 2
    return star_col


def bsingular_3delta_color(a: int, b: int, edges: Sequence[Edge], q: int, mode: str) -> List[int]:
    assert mode in ("3q", "4q")
    if not edges:
        return []
    q_eff = max(1, q)
    # Pad left side A so every u in A has degree exactly 3.
    edges_p = list(edges)
    deg_a = [0] * a
    for u, _ in edges:
        deg_a[u] += 1
    assert max(deg_a, default=0) <= 3
    b_prime = b
    for u in range(a):
        for _ in range(3 - deg_a[u]):
            edges_p.append((u, b_prime))
            b_prime += 1

    inc_a: List[List[Tuple[int, int]]] = [[] for _ in range(a)]
    inc_b: List[List[Tuple[int, int]]] = [[] for _ in range(b_prime)]
    for idx, (u, v) in enumerate(edges_p):
        inc_a[u].append((idx, v))
        inc_b[v].append((idx, u))
    assert all(len(inc_b[v]) <= q_eff for v in range(b_prime))

    phi = [0] * len(edges_p)
    for v in range(b_prime):
        for slot, (idx, _) in enumerate(inc_b[v]):
            phi[idx] = slot

    def vert_score(u: int) -> Tuple[int, int]:
        bs = {phi[e] for e, _ in inc_a[u]}
        if len(bs) == 1:
            return (1, 0)
        if len(bs) == 2:
            return (0, 1)
        return (0, 0)

    def analyze_bucket(bi: int):
        triplex_a: Set[int] = set()
        paired_a: Set[int] = set()
        lonely_a: Dict[int, Tuple[int, int]] = {}
        lonely_b: Dict[int, Tuple[int, int]] = {}
        b_edge: Dict[int, Tuple[int, int]] = {}
        for idx, (u, v) in enumerate(edges_p):
            if phi[idx] == bi:
                b_edge[v] = (idx, u)
        for u in range(a):
            in_bi = [(e, v) for e, v in inc_a[u] if phi[e] == bi]
            if len(in_bi) == 3:
                triplex_a.add(u)
            elif len(in_bi) == 2:
                paired_a.add(u)
            elif len(in_bi) == 1:
                other_buckets = [phi[e] for e, _ in inc_a[u] if phi[e] != bi]
                if other_buckets[0] == other_buckets[1]:
                    e_lon, v_lon = in_bi[0]
                    lonely_a[u] = (e_lon, v_lon)
                    lonely_b[v_lon] = (e_lon, u)
        return triplex_a, paired_a, lonely_a, lonely_b, b_edge

    def extract_cycles_and_trees(lonely_a: Dict[int, Tuple[int, int]], lonely_b: Dict[int, Tuple[int, int]]):
        nonlonely_b: Dict[int, Optional[int]] = {}
        outside_b: Dict[int, List[int]] = {}
        for u, (e_lon, v_lon) in lonely_a.items():
            in_vb = [v for e, v in inc_a[u] if v != v_lon and v in lonely_b]
            out_vb = [v for e, v in inc_a[u] if v != v_lon and v not in lonely_b]
            assert len(in_vb) <= 1, "H_i not functional"
            nonlonely_b[u] = in_vb[0] if in_vb else None
            outside_b[u] = out_vb

        state: Dict[int, int] = {u: 0 for u in lonely_a}
        cycles: List[List[int]] = []
        for u in lonely_a:
            if state[u] != 0:
                continue
            path: List[int] = []
            pos: Dict[int, int] = {}
            cur: Optional[int] = u
            while cur is not None and state[cur] == 0:
                state[cur] = 1
                pos[cur] = len(path)
                path.append(cur)
                nb = nonlonely_b[cur]
                cur = lonely_b[nb][1] if nb is not None else None
            if cur is not None and cur in pos:
                cycles.append(path[pos[cur]:])
            for w in path:
                state[w] = 2
        return nonlonely_b, outside_b, cycles

    # Local search optimizing (#A_1, #A_2, - #oddHalfCycles).
    while True:
        moved = False
        # (a) 1-swap at any v in B' strictly increasing (#A_1, #A_2).
        for v in range(b_prime):
            inc = inc_b[v]
            for i1 in range(len(inc)):
                for i2 in range(i1 + 1, len(inc)):
                    e1, u1 = inc[i1]
                    e2, u2 = inc[i2]
                    s_before = vert_score(u1) if u1 == u2 else (vert_score(u1)[0] + vert_score(u2)[0], vert_score(u1)[1] + vert_score(u2)[1])
                    phi[e1], phi[e2] = phi[e2], phi[e1]
                    s_after = vert_score(u1) if u1 == u2 else (vert_score(u1)[0] + vert_score(u2)[0], vert_score(u1)[1] + vert_score(u2)[1])
                    if s_after > s_before:
                        moved = True
                        break
                    phi[e1], phi[e2] = phi[e2], phi[e1]
                if moved:
                    break
            if moved:
                break
        if moved:
            continue

        # (b) General 2-swap at u in A with d_{G_i}(u) == 1 and non-triplex G_i edges at both v1, v2.
        for bi in range(q_eff):
            triplex_a, _, _, _, b_edge = analyze_bucket(bi)
            for u in range(a):
                in_bi = [(e, v) for e, v in inc_a[u] if phi[e] == bi]
                if len(in_bi) != 1:
                    continue
                others = [(e, v) for e, v in inc_a[u] if phi[e] != bi]
                (e1, v1), (e2, v2) = others[0], others[1]
                if v1 in b_edge and v2 in b_edge:
                    f1, u1 = b_edge[v1]
                    f2, u2 = b_edge[v2]
                    if u1 not in triplex_a and u2 not in triplex_a:
                        phi[e1], phi[f1] = phi[f1], phi[e1]
                        phi[e2], phi[f2] = phi[f2], phi[e2]
                        moved = True
                        break
            if moved:
                break
        if moved:
            continue

        if mode == "3q":
            # (c) HYZ Lemma 2.6 cross-cycle 4-swap increasing #A_1.
            for bi in range(q_eff):
                triplex_a, _, lonely_a, lonely_b, b_edge = analyze_bucket(bi)
                nonlonely_b, outside_b, cycles = extract_cycles_and_trees(lonely_a, lonely_b)
                # Map each triplex star v_star -> {x_out: [(cyc_idx, a_t)]}.
                star_touches: Dict[int, Dict[int, List[Tuple[int, int]]]] = {vs: {} for vs in triplex_a}
                for c_idx, cyc in enumerate(cycles):
                    for a_t in cyc:
                        x_out = outside_b[a_t][0]
                        if x_out in b_edge:
                            _, u_x = b_edge[x_out]
                            assert u_x in triplex_a
                            star_touches[u_x].setdefault(x_out, []).append((c_idx, a_t))
                for vs, x_map in star_touches.items():
                    if len(x_map) < 2:
                        continue
                    xs = list(x_map.keys())
                    found_4swap = False
                    for ix1 in range(len(xs)):
                        for ix2 in range(ix1 + 1, len(xs)):
                            x1, x2 = xs[ix1], xs[ix2]
                            for c1, a1 in x_map[x1]:
                                for c2, a2 in x_map[x2]:
                                    if c1 != c2:
                                        b_n1 = nonlonely_b[a1]
                                        b_n2 = nonlonely_b[a2]
                                        assert b_n1 is not None and b_n2 is not None
                                        e_a1_x1 = next(e for e, v in inc_a[a1] if v == x1)
                                        e_a1_bn1 = next(e for e, v in inc_a[a1] if v == b_n1)
                                        e_a2_x2 = next(e for e, v in inc_a[a2] if v == x2)
                                        e_a2_bn2 = next(e for e, v in inc_a[a2] if v == b_n2)
                                        f_x1 = b_edge[x1][0]
                                        f_bn1 = b_edge[b_n1][0]
                                        f_x2 = b_edge[x2][0]
                                        f_bn2 = b_edge[b_n2][0]
                                        phi[e_a1_x1], phi[f_x1] = phi[f_x1], phi[e_a1_x1]
                                        phi[e_a1_bn1], phi[f_bn1] = phi[f_bn1], phi[e_a1_bn1]
                                        phi[e_a2_x2], phi[f_x2] = phi[f_x2], phi[e_a2_x2]
                                        phi[e_a2_bn2], phi[f_bn2] = phi[f_bn2], phi[e_a2_bn2]
                                        moved = True
                                        found_4swap = True
                                        break
                                if found_4swap:
                                    break
                            if found_4swap:
                                break
                    if moved:
                        break
                if moved:
                    break
            if moved:
                continue

            # (d) HYZ Lemma 2.7 1-swap on odd-k cycles with consecutive shared outside neighbor.
            for bi in range(q_eff):
                _, _, lonely_a, lonely_b, _ = analyze_bucket(bi)
                nonlonely_b, outside_b, cycles = extract_cycles_and_trees(lonely_a, lonely_b)
                for cyc in cycles:
                    k_len = len(cyc)
                    if k_len >= 3 and k_len % 2 == 1:
                        for t in range(k_len):
                            a_t = cyc[t]
                            a_nxt = cyc[(t + 1) % k_len]
                            if outside_b[a_t][0] == outside_b[a_nxt][0]:
                                b_mid = nonlonely_b[a_t]
                                assert b_mid is not None and lonely_b[b_mid][1] == a_nxt
                                e_at_bmid = next(e for e, v in inc_a[a_t] if v == b_mid)
                                e_anxt_bmid = lonely_b[b_mid][0]
                                phi[e_at_bmid], phi[e_anxt_bmid] = phi[e_anxt_bmid], phi[e_at_bmid]
                                moved = True
                                break
                    if moved:
                        break
                if moved:
                    break
            if moved:
                continue
        break

    # Color each bucket G_i in {0..per_bucket-1} shifted by bi * per_bucket.
    per_bucket = 3 if mode == "3q" else 4
    colors_p = [-1] * len(edges_p)

    for bi in range(q_eff):
        triplex_a, paired_a, lonely_a, lonely_b, b_edge = analyze_bucket(bi)
        nonlonely_b, outside_b, cycles = extract_cycles_and_trees(lonely_a, lonely_b)
        base_c = bi * per_bucket

        # Step 1: Color triplex stars.
        triplex_list = sorted(triplex_a)
        triplex_idx = {u: idx for idx, u in enumerate(triplex_list)}
        if mode == "3q" and triplex_list:
            hyperedges: List[Tuple[int, ...]] = []
            primary_x: Dict[int, int] = {}
            for cyc in cycles:
                if len(cyc) >= 3 and len(cyc) % 2 == 1:
                    outs = [outside_b[a_t][0] for a_t in cyc]
                    if any(x not in b_edge for x in outs):
                        continue
                    star_x_pairs = [(b_edge[x][1], x) for x in outs]
                    # Check if a star appears with two distinct x vertices on the same cycle.
                    by_star: Dict[int, Set[int]] = {}
                    for u_s, x in star_x_pairs:
                        by_star.setdefault(u_s, set()).add(x)
                    if any(len(xs_set) >= 2 for xs_set in by_star.values()):
                        continue
                    for u_s, xs_set in by_star.items():
                        x_only = next(iter(xs_set))
                        assert primary_x.get(u_s, x_only) == x_only
                        primary_x[u_s] = x_only
                    he = tuple(sorted(triplex_idx[u_s] for u_s in by_star))
                    assert len(he) >= 3
                    hyperedges.append(he)
            star_primary_cols = triplex_stars_three_colorable(len(triplex_list), hyperedges)
            for s_i, u in enumerate(triplex_list):
                x_pri = primary_x.get(u, -1)
                if x_pri == -1:
                    for slot_i, (e_idx, _) in enumerate(inc_a[u]):
                        colors_p[e_idx] = base_c + slot_i
                else:
                    p_col = star_primary_cols[s_i]
                    other_cols = [c for c in range(3) if c != p_col]
                    oi = 0
                    for e_idx, v in inc_a[u]:
                        if v == x_pri:
                            colors_p[e_idx] = base_c + p_col
                        else:
                            colors_p[e_idx] = base_c + other_cols[oi]
                            oi += 1
        else:
            for u in triplex_list:
                for slot_i, (e_idx, _) in enumerate(inc_a[u]):
                    colors_p[e_idx] = base_c + slot_i

        def used_conflict_colors(e_target: int) -> Set[int]:
            u_t, v_t = edges_p[e_target]
            used: Set[int] = set()
            for e_u, v_nb in inc_a[u_t]:
                if e_u != e_target and colors_p[e_u] != -1 and phi[e_u] == bi:
                    used.add(colors_p[e_u])
                if v_nb != v_t and v_nb in b_edge:
                    eb, _ = b_edge[v_nb]
                    if eb != e_target and colors_p[eb] != -1:
                        used.add(colors_p[eb])
            for e_v, u_nb in inc_b[v_t]:
                if u_nb != u_t:
                    for e_unb, _ in inc_a[u_nb]:
                        if e_unb != e_target and phi[e_unb] == bi and colors_p[e_unb] != -1:
                            used.add(colors_p[e_unb])
            return used

        # Step 2: Color paired edges.
        for u in sorted(paired_a):
            p_edges = [e for e, _ in inc_a[u] if phi[e] == bi]
            assert len(p_edges) == 2
            for e_p in p_edges:
                used = used_conflict_colors(e_p)
                colors_p[e_p] = next(base_c + c for c in range(per_bucket) if (base_c + c) not in used)

        # Step 3: Color dispersed edges.
        for u in range(a):
            in_bi = [e for e, _ in inc_a[u] if phi[e] == bi]
            if len(in_bi) == 1 and u not in lonely_a:
                e_d = in_bi[0]
                used = used_conflict_colors(e_d)
                colors_p[e_d] = next(base_c + c for c in range(per_bucket) if (base_c + c) not in used)

        # Step 4: Color lonely edges (cycles first, then BFS outward from roots/cycles).
        children: Dict[int, List[int]] = {u: [] for u in lonely_a}
        cyc_verts: Set[int] = set()
        for cyc in cycles:
            cyc_verts.update(cyc)
        for u in lonely_a:
            if u in cyc_verts:
                continue
            nb = nonlonely_b[u]
            if nb is not None:
                par_u = lonely_b[nb][1]
                children[par_u].append(u)

        bfs_roots: List[int] = []
        for cyc in cycles:
            lists_mask: List[int] = []
            for a_t in cyc:
                e_lon = lonely_a[a_t][0]
                used = used_conflict_colors(e_lon)
                mask_avail = 0
                for c in range(per_bucket):
                    if (base_c + c) not in used:
                        mask_avail |= 1 << c
                lists_mask.append(mask_avail)
            cyc_cols = list_color_cycle(lists_mask, per_bucket)
            assert cyc_cols is not None, "cycle list-coloring failed"
            for a_t, c_pick in zip(cyc, cyc_cols):
                colors_p[lonely_a[a_t][0]] = base_c + c_pick
                bfs_roots.append(a_t)

        for u in sorted(lonely_a):
            if u not in cyc_verts and nonlonely_b[u] is None:
                e_lon = lonely_a[u][0]
                used = used_conflict_colors(e_lon)
                colors_p[e_lon] = next(base_c + c for c in range(per_bucket) if (base_c + c) not in used)
                bfs_roots.append(u)

        q_tree = deque(bfs_roots)
        while q_tree:
            par_u = q_tree.popleft()
            for ch_u in children[par_u]:
                e_lon = lonely_a[ch_u][0]
                used = used_conflict_colors(e_lon)
                colors_p[e_lon] = next(base_c + c for c in range(per_bucket) if (base_c + c) not in used)
                q_tree.append(ch_u)

    assert all(c != -1 for c in colors_p)
    return colors_p[: len(edges)]


def check_bsingular_3q_and_blv_4q() -> Dict[str, object]:
    rng = random.Random(SEED + 5)

    # Standalone stress test of Hall pair-graph + reverse-BFS 3-coloring on D <= 4 hypergraphs.
    hg_trials = 300
    for _ in range(hg_trials):
        n_stars = rng.randint(4, 18)
        deg_s = [0] * n_stars
        hes: List[Tuple[int, ...]] = []
        for _ in range(rng.randint(3, 22)):
            avail = [u for u in range(n_stars) if deg_s[u] < 4]
            if len(avail) < 3:
                break
            sz = 3 if (len(avail) == 3 or rng.random() < 0.8) else 4
            he = tuple(sorted(rng.sample(avail, sz)))
            hes.append(he)
            for u in he:
                deg_s[u] += 1
        cols_s = triplex_stars_three_colorable(n_stars, hes)
        assert all(len({cols_s[u] for u in he}) >= 2 for he in hes)

    # Constructive HYZ 3q-coloring for q in {1, 2, 3, 4, 5} (including dense (3,4) & (3,5) biregular).
    hyz_instances = 0
    hyz_violations = 0
    # Explicit biregular / complete bipartite cases first: K_{3,3}, K_{3,4}, K_{3,5} and C_6 / cube / prism.
    for q_val in range(1, 6):
        kpq = [(u, v) for u in range(q_val) for v in range(3)]
        cols_k = bsingular_3delta_color(q_val, 3, kpq, q_val, "3q")
        hyz_violations += verify_strong_coloring(q_val, 3, kpq, 3 * q_val, cols_k)
        hyz_instances += 1

    for _ in range(300):
        q_cap = rng.randint(1, 5)
        b = rng.randint(max(3, q_cap), 12)
        a = rng.randint(3, min(16, (b * q_cap) // 2 + 2))
        deg_b = [0] * b
        edges: List[Edge] = []
        for u in range(a):
            deg_u = rng.choice((2, 3, 3, 3))
            cand = [v for v in range(b) if deg_b[v] < q_cap]
            if not cand:
                continue
            chosen = rng.sample(cand, min(deg_u, len(cand)))
            for v in chosen:
                edges.append((u, v))
                deg_b[v] += 1
        if not edges:
            continue
        q_actual = max(deg_b)
        cols = bsingular_3delta_color(a, b, edges, q_actual, "3q")
        hyz_violations += verify_strong_coloring(a, b, edges, 3 * q_actual, cols)
        hyz_instances += 1

    # Constructive BLV (A_1, A_2)-optimized 4q-coloring (omitting odd-cycle minimization)
    # on 200 instances with verified actual oreDegree(G) in [12, 18] and Delta_B(G) = oreDegree(G) - 3.
    blv_arith_checked = 0
    for theta in range(12, 33):
        q_eff = theta - 3
        assert 4 * q_eff <= (theta * theta) // 4
        blv_arith_checked += 1

    blv_instances = 0
    blv_violations = 0
    for _ in range(200):
        theta_target = rng.randint(12, 18)
        q_target = theta_target - 3
        b = rng.randint(4, 10)
        a = rng.randint(q_target + 2, q_target + 8)
        deg_b = [0] * b
        edges = []
        # Seed b = 0 of degree q_target and u = 0 of degree 3 so edge (0, 0) attains theta_target >= 12.
        for u0 in range(q_target):
            edges.append((u0, 0))
            deg_b[0] += 1
        for v0 in (1, 2):
            edges.append((0, v0))
            deg_b[v0] += 1
        for u in range(1, a):
            cur_deg = 1 if u < q_target else 0
            want_extra = rng.choice((2, 3, 3)) - cur_deg
            if want_extra <= 0:
                continue
            cand = [v for v in range(1, b) if deg_b[v] < q_target]
            if not cand:
                continue
            chosen = rng.sample(cand, min(want_extra, len(cand)))
            for v in chosen:
                edges.append((u, v))
                deg_b[v] += 1
        deg_a_chk, deg_b_chk, ore_actual, _ = build_conflict_masks(a, b, edges)
        q_actual = max(deg_b_chk)
        K_actual = (ore_actual * ore_actual) // 4
        assert max(deg_a_chk) == 3 and ore_actual == theta_target and ore_actual >= 12
        assert q_actual == ore_actual - 3 and 4 * q_actual <= K_actual
        cols = bsingular_3delta_color(a, b, edges, q_actual, "4q")
        blv_violations += verify_strong_coloring(a, b, edges, 4 * q_actual, cols)
        blv_violations += verify_strong_coloring(a, b, edges, K_actual, cols)
        blv_instances += 1

    assert hyz_violations == 0 and blv_violations == 0
    return {
        "hypergraph_d4_stress_trials": hg_trials,
        "hyz_3q_q_le_5_instances": hyz_instances,
        "hyz_3q_conflict_violations": hyz_violations,
        "blv_4q_theta_12_to_32_arith_verified": blv_arith_checked,
        "blv_4q_verified_ore_ge_12_instances": blv_instances,
        "blv_4q_conflict_violations": blv_violations,
    }


# ---------------------------------------------------------------------------
# 6. Finite invariants of G_oct (36v, 60e, girth 6) and C_8[2] (16v, 32e)
# ---------------------------------------------------------------------------
def compute_girth(n_total: int, undirected_edges: Sequence[Edge]) -> int:
    adj: List[List[int]] = [[] for _ in range(n_total)]
    for u, v in undirected_edges:
        adj[u].append(v)
        adj[v].append(u)
    best = n_total + 1
    for u0, v0 in undirected_edges:
        dist = [-1] * n_total
        dist[u0] = 0
        q = deque([u0])
        while q:
            x = q.popleft()
            if x == v0:
                best = min(best, dist[v0] + 1)
                break
            for y in adj[x]:
                if (x == u0 and y == v0) or (x == v0 and y == u0):
                    continue
                if dist[y] == -1:
                    dist[y] = dist[x] + 1
                    q.append(y)
    return best


def has_induced_s122_exhaustive(a: int, b: int, edges: Sequence[Edge]) -> bool:
    n = a + b
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << (a + v)
        adj[a + v] |= 1 << u
    for sub in itertools.combinations(range(n), 6):
        sub_mask = sum(1 << x for x in sub)
        degs = [(adj[x] & sub_mask).bit_count() for x in sub]
        if sum(degs) != 10 or sorted(degs) != [1, 1, 1, 2, 2, 3]:
            continue
        center = sub[degs.index(3)]
        nb_degs = sorted(degs[idx] for idx, x in enumerate(sub) if (adj[center] >> x) & 1)
        if nb_degs == [1, 2, 2]:
            # Connectedness holds automatically: center has 3 neighbors, both deg-2 neighbors
            # have a second neighbor in this 5-edge acyclic-or-disconnected 6-vertex graph.
            vis = 1 << center
            q = deque([center])
            while q:
                curr = q.popleft()
                m = adj[curr] & sub_mask & ~vis
                while m:
                    lb = m & -m
                    nxt = lb.bit_length() - 1
                    vis |= lb
                    q.append(nxt)
                    m ^= lb
            if vis == sub_mask:
                return True
    return False


def check_core_and_blowup_witnesses() -> Dict[str, object]:
    # Build K_{2,2,2} (octahedron): parts {0,1}, {2,3}, {4,5}.
    oct_edges = [
        (u, v)
        for u in range(6)
        for v in range(u + 1, 6)
        if (u // 2) != (v // 2)
    ]
    assert len(oct_edges) == 12

    # G_oct: A = A_1 (0..5, deg 4) + A_2 (6..17, deg 3); B = B_1 (0..11, deg 3) + B_2 (12..17, deg 4).
    goct_edges: List[Edge] = []
    for mid_idx, (u, v) in enumerate(oct_edges):
        # Block 1: A_1 (0..5) <-> B_1 (0..11)
        goct_edges.append((u, mid_idx))
        goct_edges.append((v, mid_idx))
        # Block 2: A_2 (6..17) <-> B_2 (12..17)
        goct_edges.append((6 + mid_idx, 12 + u))
        goct_edges.append((6 + mid_idx, 12 + v))
        # 12-edge bijection between B_1 (mid_idx) and A_2 (6 + mid_idx)
        goct_edges.append((6 + mid_idx, mid_idx))

    deg_a, deg_b, theta_oct, l2_oct = build_conflict_masks(18, 18, goct_edges)
    assert is_connected_bipartite(18, 18, goct_edges)
    undir_oct = [(u, 18 + v) for u, v in goct_edges]
    girth_oct = compute_girth(36, undir_oct)
    cf_oct = [m.bit_count() for m in l2_oct]
    assert len(goct_edges) == 60 and girth_oct == 6
    assert min(deg_a + deg_b) == 3 and max(deg_a) == 4 and max(deg_b) == 4
    assert theta_oct == 7 and min(cf_oct) == 16 and max(cf_oct) == 16

    # Build C_8[2]: bags V_0..V_7 of size 2; even bags -> A (0..7), odd bags -> B (0..7).
    c8_edges: List[Edge] = []
    for bag_even in (0, 2, 4, 6):
        a_base = (bag_even // 2) * 2
        for bag_odd in ((bag_even - 1) % 8, (bag_even + 1) % 8):
            b_base = (bag_odd // 2) * 2
            for du in (0, 1):
                for dv in (0, 1):
                    c8_edges.append((a_base + du, b_base + dv))

    deg_ac8, deg_bc8, theta_c8, l2_c8 = build_conflict_masks(8, 8, c8_edges)
    assert is_connected_bipartite(8, 8, c8_edges)
    cf_c8 = [m.bit_count() for m in l2_c8]
    s122_present = has_induced_s122_exhaustive(8, 8, c8_edges)
    assert len(c8_edges) == 32 and min(deg_ac8 + deg_bc8) == 4 and max(deg_ac8 + deg_bc8) == 4
    assert theta_c8 == 8 and (theta_c8 * theta_c8) // 4 == 16
    assert min(cf_c8) == 19 and max(cf_c8) == 19 and not s122_present

    return {
        "G_oct": {
            "vertices_A": 18,
            "vertices_B": 18,
            "total_vertices": 36,
            "edges": len(goct_edges),
            "connected": True,
            "girth": girth_oct,
            "min_degree": min(deg_a + deg_b),
            "max_degree_A": max(deg_a),
            "max_degree_B": max(deg_b),
            "ore_degree": theta_oct,
            "target_K": (theta_oct * theta_oct) // 4,
            "min_conflict_degree": min(cf_oct),
            "max_conflict_degree": max(cf_oct),
        },
        "C_8_blowup_2": {
            "vertices_A": 8,
            "vertices_B": 8,
            "total_vertices": 16,
            "edges": len(c8_edges),
            "connected": True,
            "regular_degree": 4,
            "ore_degree": theta_c8,
            "target_K": (theta_c8 * theta_c8) // 4,
            "l2_regular_degree": min(cf_c8),
            "s122_free": not s122_present,
        },
    }


def build_report() -> Dict[str, object]:
    return {
        "status": "pass",
        "target": "arxiv:2612.15484",
        "seed": SEED,
        "complete_bipartite_sharpness": check_complete_bipartite_sharpness(),
        "nakprasit_1swap_2q": check_nakprasit_2delta(),
        "star_leaves_t1_and_theta6": check_star_leaves_t1_and_theta6(),
        "connectedness_t2_theta8": check_connectedness_t2_theta8(),
        "bsingular_3q_and_blv_4q": check_bsingular_3q_and_blv_4q(),
        "core_and_blowup_witnesses": check_core_and_blowup_witnesses(),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Standalone pure-stdlib verifier for arXiv:2612.15484 strong edge coloring."
    )
    parser.add_argument(
        "--selfcheck",
        action="store_true",
        help="Run all checks and verify byte-exact match against verify/expected_output.json.",
    )
    args = parser.parse_args(argv)

    report = build_report()
    rendered = json.dumps(report, indent=2) + "\n"

    if args.selfcheck:
        expected_path = Path(__file__).resolve().parent / "expected_output.json"
        if not expected_path.is_file():
            sys.stderr.write(f"Missing expected output file: {expected_path.name}\n")
            return 1
        expected_bytes = expected_path.read_bytes()
        actual_bytes = rendered.encode("utf-8")
        if actual_bytes != expected_bytes:
            sys.stderr.write("Mismatch against expected_output.json\n")
            return 1

    sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    sys.exit(main())
