/-
  T330 piece 2600. found/Pnp2600 -- H67 path (i), piece K3c: k voter circuits and the counter as one NAND circuit.
  For OPS 2018 Lemma 23 (original checked) the k voters found by Pnp2594 are joined into one NAND circuit. voteC n h Vs
  first makes the constant wires 1 (at n + 1) and 0 (at n + 2) from input 0, then for each voter (C, o) runs C relocated
  behind the current wires (Pnp2596.mapC with the identity on inputs) and one counter update (Pnp2598.stepG) with its
  output wire. vote_out: on an input x of length n >= 1, the final counter wires carry the thresholds
  [z >= 1], ..., [z >= h] of z = number of voters whose output is 1; vote_thr reads [z >= h + 1] off one wire.
  Size: 3 + sum |C_i| + 3 (h + 1) k gates (len_voteC).
    * build, finCs, rep, newC_lt, votes, GoodV, build_run, rep_thr, start, voteC, voteO, len_rep, rep_lt, vote_out,
      nthD, nthB, nth_map, nth_thr, len_finCs, vote_thr, sumC, len_build, len_voteC.
  CIC dependence: none.
-/
import found.Pnp2598
import found.Pnp2594
namespace Found.Pnp2600
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2596 (mapC finR Agr Bnd run_map run_out len_runN len_mapC rdW_app_lt rdW_app_len len_app1)
open Found.Pnp2598 (runN_app rdW_pre stepG newC updL all_lt all_lt_mono len_stepG map_congrL mem_lt run_step thrF thr_upd len_newC)
open Found.Pnp2591 (wcnt)

/-- Voters one after another, each followed by one counter update. -/
def build (n : Nat) : Nat -> List Nat -> List (Prod (List NG) Nat) -> List NG
  | _, _, [] => []
  | L, cs, V :: Vs => mapC (fun i => i) n L V.1 ++
      (stepG (L + V.1.length) (finR (fun i => i) n L V.1 V.2) (n + 1) cs ++
        build n (L + V.1.length + 3 * cs.length) (newC (L + V.1.length) cs) Vs)

def finCs (n : Nat) : Nat -> List Nat -> List (Prod (List NG) Nat) -> List Nat
  | _, cs, [] => cs
  | L, cs, V :: Vs => finCs n (L + V.1.length + 3 * cs.length) (newC (L + V.1.length) cs) Vs

def rep (a : Nat) : Nat -> List Nat
  | 0 => []
  | h + 1 => a :: rep a h

theorem newC_lt : forall (L : Nat) (cs : List Nat), all_lt (L + 3 * cs.length) (newC L cs)
  | _, [] => trivial
  | L, _ :: cs => by
    have e : L + 3 * (cs.length + 1) = L + 3 + 3 * cs.length := by lib_nat
    show all_lt (L + 3 * (cs.length + 1)) ((L + 2) :: newC (L + 3) cs)
    rw [e]
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self (L + 2)) (Nat.le_add_right _ _), newC_lt (L + 3) cs⟩

def votes (x : List Bool) (V : Prod (List NG) Nat) : Bool := rdW (runN x V.1) V.2

def GoodV (n : Nat) : List (Prod (List NG) Nat) -> Prop
  | [] => True
  | V :: Vs => (WFC n 0 V.1 /\ V.2 < n + V.1.length) /\ GoodV n Vs

/-- **Invariant of the voting circuit.** -/
theorem build_run (x : List Bool) (n : Nat) (hx : x.length = n) : forall (Vs : List (Prod (List NG) Nat)) (ws : List Bool)
    (cs : List Nat) (z : Nat), GoodV n Vs -> n + 1 < ws.length -> (forall i, i < n -> rdW ws i = rdW x i) ->
    rdW ws (n + 1) = true -> all_lt ws.length cs -> cs.map (rdW ws) = thrF z 0 cs.length ->
    (finCs n ws.length cs Vs).map (rdW (runN ws (build n ws.length cs Vs))) =
      thrF (z + wcnt (votes x) Vs) 0 cs.length
  | [], _, _, _, _, _, _, _, _, hv => hv
  | V :: Vs, ws, cs, z, hg, hn, hi, h1, hc, hv => by
    let C := V.1
    let o := V.2
    let ws1 := runN ws (mapC (fun i => i) n ws.length C)
    have l1 : ws1.length = ws.length + C.length := by show (runN ws _).length = _; rw [len_runN, len_mapC]
    have hnL : n < ws.length := Nat.lt_of_succ_lt hn
    have ha : Agr x ws (fun i => i) := fun i hi' => by rw [hx] at hi'; exact hi i hi'
    have hb : Bnd x.length ws.length (fun i => i) := fun i hi' => by rw [hx] at hi'; exact Nat.lt_trans hi' hnL
    have hw : WFC x.length 0 C := by rw [hx]; exact hg.1.1
    have rm := run_map C x ws (fun i => i) hw hb ha
    rw [hx] at rm
    have ro : rdW ws1 (finR (fun i => i) n ws.length C o) = votes x V := by
      have r := run_out C x ws (fun i => i) hw hb ha o (by rw [hx]; exact hg.1.2)
      rw [hx] at r; exact r
    have hp : finR (fun i => i) n ws.length C o < ws1.length := by
      have b2 := rm.2 o (by rw [len_runN, hx]; exact hg.1.2)
      exact b2
    have pre1 : forall i, i < ws.length -> rdW ws1 i = rdW ws i := fun i hi' => rdW_pre _ ws i hi'
    have hq1 : n + 1 < ws1.length := by rw [l1]; exact Nat.lt_of_lt_of_le hn (Nat.le_add_right _ _)
    have hc1 : all_lt ws1.length cs := by rw [l1]; exact all_lt_mono _ _ (Nat.le_add_right _ _) cs hc
    have rs := run_step (finR (fun i => i) n ws.length C o) cs ws1 (n + 1) hp hq1 hc1
    rw [ro, pre1 (n + 1) hn, h1, map_congrL (rdW ws1) (rdW ws) cs (fun i hm => pre1 i (mem_lt _ cs hc i hm)), hv] at rs
    have rs2 := rs.trans (thr_upd (votes x V) z cs.length 0)
    let ws2 := runN ws1 (stepG ws1.length (finR (fun i => i) n ws.length C o) (n + 1) cs)
    have l2 : ws2.length = ws.length + C.length + 3 * cs.length := by
      show (runN ws1 _).length = _; rw [len_runN, len_stepG, l1]
    have pre2 : forall i, i < ws.length -> rdW ws2 i = rdW ws i := fun i hi' =>
      (rdW_pre _ ws1 i (by rw [l1]; exact Nat.lt_of_lt_of_le hi' (Nat.le_add_right _ _))).trans (pre1 i hi')
    have ih := build_run x n hx Vs ws2 (newC ws1.length cs) (z + cond (votes x V) 1 0) hg.2
      (by rw [l2]; exact Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_add_right _ C.length) (Nat.le_add_right _ _)))
      (fun i hi' => (pre2 i (Nat.lt_trans hi' hnL)).trans (hi i hi'))
      ((pre2 (n + 1) hn).trans h1)
      (by rw [l2, <- l1]; exact newC_lt ws1.length cs)
      (by rw [len_newC]; exact rs2)
    rw [l2, len_newC, <- l1] at ih
    have e : z + cond (votes x V) 1 0 + wcnt (votes x) Vs = z + wcnt (votes x) (V :: Vs) := by
      show _ = z + (cond (votes x V) 1 0 + wcnt (votes x) Vs); lib_nat
    rw [e] at ih
    show (finCs n (ws.length + C.length + 3 * cs.length) (newC (ws.length + C.length) cs) Vs).map
      (rdW (runN ws (mapC (fun i => i) n ws.length C ++ (stepG (ws.length + C.length) (finR (fun i => i) n ws.length C o) (n + 1) cs ++
        build n (ws.length + C.length + 3 * cs.length) (newC (ws.length + C.length) cs) Vs)))) = _
    rw [runN_app, runN_app, <- l1]
    exact ih

theorem rep_thr (ws : List Bool) (a : Nat) (ha : rdW ws a = false) (z0 : Nat) (hz : z0 = 0) : forall (h s : Nat),
    (rep a h).map (rdW ws) = thrF z0 s h
  | 0, _ => rfl
  | h + 1, s => by
    show rdW ws a :: (rep a h).map (rdW ws) = Nat.ble (s + 1) z0 :: thrF z0 (s + 1) h
    rw [ha, rep_thr ws a ha z0 hz h (s + 1), hz]; rfl

def start (n : Nat) : List NG := [(0, 0), (0, n), (n + 1, n + 1)]

def voteC (n h : Nat) (Vs : List (Prod (List NG) Nat)) : List NG := start n ++ build n (n + 3) (rep (n + 2) h) Vs
def voteO (n h : Nat) (Vs : List (Prod (List NG) Nat)) : List Nat := finCs n (n + 3) (rep (n + 2) h) Vs

theorem len_rep (a : Nat) : forall h, (rep a h).length = h
  | 0 => rfl
  | h + 1 => by show (rep a h).length + 1 = h + 1; rw [len_rep a h]

theorem rep_lt (a L : Nat) (hl : a < L) : forall h, all_lt L (rep a h)
  | 0 => trivial
  | h + 1 => ⟨hl, rep_lt a L hl h⟩

/-- **The counter wires of the voting circuit carry the thresholds of the number of 1-votes.** -/
theorem vote_out (x : List Bool) (n h : Nat) (hx : x.length = n + 1) (Vs : List (Prod (List NG) Nat)) (hg : GoodV (n + 1) Vs) :
    (voteO (n + 1) h Vs).map (rdW (runN x (voteC (n + 1) h Vs))) = thrF (wcnt (votes x) Vs) 0 h := by
  let w1 := x ++ [!(rdW x 0 && rdW x 0)]
  let w2 := w1 ++ [!(rdW w1 0 && rdW w1 (n + 1))]
  let w3 := w2 ++ [!(rdW w2 (n + 2) && rdW w2 (n + 2))]
  have l1 : w1.length = n + 2 := by show (x ++ _).length = _; rw [len_app1, hx]
  have l2 : w2.length = n + 3 := by show (w1 ++ _).length = _; rw [len_app1, l1]
  have l3 : w3.length = n + 4 := by show (w2 ++ _).length = _; rw [len_app1, l2]
  have p1 : forall i, i < n + 1 -> rdW w1 i = rdW x i := fun i hi => rdW_app_lt x _ i (by rw [hx]; exact hi)
  have p2 : forall i, i < n + 2 -> rdW w2 i = rdW w1 i := fun i hi => rdW_app_lt w1 _ i (by rw [l1]; exact hi)
  have p3 : forall i, i < n + 3 -> rdW w3 i = rdW w2 i := fun i hi => rdW_app_lt w2 _ i (by rw [l2]; exact hi)
  have v1 : rdW w1 (n + 1) = !(rdW x 0 && rdW x 0) := by
    have : n + 1 = x.length := hx.symm
    show rdW (x ++ _) (n + 1) = _; rw [this, rdW_app_len]
  have v2 : rdW w2 (n + 2) = true := by
    have : n + 2 = w1.length := l1.symm
    show rdW (w1 ++ _) (n + 2) = _
    rw [this, rdW_app_len, p1 0 (Nat.succ_pos n), v1]
    cases rdW x 0 <;> rfl
  have v3 : rdW w3 (n + 3) = false := by
    have : n + 3 = w2.length := l2.symm
    show rdW (w2 ++ _) (n + 3) = _
    rw [this, rdW_app_len, v2]; rfl
  have r0 : runN x (voteC (n + 1) h Vs) = runN w3 (build (n + 1) (n + 4) (rep (n + 3) h) Vs) := by
    show runN x (start (n + 1) ++ _) = _; rw [runN_app]; rfl
  show (finCs (n + 1) (n + 4) (rep (n + 3) h) Vs).map (rdW (runN x (voteC (n + 1) h Vs))) = _
  rw [r0, <- l3]
  have b := build_run x (n + 1) hx Vs w3 (rep (n + 3) h) 0 hg (by rw [l3]; exact Nat.lt_succ_of_le (Nat.le_succ _))
    (fun i hi => by
      rw [p3 i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2)), p2 i (Nat.lt_of_lt_of_le hi (Nat.le_succ _)), p1 i hi])
    (by rw [p3 (n + 2) (Nat.lt_succ_self _)]; exact v2)
    (by rw [l3]; exact rep_lt (n + 3) (n + 4) (Nat.lt_succ_self _) h)
    (by rw [len_rep]; exact rep_thr w3 (n + 3) v3 0 rfl h 0)
  rw [len_rep, Nat.zero_add] at b
  exact b

def nthD : List Nat -> Nat -> Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthD l i

def nthB : List Bool -> Nat -> Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthB l i

theorem nth_map (f : Nat -> Bool) : forall (l : List Nat) (i : Nat), i < l.length -> nthB (l.map f) i = f (nthD l i)
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_map f l i (Nat.lt_of_succ_lt_succ h)

theorem nth_thr (z : Nat) : forall (h s : Nat), nthB (thrF z s (h + 1)) h = Nat.ble (s + h + 1) z
  | 0, s => rfl
  | h + 1, s => by
    show nthB (thrF z (s + 1) (h + 1)) h = _
    rw [nth_thr z h (s + 1)]
    have e : s + 1 + h + 1 = s + (h + 1) + 1 := by lib_nat
    rw [e]

theorem len_finCs (n : Nat) : forall (L : Nat) (cs : List Nat) (Vs : List (Prod (List NG) Nat)), (finCs n L cs Vs).length = cs.length
  | _, _, [] => rfl
  | L, cs, V :: Vs => by
    show (finCs n _ (newC (L + V.1.length) cs) Vs).length = _
    rw [len_finCs n _ (newC (L + V.1.length) cs) Vs, len_newC]

/-- **The voting circuit computes [at least h + 1 voters say 1] at one wire.** -/
theorem vote_thr (x : List Bool) (n h : Nat) (hx : x.length = n + 1) (Vs : List (Prod (List NG) Nat)) (hg : GoodV (n + 1) Vs) :
    rdW (runN x (voteC (n + 1) (h + 1) Vs)) (nthD (voteO (n + 1) (h + 1) Vs) h) = Nat.ble (h + 1) (wcnt (votes x) Vs) := by
  have v := vote_out x n (h + 1) hx Vs hg
  have l : h < (voteO (n + 1) (h + 1) Vs).length := by
    show h < (finCs _ _ _ Vs).length; rw [len_finCs, len_rep]; exact Nat.lt_succ_self h
  rw [<- nth_map (rdW (runN x (voteC (n + 1) (h + 1) Vs))) _ h l, v, nth_thr, Nat.zero_add]

def sumC : List (Prod (List NG) Nat) -> Nat
  | [] => 0
  | V :: Vs => V.1.length + sumC Vs

theorem len_build (n : Nat) : forall (L : Nat) (cs : List Nat) (Vs : List (Prod (List NG) Nat)),
    (build n L cs Vs).length = sumC Vs + 3 * cs.length * Vs.length
  | _, _, [] => rfl
  | L, cs, V :: Vs => by
    show (mapC _ n L V.1 ++ (stepG _ _ (n + 1) cs ++ build n _ (newC (L + V.1.length) cs) Vs)).length = _
    rw [Found.Pnp2593.len_app', Found.Pnp2593.len_app', len_mapC, len_stepG, len_build n _ (newC (L + V.1.length) cs) Vs, len_newC]
    show _ = V.1.length + sumC Vs + 3 * cs.length * (Vs.length + 1)
    lib_nat

theorem len_voteC (n h : Nat) (Vs : List (Prod (List NG) Nat)) : (voteC n h Vs).length = 3 + sumC Vs + 3 * h * Vs.length := by
  show (start n ++ _).length = _
  rw [Found.Pnp2593.len_app', len_build, len_rep]
  show 3 + (sumC Vs + 3 * h * Vs.length) = _; lib_nat

end Found.Pnp2600

#print axioms Found.Pnp2600.newC_lt
#print axioms Found.Pnp2600.build_run
#print axioms Found.Pnp2600.rep_thr
#print axioms Found.Pnp2600.len_rep
#print axioms Found.Pnp2600.rep_lt
#print axioms Found.Pnp2600.vote_out
#print axioms Found.Pnp2600.nth_map
#print axioms Found.Pnp2600.nth_thr
#print axioms Found.Pnp2600.len_finCs
#print axioms Found.Pnp2600.vote_thr
#print axioms Found.Pnp2600.len_build
#print axioms Found.Pnp2600.len_voteC
