/-
  T330 piece 2601. found/Pnp2601 -- H67 path (i), piece K3d: the voting circuit is well formed.
  The YES instances of Pnp2514.yesG ask for a well-formed NAND circuit and an output wire in range. Relocated gates
  are well formed when the old circuit is and the wire map is bounded (wf_mapC); finR stays bounded (bnd_finR); so
  build and voteC of Pnp2600 are well formed (wf_build, wf_voteC), and the counter wires, in particular the output
  wire of vote_thr, lie below n + 1 + |voteC| (out_lt).
    * wfc_app, wf_mapC, bnd_finR, wf_build, wf_start, wf_voteC, finCs_lt, nthD_lt, out_lt.
  CIC dependence: none.
-/
import found.Pnp2600
namespace Found.Pnp2601
set_option autoImplicit false
open Found.Pnp2512 (NG WFC)
open Found.Pnp2596 (mapC finR upd Bnd bnd_step wfc_shift len_mapC)
open Found.Pnp2598 (stepG newC all_lt all_lt_mono wf_step len_stepG len_newC)
open Found.Pnp2600 (build finCs GoodV rep start voteC voteO newC_lt len_build len_voteC len_rep rep_lt nthD)

theorem wfc_app (n : Nat) : forall (k : Nat) (A B : List NG), WFC n k A -> WFC n (k + A.length) B -> WFC n k (A ++ B)
  | _, [], _, _, hb => hb
  | k, g :: A, B, ha, hb => by
    refine ⟨ha.1, wfc_app n (k + 1) A B ha.2 ?_⟩
    have e : k + (A.length + 1) = k + 1 + A.length := by lib_nat
    show WFC n (k + 1 + A.length) B
    rw [<- e]; exact hb

/-- **Relocated gates are well formed.** -/
theorem wf_mapC (n : Nat) : forall (C : List NG) (m k : Nat) (rho : Nat -> Nat), WFC m 0 C -> Bnd m (n + k) rho ->
    WFC n k (mapC rho m (n + k) C)
  | [], _, _, _, _, _ => trivial
  | g :: C, m, k, rho, hw, hb => by
    refine ⟨⟨hb g.1 hw.1.1, hb g.2 hw.1.2⟩, ?_⟩
    have e : n + k + 1 = n + (k + 1) := rfl
    show WFC n (k + 1) (mapC (upd rho m (n + k)) (m + 1) (n + k + 1) C)
    rw [e]
    exact wf_mapC n C (m + 1) (k + 1) (upd rho m (n + k)) (wfc_shift m 0 C hw.2) (by rw [<- e]; exact bnd_step m (n + k) rho hb)

theorem bnd_finR : forall (C : List NG) (m L : Nat) (rho : Nat -> Nat), Bnd m L rho -> Bnd (m + C.length) (L + C.length) (finR rho m L C)
  | [], _, _, _, hb => hb
  | _ :: C, m, L, rho, hb => by
    have b := bnd_finR C (m + 1) (L + 1) (upd rho m L) (bnd_step m L rho hb)
    have e1 : m + 1 + C.length = m + (C.length + 1) := by lib_nat
    have e2 : L + 1 + C.length = L + (C.length + 1) := by lib_nat
    rw [e1, e2] at b; exact b

/-- **The voter-and-counter gates are well formed.** -/
theorem wf_build (n : Nat) : forall (Vs : List (Prod (List NG) Nat)) (k : Nat) (cs : List Nat), GoodV n Vs -> n + 1 < n + k ->
    all_lt (n + k) cs -> WFC n k (build n (n + k) cs Vs)
  | [], _, _, _, _, _ => trivial
  | V :: Vs, k, cs, hg, hk, hc => by
    have hb : Bnd n (n + k) (fun i => i) := fun i hi => Nat.lt_of_lt_of_le hi (Nat.le_add_right n k)
    have w1 := wf_mapC n V.1 n k (fun i => i) hg.1.1 hb
    have bf := bnd_finR V.1 n (n + k) (fun i => i) hb
    have hp : finR (fun i => i) n (n + k) V.1 V.2 < n + (k + V.1.length) := by
      have := bf V.2 hg.1.2; rw [<- Nat.add_assoc]; exact this
    have e1 : n + k + V.1.length = n + (k + V.1.length) := Nat.add_assoc _ _ _
    have w2 := wf_step n (finR (fun i => i) n (n + k) V.1 V.2) (k + V.1.length) (n + 1) cs hp
      (Nat.lt_of_lt_of_le hk (Nat.add_le_add_left (Nat.le_add_right _ _) n))
      (all_lt_mono _ _ (Nat.add_le_add_left (Nat.le_add_right _ _) n) cs hc)
    have e2 : n + k + V.1.length + 3 * cs.length = n + (k + V.1.length + 3 * cs.length) := by lib_nat
    have w3 := wf_build n Vs (k + V.1.length + 3 * cs.length) (newC (n + k + V.1.length) cs) hg.2
      (Nat.lt_of_lt_of_le hk (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) n))
      (by rw [<- e2]; exact newC_lt _ cs)
    show WFC n k (mapC (fun i => i) n (n + k) V.1 ++ (stepG (n + k + V.1.length) (finR (fun i => i) n (n + k) V.1 V.2) (n + 1) cs ++
      build n (n + k + V.1.length + 3 * cs.length) (newC (n + k + V.1.length) cs) Vs))
    rw [e1, show n + (k + V.1.length) + 3 * cs.length = n + (k + V.1.length + 3 * cs.length) from Nat.add_assoc _ _ _]
    rw [e1] at w3
    refine wfc_app n k _ _ w1 ?_
    rw [len_mapC]
    refine wfc_app n (k + V.1.length) _ _ w2 ?_
    rw [len_stepG]
    exact w3

theorem wf_start (n : Nat) : WFC (n + 1) 0 (start (n + 1)) :=
  ⟨⟨Nat.succ_pos n, Nat.succ_pos n⟩, ⟨⟨Nat.lt_of_lt_of_le (Nat.succ_pos n) (Nat.le_succ _), Nat.lt_succ_self _⟩,
    ⟨⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩, trivial⟩⟩⟩

/-- **The voting circuit is well formed.** -/
theorem wf_voteC (n h : Nat) (Vs : List (Prod (List NG) Nat)) (hg : GoodV (n + 1) Vs) : WFC (n + 1) 0 (voteC (n + 1) h Vs) := by
  show WFC (n + 1) 0 (start (n + 1) ++ build (n + 1) (n + 1 + 3) (rep (n + 1 + 2) h) Vs)
  refine wfc_app (n + 1) 0 _ _ (wf_start n) ?_
  show WFC (n + 1) (0 + 3) (build (n + 1) (n + 1 + 3) _ Vs)
  exact wf_build (n + 1) Vs 3 _ hg (Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos 1)) (n + 1))
    (rep_lt _ _ (Nat.add_lt_add_left (Nat.lt_succ_self 2) (n + 1)) h)

theorem finCs_lt (n : Nat) : forall (Vs : List (Prod (List NG) Nat)) (L : Nat) (cs : List Nat), all_lt L cs ->
    all_lt (L + (build n L cs Vs).length) (finCs n L cs Vs)
  | [], L, cs, hc => hc
  | V :: Vs, L, cs, hc => by
    have ih := finCs_lt n Vs (L + V.1.length + 3 * cs.length) (newC (L + V.1.length) cs) (newC_lt _ cs)
    show all_lt (L + (mapC (fun i => i) n L V.1 ++ (stepG _ _ (n + 1) cs ++ build n (L + V.1.length + 3 * cs.length) (newC (L + V.1.length) cs) Vs)).length) _
    rw [Found.Pnp2593.len_app', Found.Pnp2593.len_app', len_mapC, len_stepG]
    have e : L + (V.1.length + (3 * cs.length + (build n (L + V.1.length + 3 * cs.length) (newC (L + V.1.length) cs) Vs).length)) =
      L + V.1.length + 3 * cs.length + (build n (L + V.1.length + 3 * cs.length) (newC (L + V.1.length) cs) Vs).length := by lib_nat
    rw [e]; exact ih

theorem nthD_lt (L : Nat) : forall (l : List Nat) (i : Nat), all_lt L l -> i < l.length -> nthD l i < L
  | [], i, _, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, hl, _ => hl.1
  | _ :: l, i + 1, hl, h => nthD_lt L l i hl.2 (Nat.lt_of_succ_lt_succ h)

/-- **The output wire of vote_thr is in range.** -/
theorem out_lt (n h : Nat) (Vs : List (Prod (List NG) Nat)) :
    nthD (voteO (n + 1) (h + 1) Vs) h < n + 1 + (voteC (n + 1) (h + 1) Vs).length := by
  have f := finCs_lt (n + 1) Vs (n + 1 + 3) (rep (n + 1 + 2) (h + 1)) (rep_lt _ _ (Nat.add_lt_add_left (Nat.lt_succ_self _) _) _)
  have e : n + 1 + 3 + (build (n + 1) (n + 1 + 3) (rep (n + 1 + 2) (h + 1)) Vs).length = n + 1 + (voteC (n + 1) (h + 1) Vs).length := by
    show _ = n + 1 + (start (n + 1) ++ _).length
    rw [Found.Pnp2593.len_app']; show _ = n + 1 + (3 + _); lib_nat
  rw [e] at f
  apply nthD_lt _ _ h f
  show h < (finCs _ _ _ Vs).length
  rw [Found.Pnp2600.len_finCs, len_rep]; exact Nat.lt_succ_self h

end Found.Pnp2601

#print axioms Found.Pnp2601.wfc_app
#print axioms Found.Pnp2601.wf_mapC
#print axioms Found.Pnp2601.bnd_finR
#print axioms Found.Pnp2601.wf_build
#print axioms Found.Pnp2601.wf_start
#print axioms Found.Pnp2601.wf_voteC
#print axioms Found.Pnp2601.finCs_lt
#print axioms Found.Pnp2601.nthD_lt
#print axioms Found.Pnp2601.out_lt
