/-
  lib/PermInvList.lean — T46 shared library, cycle 326 (G10-1): inverse of a selection list.

    idx l j        position of the first occurrence of j in l (|l| if absent)
    nth_idx        j ∈ l ⇒ nth l (idx l j) = j
    idx_nth        l distinct, i < |l| ⇒ idx l (nth l i) = i
    idx_lt         j ∈ l ⇒ idx l j < |l|
    invL l n       [idx l 0, …, idx l (n−1)];  len_invL, nth_invL
    perm_full      length n, values < n, distinct ⇒ contains all of 0..n−1
    list_ext_nth   equal length and all nth equal ⇒ equal lists
  Lean 4 core only, no axioms.
-/
import lib.DetMul
import lib.GaussTwo2

namespace LibPermInv
open LibDetExpand LibPoly LibSum

def idx : List Nat → Nat → Nat
  | [], _ => 0
  | a :: l, j => cond (Nat.beq a j) 0 (idx l j + 1)

theorem nth_idx {j : Nat} : ∀ {l : List Nat}, j ∈ l → nth l (idx l j) = j
  | [], h => nomatch h
  | a :: l, h => by
    show nth (a :: l) (cond (Nat.beq a j) 0 (idx l j + 1)) = j
    cases e : Nat.beq a j with
    | true => exact LibMod.beq_true e
    | false =>
      have hj : j ∈ l := by
        cases h with
        | head => exact absurd (LibMod.beq_self j) (by rw [e]; exact fun h => Bool.noConfusion h)
        | tail _ h' => exact h'
      exact nth_idx hj

theorem idx_lt {j : Nat} : ∀ {l : List Nat}, j ∈ l → idx l j < l.length
  | [], h => nomatch h
  | a :: l, h => by
    show cond (Nat.beq a j) 0 (idx l j + 1) < l.length + 1
    cases e : Nat.beq a j with
    | true => exact Nat.zero_lt_succ _
    | false =>
      have hj : j ∈ l := by
        cases h with
        | head => exact absurd (LibMod.beq_self j) (by rw [e]; exact fun h => Bool.noConfusion h)
        | tail _ h' => exact h'
      exact Nat.succ_lt_succ (idx_lt hj)

theorem idx_nth : ∀ (l : List Nat) (i : Nat), Dist l → i < l.length → idx l (nth l i) = i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, _, _ => by show cond (Nat.beq a a) 0 _ = 0; rw [LibMod.beq_self]; rfl
  | a :: l, i + 1, ⟨h1, h2⟩, hi => by
    show cond (Nat.beq a (nth l i)) 0 (idx l (nth l i) + 1) = i + 1
    have hmem := LibDetPermList.nth_mem l i (Nat.lt_of_succ_lt_succ hi)
    rw [LibBoolNat.ne_beq (fun e => h1 (nth l i) hmem e.symm), idx_nth l i h2 (Nat.lt_of_succ_lt_succ hi)]; rfl

def invL (l : List Nat) (n : Nat) : List Nat := (rng n).map (fun j => idx l j)

theorem nth_map_rng (f : Nat → Nat) : ∀ (n j : Nat), j < n → nth ((rng n).map f) j = f j
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h => by
    show nth ((rng n ++ [n]).map f) j = f j
    rw [LibSum.map_app]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e =>
      have hl : ((rng n).map f).length = n := by rw [LibEulerFF.len_map, LibGaussTwo2.len_rng']
      rw [e, show ([n] : List Nat).map f = [f n] from rfl]
      have t := nth_app_eq (f n) ((rng n).map f)
      rw [hl] at t; exact t
    | inr l =>
      rw [show ([n] : List Nat).map f = [f n] from rfl, nth_app_lt (f n) _ j (by rw [LibEulerFF.len_map, LibGaussTwo2.len_rng']; exact l)]
      exact nth_map_rng f n j l

theorem len_invL (l : List Nat) (n : Nat) : (invL l n).length = n := by
  unfold invL; rw [LibEulerFF.len_map, LibGaussTwo2.len_rng']

theorem nth_invL (l : List Nat) (n j : Nat) (hj : j < n) : nth (invL l n) j = idx l j := nth_map_rng _ n j hj

/-- Permutation: length n, values < n, distinct ⇒ contains all of 0..n−1. -/
theorem perm_full (n : Nat) (l : List Nat) (hlen : l.length = n) (hv : ∀ x, x ∈ l → x < n) (hd : Dist l) :
    ∀ j, j < n → j ∈ l := by
  intro j hj
  have hsub : ∀ x, x ∈ rng n → x ∈ l := by
    intro x hx
    cases LibGaussTwo.mem_or_not x l with
    | inl h => exact h
    | inr hn =>
      exfalso
      have h1 : ∀ y, y ∈ l → y ∈ LibProdPerm.remN x (rng n) := fun y hy =>
        LibProdPerm.mem_rem (fun e => hn (by rw [← e]; exact hy)) (LibFFInst.mem_rng_of n y (hv y hy))
      have h2 := LibDist.sub_len _ _ hd h1
      have h3 := LibGaussTwo.len_remN x (rng n) hx
      rw [hlen, LibGaussTwo2.len_rng'] at *
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq h3)) h2)
  exact hsub j (LibFFInst.mem_rng_of n j hj)

theorem list_ext_nth : ∀ (l m : List Nat), l.length = m.length → (∀ i, i < l.length → nth l i = nth m i) → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | a :: l, b :: m, h, hn => by
    have e0 : a = b := hn 0 (Nat.zero_lt_succ _)
    rw [e0, list_ext_nth l m (Nat.succ.inj h) (fun i hi => hn (i + 1) (Nat.succ_lt_succ hi))]

def IsPerm (n : Nat) (l : List Nat) : Prop := l.length = n ∧ (∀ x, x ∈ l → x < n) ∧ Dist l

theorem nth_lt {n : Nat} {l : List Nat} (hp : IsPerm n l) {i : Nat} (hi : i < n) : nth l i < n :=
  hp.2.1 _ (LibDetPermList.nth_mem l i (by rw [hp.1]; exact hi))

theorem invL_perm {n : Nat} {l : List Nat} (hp : IsPerm n l) : IsPerm n (invL l n) := by
  refine ⟨len_invL l n, fun x hx => ?_, ?_⟩
  · obtain ⟨j, hj, e⟩ := LibEulerFF.mem_map_inv (fun j => idx l j) hx
    rw [← e, ← hp.1]; exact idx_lt (perm_full n l hp.1 hp.2.1 hp.2.2 j (LibBinom.mem_rng hj))
  · exact LibDist.dist_map _ (rng n) (LibGaussTwo.dist_rng n) (fun x y hx hy e => by
      have hx' := perm_full n l hp.1 hp.2.1 hp.2.2 x (LibBinom.mem_rng hx)
      have hy' := perm_full n l hp.1 hp.2.1 hp.2.2 y (LibBinom.mem_rng hy)
      rw [← nth_idx hx', ← nth_idx hy']; exact congrArg (nth l) e)

theorem nth_invL_nth {n : Nat} {l : List Nat} (hp : IsPerm n l) {i : Nat} (hi : i < n) : nth (invL l n) (nth l i) = i := by
  rw [nth_invL l n _ (nth_lt hp hi), idx_nth l i hp.2.2 (by rw [hp.1]; exact hi)]

theorem invL_invL {n : Nat} {l : List Nat} (hp : IsPerm n l) : invL (invL l n) n = l := by
  have hq := invL_perm hp
  apply list_ext_nth
  · rw [len_invL, hp.1]
  · intro i hi
    rw [len_invL] at hi
    rw [nth_invL _ n i hi]
    have hk := nth_lt hp hi
    have e := nth_invL_nth hp hi
    calc idx (invL l n) i = idx (invL l n) (nth (invL l n) (nth l i)) := by rw [e]
      _ = nth l i := idx_nth (invL l n) (nth l i) hq.2.2 (by rw [len_invL]; exact hk)

end LibPermInv

#print axioms LibPermInv.nth_idx
#print axioms LibPermInv.idx_nth
#print axioms LibPermInv.nth_map_rng
#print axioms LibPermInv.perm_full
#print axioms LibPermInv.list_ext_nth
#print axioms LibPermInv.invL_perm
#print axioms LibPermInv.invL_invL

#print axioms LibPermInv.idx_lt
#print axioms LibPermInv.len_invL
#print axioms LibPermInv.nth_invL
#print axioms LibPermInv.nth_lt
#print axioms LibPermInv.nth_invL_nth
