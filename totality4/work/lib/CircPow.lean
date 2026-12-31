/-
  lib/CircPow.lean — T46 shared library, cycle 727 (G616): powers and traces of the cyclic permutation.

    nxt_md       i < n ⇒ nxt n i = (i + 1) mod n
    nxtk         nxt applied k times;  nxtk_md: nxtk k i = (i + k) mod n
    Cpow         (C_n^k) i j = [j = (i + k) mod n]
    tr_C_mid     0 < k < n ⇒ tr C_n^k = 0
    tr_C_n       tr C_n^n = n
  Lean 4 core only, no axioms.
-/
import lib.CircChar

namespace LibCircPow
open DetChain LibRing LibSum LibMod LibCircPerm LibRowSubsets

theorem nxt_md (n' i : Nat) (hi : i < n' + 1) : nxt (n' + 1) i = md (n' + 1) (i + 1) := by
  unfold nxt
  cases Nat.decEq i n' with
  | isTrue e =>
    subst e; rw [LibRowSubsets.beq_self]
    show 0 = md (i + 1) (i + 1)
    have := md_add_mul (pos i) 0 1
    rw [Nat.zero_add, Nat.mul_one] at this
    rw [this]; rfl
  | isFalse e =>
    rw [LibUnitRow.beq_ne (fun h => e (Nat.succ.inj h))]
    exact (md_of_lt (pos n') (Nat.succ_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) e))).symm

def nxtk (n : Nat) : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i => nxt n (nxtk n k i)

theorem nxtk_md (n' i : Nat) (hi : i < n' + 1) : ∀ k, nxtk (n' + 1) k i = md (n' + 1) (i + k)
  | 0 => (md_of_lt (pos n') hi).symm
  | k + 1 => by
    show nxt (n' + 1) (nxtk (n' + 1) k i) = _
    rw [nxtk_md n' i hi k, nxt_md n' _ (md_lt (pos n') _), md_add_l (pos n')]; rfl

variable {R : Type} (K : CRing R)

theorem sum_pick (g : Nat → R) (l0 : Nat) : ∀ N, l0 < N →
    sum (toSemi K) (fun l => K.mul (LibLegSum.indK (toSemi K) (decide (l = l0))) (g l)) (rng N) = g l0
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    rw [sum_rng_succ]
    cases Nat.lt_or_ge l0 N with
    | inl hl =>
      rw [sum_pick g l0 N hl, decide_eq_false (fun e : N = l0 => Nat.lt_irrefl N (e ▸ hl))]
      show K.add (g l0) (K.mul K.zero (g N)) = g l0; generalize g l0 = a; generalize g N = b; lib_ring
    | inr hl =>
      have e : l0 = N := Nat.le_antisymm (Nat.le_of_lt_succ h) hl
      subst e
      have hz : sum (toSemi K) (fun l => K.mul (LibLegSum.indK (toSemi K) (decide (l = l0))) (g l)) (rng l0) = K.zero :=
        (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun l hl' => by
          rw [decide_eq_false (fun e => Nat.lt_irrefl l0 (by have h := LibBinom.mem_rng hl'; rw [e] at h; exact h))]
          show K.mul K.zero (g l) = K.zero; generalize g l = a; lib_ring)).trans (sum_zero (toSemi K) _)
      rw [hz, decide_eq_true rfl]
      show K.add K.zero (K.mul K.one (g l0)) = g l0; generalize g l0 = a; lib_ring

theorem Cpow (n' : Nat) : ∀ (k i j : Nat), i < n' + 1 →
    LibMat.mpow (toSemi K) (n' + 1) (Cn K (n' + 1)) k i j = LibLegSum.indK (toSemi K) (decide (j = md (n' + 1) (i + k)))
  | 0, i, j, hi => by
    show LibLegSum.indK (toSemi K) (decide (i = j)) = LibLegSum.indK (toSemi K) (decide (j = md (n' + 1) i))
    rw [md_of_lt (pos n') hi]
    cases Nat.decEq i j with
    | isTrue e => subst e; rw [decide_eq_true rfl]
    | isFalse e => rw [decide_eq_false e, decide_eq_false (fun h => e h.symm)]
  | k + 1, i, j, hi => by
    show sum (toSemi K) (fun l => K.mul (LibMat.mpow (toSemi K) (n' + 1) (Cn K (n' + 1)) k i l) (Cn K (n' + 1) l j)) (rng (n' + 1)) = _
    rw [sum_ext (toSemi K) _ (fun l => K.mul (LibLegSum.indK (toSemi K) (decide (l = md (n' + 1) (i + k)))) (Cn K (n' + 1) l j))
      (fun l => by rw [Cpow n' k i l hi]) _, sum_pick K _ _ (n' + 1) (md_lt (pos n') _)]
    show LibLegSum.indK (toSemi K) (decide (j = nxt (n' + 1) (md (n' + 1) (i + k)))) = _
    rw [nxt_md n' _ (md_lt (pos n') _), md_add_l (pos n')]; rfl

/-- **0 < k < n ⇒ tr C_n^k = 0.** -/
theorem tr_C_mid (n' k : Nat) (hk0 : 0 < k) (hk : k < n' + 1) :
    LibMat.trace (toSemi K) (n' + 1) (LibMat.mpow (toSemi K) (n' + 1) (Cn K (n' + 1)) k) = K.zero := by
  refine (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun i hi => ?_)).trans (sum_zero (toSemi K) _)
  have hi' := LibBinom.mem_rng hi
  show LibMat.mpow (toSemi K) (n' + 1) (Cn K (n' + 1)) k i i = K.zero
  rw [Cpow K n' k i i hi', decide_eq_false]; rfl
  intro e
  have hs := spec (n' + 1) (i + k)
  rw [← e] at hs
  have hk' : k = (n' + 1) * dv (n' + 1) (i + k) := LibDsumDk.add_cancel_l i _ _ (by rw [Nat.add_comm i ((n' + 1) * _)]; exact hs)
  cases h : dv (n' + 1) (i + k) with
  | zero => rw [h, Nat.mul_zero] at hk'; rw [hk'] at hk0; exact Nat.lt_irrefl 0 hk0
  | succ q => rw [h] at hk'; rw [hk'] at hk; exact Nat.not_lt_of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos q)) hk

theorem sum_one : ∀ N, sum (toSemi K) (fun _ => K.one) (rng N) = castN K N
  | 0 => rfl
  | N + 1 => by
    rw [sum_rng_succ, sum_one N]
    show K.add (castN K N) K.one = K.add K.one (castN K N); generalize castN K N = c; lib_ring

/-- **tr C_n^n = n.** -/
theorem tr_C_n (n' : Nat) :
    LibMat.trace (toSemi K) (n' + 1) (LibMat.mpow (toSemi K) (n' + 1) (Cn K (n' + 1)) (n' + 1)) = castN K (n' + 1) := by
  refine (sum_ext_mem (toSemi K) _ (fun _ => K.one) _ (fun i hi => ?_)).trans (sum_one K _)
  have hi' := LibBinom.mem_rng hi
  show LibMat.mpow (toSemi K) (n' + 1) (Cn K (n' + 1)) (n' + 1) i i = K.one
  rw [Cpow K n' (n' + 1) i i hi']
  have : md (n' + 1) (i + (n' + 1)) = i := by
    have := md_add_mul (pos n') i 1; rw [Nat.mul_one] at this; rw [this, md_of_lt (pos n') hi']
  rw [this, decide_eq_true rfl]; rfl

end LibCircPow

#print axioms LibCircPow.Cpow
#print axioms LibCircPow.tr_C_mid
#print axioms LibCircPow.tr_C_n

#print axioms LibCircPow.nxt_md
#print axioms LibCircPow.nxtk_md
#print axioms LibCircPow.sum_pick
#print axioms LibCircPow.sum_one
