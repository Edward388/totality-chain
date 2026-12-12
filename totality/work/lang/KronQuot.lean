/-
  lang/KronQuot — the quotient of a monic integer polynomial by a monic factor is monic, and degrees add
  (Kronecker's factorisation over ℤ, TowerExists step T4, number-field route, step K6d-1). If q·G = f with f, G monic,
  q is not the zero list (else q·G = 0), so q has a top nonzero coefficient c at e = degZ q; the product has top
  coefficient c at degZ G + e, which must be the top coefficient 1 of f at degZ f.
    top_nz          trimZ q = a :: t ⇒ VanAbove q t.length ∧ cf q t.length ≠ 0
    mul_one_i       c · 1 = c
    quot_monic      q·G = f (PEq), f and G monic ⇒ Monic q ∧ degZ G + degZ q = degZ f
  Lean 4 core plus lang/CompY1; proofs by hand, no axioms.
-/
import lang.CompY1

namespace KronQuot

open NumField (ZP cf PEq mulZ Monic degZ trimZ)
open ZPDeg (VanAbove cf_nil top_mul mul_zero_left)
open ZPDeg2 (tri cf_len cf_last cf_trim last_trim zero_ne_one' monic_top deg_of_top)

/-- a nonzero trimmed list: q vanishes above t.length and its coefficient there is not 0. -/
theorem top_nz (q : ZP) (a : Int) (t : ZP) (ht : trimZ q = a :: t) : VanAbove q t.length ∧ cf q t.length ≠ 0 :=
  ⟨fun i => by
    rw [← cf_trim q, ht]
    exact cf_len (a :: t) i,
   fun z => by
    have e := cf_trim q t.length
    rw [ht, cf_last] at e
    exact last_trim q a t ht (e.trans z)⟩

theorem mul_one_i (c : Int) : c * 1 = c := by lib_int

/-- **the quotient of monic by monic is monic, and degrees add**. -/
theorem quot_monic (f q G : ZP) (hf : Monic f) (hG : Monic G) (e : PEq (mulZ q G) f) :
    Monic q ∧ degZ G + degZ q = degZ f := by
  have tf := monic_top f hf
  have tG := monic_top G hG
  cases ht : trimZ q with
  | nil =>
    have z : ∀ i, cf q i = 0 := fun i => by
      rw [← cf_trim q, ht]
      exact cf_nil i
    have z2 := mul_zero_left G q z (degZ f)
    rw [e (degZ f), tf.2] at z2
    exact absurd z2.symm zero_ne_one'
  | cons a t =>
    have tq := top_nz q a t ht
    have tm := top_mul G (degZ G) tG.1 q t.length tq.1
    rw [tG.2, mul_one_i] at tm
    match tri (degZ G + t.length) (degZ f) with
    | Or.inl h =>
      have c1 : cf q t.length = 1 := by
        rw [← tm.2, h, e (degZ f), tf.2]
      have dq : degZ q = t.length := deg_of_top q t.length tq.1 tq.2
      refine ⟨CompY1.monic_of_top q t.length tq.1 c1, ?_⟩
      rw [dq]
      exact h
    | Or.inr (Or.inl ⟨k, h⟩) =>
      have z := tm.1 k
      rw [← h, e (degZ f), tf.2] at z
      exact absurd z.symm zero_ne_one'
    | Or.inr (Or.inr ⟨k, h⟩) =>
      have z := tf.1 k
      rw [← h, ← e (degZ G + t.length), tm.2] at z
      exact absurd z tq.2

end KronQuot

#print axioms KronQuot.top_nz
#print axioms KronQuot.mul_one_i
#print axioms KronQuot.quot_monic
