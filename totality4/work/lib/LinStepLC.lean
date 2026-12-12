/-
  lib/LinStepLC.lean — T46 shared library (G1019–G1020): multiplication by α + β t.

  Ordered commutative ring (YMChain.ORing), α > 0, β ≥ 0:
    ls             ls 0 = α a_0, ls (k+1) = α a_{k+1} + β a_k
    ls_tp2         a ≥ 0 log-concave ⇒ a_{k+1} ls_k ≤ a_k ls_{k+1}        (a, (α+βt)a is a TP2 pair)
    ls_pos_lc      a positive log-concave ⇒ (α+βt)a positive log-concave
  Generalises LibPascalLC (α = β = 1). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PascalLC
import lib.LCProd

namespace LibLinStepLC
open DetChain LibRing YMChain LibPascalLC LibLCMore LibLCProd

variable {R : Type} (K : CRing R) (O : ORing K)

def ls (α β : R) (a : Nat → R) : Nat → R
  | 0 => K.mul α (a 0)
  | k + 1 => K.add (K.mul α (a (k + 1))) (K.mul β (a k))

theorem ls_tp2 (α β : R) (hb : O.le K.zero β) (a : Nat → R) (ha : ∀ k, O.le K.zero (a k))
    (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    ∀ k, O.le (K.mul (a (k + 1)) (ls K α β a k)) (K.mul (a k) (ls K α β a (k + 1)))
  | 0 => by
    have h := O.add_le_add _ _ _ _ (O.le_refl (K.mul α (K.mul (a 0) (a 1))))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (ha 0) (ha 0)) hb)
    exact congr_le K O
      (by show K.add (K.mul α (K.mul (a 0) (a 1))) K.zero = K.mul (a 1) (K.mul α (a 0)); lib_ring)
      (by show K.add (K.mul α (K.mul (a 0) (a 1))) (K.mul (K.mul (a 0) (a 0)) β)
            = K.mul (a 0) (K.add (K.mul α (a 1)) (K.mul β (a 0))); lib_ring) h
  | k + 1 => by
    have h := O.add_le_add _ _ _ _ (O.le_refl (K.mul α (K.mul (a (k + 1)) (a (k + 2)))))
      (O.mul_le_mul_right _ _ _ (hla k) hb)
    exact congr_le K O
      (by show K.add (K.mul α (K.mul (a (k + 1)) (a (k + 2)))) (K.mul (K.mul (a k) (a (k + 2))) β)
            = K.mul (a (k + 2)) (K.add (K.mul α (a (k + 1))) (K.mul β (a k))); lib_ring)
      (by show K.add (K.mul α (K.mul (a (k + 1)) (a (k + 2)))) (K.mul (K.mul (a (k + 1)) (a (k + 1))) β)
            = K.mul (a (k + 1)) (K.add (K.mul α (a (k + 2))) (K.mul β (a (k + 1)))); lib_ring) h

/-- **Multiplication by α + β t (α > 0, β ≥ 0) preserves positive log-concave sequences.** -/
theorem ls_pos_lc (α β : R) (hα : Pos K O α) (hb : O.le K.zero β) (a : Nat → R) (hpos : ∀ n, Pos K O (a n))
    (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    (∀ k, Pos K O (ls K α β a k)) ∧
      ∀ k, O.le (K.mul (ls K α β a k) (ls K α β a (k + 2))) (K.mul (ls K α β a (k + 1)) (ls K α β a (k + 1))) := by
  have aa := O.mul_nonneg _ _ hα.1 hα.1
  have ab := O.mul_nonneg _ _ hα.1 hb
  have bb := O.mul_nonneg _ _ hb hb
  refine ⟨fun k => ?_, fun k => ?_⟩
  · cases k with
    | zero => exact ⟨O.mul_nonneg _ _ hα.1 (hpos 0).1, mul_ne_zero_nn K O _ _ hα.1 hα.2 (hpos 0).2⟩
    | succ k =>
      exact ⟨congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl
          (O.add_le_add _ _ _ _ (O.mul_nonneg _ _ hα.1 (hpos (k + 1)).1) (O.mul_nonneg _ _ hb (hpos k).1)),
        add_ne_zero_nn K O _ _ (O.mul_nonneg _ _ hα.1 (hpos (k + 1)).1) (O.mul_nonneg _ _ hb (hpos k).1)
          (mul_ne_zero_nn K O _ _ hα.1 hα.2 (hpos (k + 1)).2)⟩
  · cases k with
    | zero =>
      have t1 := O.mul_le_mul_right _ _ _ (hla 0) aa
      have n1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (hpos 0).1 (hpos 1).1) ab
      have n2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (hpos 0).1 (hpos 0).1) bb
      have t2 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ n1 n2)
        (O.le_refl (K.mul (K.mul (a 0) (a 1)) (K.mul α β)))
      have h := O.add_le_add _ _ _ _ t1 t2
      exact congr_le K O
        (by show K.add (K.mul (K.mul (a 0) (a 2)) (K.mul α α)) (K.add (K.add K.zero K.zero) (K.mul (K.mul (a 0) (a 1)) (K.mul α β)))
              = K.mul (K.mul α (a 0)) (K.add (K.mul α (a 2)) (K.mul β (a 1))); lib_ring)
        (by show K.add (K.mul (K.mul (a 1) (a 1)) (K.mul α α))
                (K.add (K.add (K.mul (K.mul (a 0) (a 1)) (K.mul α β)) (K.mul (K.mul (a 0) (a 0)) (K.mul β β)))
                  (K.mul (K.mul (a 0) (a 1)) (K.mul α β)))
              = K.mul (K.add (K.mul α (a 1)) (K.mul β (a 0))) (K.add (K.mul α (a 1)) (K.mul β (a 0))); lib_ring) h
    | succ k =>
      have r := lc_ratio K O a hpos hla k (k + 2) (Nat.le_add_right k 2)
      have t1 := O.mul_le_mul_right _ _ _ (hla (k + 1)) aa
      have t2 := O.mul_le_mul_right _ _ _ (hla k) bb
      have t3 := O.mul_le_mul_right _ _ _ r ab
      have t4 := O.le_refl (K.mul (K.mul (a (k + 1)) (a (k + 2))) (K.mul α β))
      have h := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ t1 t2) (O.add_le_add _ _ _ _ t3 t4)
      exact congr_le K O
        (by show K.add (K.add (K.mul (K.mul (a (k + 1)) (a (k + 3))) (K.mul α α)) (K.mul (K.mul (a k) (a (k + 2))) (K.mul β β)))
                (K.add (K.mul (K.mul (a k) (a (k + 3))) (K.mul α β)) (K.mul (K.mul (a (k + 1)) (a (k + 2))) (K.mul α β)))
              = K.mul (K.add (K.mul α (a (k + 1))) (K.mul β (a k))) (K.add (K.mul α (a (k + 3))) (K.mul β (a (k + 2)))); lib_ring)
        (by show K.add (K.add (K.mul (K.mul (a (k + 2)) (a (k + 2))) (K.mul α α)) (K.mul (K.mul (a (k + 1)) (a (k + 1))) (K.mul β β)))
                (K.add (K.mul (K.mul (a (k + 1)) (a (k + 2))) (K.mul α β)) (K.mul (K.mul (a (k + 1)) (a (k + 2))) (K.mul α β)))
              = K.mul (K.add (K.mul α (a (k + 2))) (K.mul β (a (k + 1)))) (K.add (K.mul α (a (k + 2))) (K.mul β (a (k + 1)))); lib_ring) h

end LibLinStepLC

#print axioms LibLinStepLC.ls_tp2
#print axioms LibLinStepLC.ls_pos_lc
