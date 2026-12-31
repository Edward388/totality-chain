/-
  lib/PowerMeanGen.lean — T46 shared library (G1065): the power-mean inequality of every degree.

    ps_nonneg     all x ≥ 0 ⇒ 0 ≤ Σ x^a
    pm_gen        all x ≥ 0 ⇒ (Σ x)^{k+1} ≤ n^k Σ x^{k+1}      (every k; induction on ChebPow.cheb_pow with a = 1)
  Ordered commutative ring (YMChain.ORing). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebPow

namespace LibPowerMeanGen
open DetChain LibRing YMChain LibPascalLC LibChebPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem ps_nonneg (a : Nat) : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (ps K a l)
  | [], _ => O.le_refl _
  | x :: l, h => nn_add0 K O (pw_nonneg K O x (h x (List.Mem.head _)) a) (ps_nonneg a l (fun z hz => h z (List.Mem.tail _ hz)))

/-- **Power mean of every degree**: (Σ x)^{k+1} ≤ n^k Σ x^{k+1} for nonnegative entries. -/
theorem pm_gen (l : List R) (h : ∀ y, y ∈ l → O.le K.zero y) : ∀ k,
    O.le (pw K (ps K 1 l) (k + 1)) (K.mul (pw K (castN K l.length) k) (ps K (k + 1) l))
  | 0 => by show O.le (K.mul K.one (ps K 1 l)) (K.mul K.one (ps K 1 l)); exact O.le_refl _
  | k + 1 => by
    have ih := pm_gen l h k
    have s0 := ps_nonneg K O 1 l h
    have a := O.mul_le_mul_right _ _ _ ih s0
    have c := O.mul_le_mul_right _ _ _ (cheb_pow K O 1 (k + 1) l h) (pw_nonneg K O _ (LibLCHeat.castN_nonneg K O l.length) k)
    have a' : O.le (pw K (ps K 1 l) (k + 1 + 1)) (K.mul (pw K (castN K l.length) k) (K.mul (ps K 1 l) (ps K (k + 1) l))) := by
      show O.le (K.mul (pw K (ps K 1 l) (k + 1)) (ps K 1 l)) _
      exact congr_le K O rfl (by lib_ring) a
    have c' : O.le (K.mul (pw K (castN K l.length) k) (K.mul (ps K 1 l) (ps K (k + 1) l)))
        (K.mul (pw K (castN K l.length) (k + 1)) (ps K (k + 1 + 1) l)) := by
      rw [show 1 + (k + 1) = k + 1 + 1 by rw [Nat.add_comm]] at c
      show O.le _ (K.mul (K.mul (pw K (castN K l.length) k) (castN K l.length)) (ps K (k + 1 + 1) l))
      exact congr_le K O (by lib_ring) (by lib_ring) c
    exact O.le_trans _ _ _ a' c'

end LibPowerMeanGen

#print axioms LibPowerMeanGen.pm_gen

#print axioms LibPowerMeanGen.ps_nonneg
