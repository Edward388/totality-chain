/-
  lib/LegNegOne.lean — T46 shared library, cycle 213: first supplementary law — QRChain.legB p (p − 1) = (p ≡ 1 mod 4).

    par_split        par n = false ∧ n even  ∨  par n = true ∧ n odd
    mk_neg_one       mk (p − 1) = −1 in ℤ/p
    legB_neg_one     p = 2m + 3 prime (Prime1) ⇒ QRChain.legB p (p − 1) = !par (m + 1)
    pr1_of_Pr        FTAChain.Pr (k m + 1) ⇒ Prime1 (k m)       (from agent1's Pr form)
  Lean 4 core only, no axioms.
-/
import lib.LegMul
import lib.Wilson
import lib.LegJacobi

namespace LibLegNeg
open LibMod LibEulerCrit LibZp LibLeg LibLegMul

theorem par_split : ∀ n, (QRChain.par n = false ∧ ∃ j, n = 2 * j) ∨ (QRChain.par n = true ∧ ∃ j, n = 2 * j + 1)
  | 0 => Or.inl ⟨rfl, 0, rfl⟩
  | n + 1 => by
    rcases par_split n with ⟨h, j, hj⟩ | ⟨h, j, hj⟩
    · exact Or.inr ⟨by show (!QRChain.par n) = true; rw [h]; rfl, j, by rw [hj]⟩
    · exact Or.inl ⟨by show (!QRChain.par n) = false; rw [h]; rfl, j + 1, by rw [hj]; lib_nat⟩

variable (m : Nat)

theorem mk_neg_one : mk (k m) (k m) = (znR (k m)).neg (znR (k m)).one := by
  apply LibMod.ext
  show md (k m + 1) (k m) = md (k m + 1) (k m * md (k m + 1) 1)
  rw [md_mul_r (pos (k m)), show k m * 1 = k m by lib_nat]

theorem mk_ne : mk (k m) (k m) ≠ (znR (k m)).zero := fun e => by
  have := congrArg Subtype.val e
  have h1 : md (k m + 1) (k m) = k m := md_of_lt (pos (k m)) (Nat.lt_succ_self _)
  have h2 : md (k m + 1) 0 = 0 := md_of_lt (pos (k m)) (pos (k m))
  have : k m = 0 := by rw [← h1, ← h2]; exact this
  exact Nat.noConfusion (show 2 * (m + 1) = 0 from this)

theorem legB_neg_one (hp : Prime1 (k m)) : QRChain.legB (k m + 1) (k m) = !QRChain.par (m + 1) := by
  have hiff := legB_sq_iff m (k m)
  have hc := euler_criterion m hp (mk (k m) (k m)) (mk_ne m)
  rw [mk_neg_one m] at hc
  rcases par_split (m + 1) with ⟨h, j, hj⟩ | ⟨h, j, hj⟩
  · rw [h]
    have e : LibRing.pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (m + 1) = (znR (k m)).one := by
      rw [hj]; exact LibWilson.pw_neg_one_even (znR (k m)) j
    exact hiff.2 (by rw [mk_neg_one m]; exact hc.1 e)
  · rw [h]
    have e : LibRing.pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (m + 1) = (znR (k m)).neg (znR (k m)).one := by
      rw [hj]; exact LibLegJac.pw_neg_one_odd m j
    cases hl : QRChain.legB (k m + 1) (k m)
    · rfl
    · exfalso
      have hs := hiff.1 hl
      rw [mk_neg_one m] at hs
      exact neg_one_ne m (e.symm.trans (hc.2 hs))

theorem pr1_of_Pr (h : FTAChain.Pr (k m + 1)) : Prime1 (k m) := fun d ⟨c, hc⟩ =>
  h.2 d ⟨c, by rw [hc]; lib_nat⟩

end LibLegNeg

#print axioms LibLegNeg.legB_neg_one
#print axioms LibLegNeg.pr1_of_Pr

#print axioms LibLegNeg.par_split
#print axioms LibLegNeg.mk_neg_one
#print axioms LibLegNeg.mk_ne
