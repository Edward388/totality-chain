/-
  lang/Jac5 — T48, cycle 730: **T(c)² on the classes of the Jacobsthal family** (OPEN 256a-split), g a non-square:
    sqrt_chi     χ(a) = 1 ⇒ a = e²
    cls4, clsN   T(e⁴)² = T(1)²;  χ(c) = −1 ⇒ T(c)² = T(g)²            (J1, J4)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Jac4

namespace Jac5

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount ConicSum

variable (m : Nat)

theorem sqrt_chi (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ha : chi m a = 1) : ∃ e, (ring (2 * m + 1 + 1)).mul e e = a := by
  have ha0 : a ≠ (ring (2 * m + 1 + 1)).zero := fun e => by rw [e, chi_zero] at ha; exact Nat.noConfusion (Int.ofNat.inj ha)
  by_cases hp : Frobenius.pw (ring (2 * m + 1 + 1)) a (m + 1) = (ring (2 * m + 1 + 1)).one
  · exact QuadDiagonal.sq_root m hpr a ha0 hp
  · rw [chi_neg_of m a ha0 hp] at ha; exact Int.noConfusion ha

theorem nz_mul (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul a b ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  rcases G4Gen.mul_eq_zero m hpr _ _ e with e1 | e1
  · exact ha e1
  · exact hb e1

theorem sq_T (u t : Int) (hu : u * u = 1) : (u * t) * (u * t) = t * t := by
  rw [show (u * t) * (u * t) = (u * u) * (t * t) by lib_int, hu]; lib_int

theorem chi_unit (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (e : Zp (2 * m + 1 + 1)) (he : e ≠ (ring (2 * m + 1 + 1)).zero) : chi m e * chi m e = 1 := by
  rw [← chi_mul m hpr]; exact QChar.chi_sq m hpr e he

/-- T(e⁴)² = T(1)². -/
theorem cls4 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (e : Zp (2 * m + 1 + 1)) (he : e ≠ (ring (2 * m + 1 + 1)).zero) : Jac1.T m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul e e) ((ring (2 * m + 1 + 1)).mul e e)) * Jac1.T m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul e e) ((ring (2 * m + 1 + 1)).mul e e)) = Jac1.T m (ring (2 * m + 1 + 1)).one * Jac1.T m (ring (2 * m + 1 + 1)).one := by
  have h1 := Jac1.tw_cls m hpr e (ring (2 * m + 1 + 1)).one he
  rw [show (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul e e) ((ring (2 * m + 1 + 1)).mul e e)) = ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul e e) ((ring (2 * m + 1 + 1)).mul e e)) by lib_ring] at h1
  rw [h1]; exact sq_T _ _ (chi_unit m hpr e he)

/-- χ(c) = −1 = χ(g) ⇒ T(c)² = T(g)². -/
theorem clsN (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c g : Zp (2 * m + 1 + 1)) (hc : chi m c = -1) (hg : chi m g = -1) :
    Jac1.T m c * Jac1.T m c = Jac1.T m g * Jac1.T m g := by
  have hc0 : c ≠ (ring (2 * m + 1 + 1)).zero := fun e => by rw [e, chi_zero] at hc; exact Int.noConfusion hc
  have hg0 : g ≠ (ring (2 * m + 1 + 1)).zero := fun e => by rw [e, chi_zero] at hg; exact Int.noConfusion hg
  have hig := CharSumGen.iv_mul (2 * m) hpr g hg0
  have hig0 : (CharSumGen.iv (2 * m) g) ≠ (ring (2 * m + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' (2 * m + 1) (by rw [← hig, e]; lib_ring)
  have hcig : chi m (CharSumGen.iv (2 * m) g) = -1 := by
    have hone : chi m (ring (2 * m + 1 + 1)).one = 1 := by
      have := QChar.chi_sq m hpr (ring (2 * m + 1 + 1)).one (PowerSum.one_ne_zero' (2 * m + 1))
      rwa [show (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).one by lib_ring] at this
    have := congrArg (chi m) hig
    rw [chi_mul m hpr, hg, hone] at this
    rw [show chi m (CharSumGen.iv (2 * m) g) = -1 * (chi m (CharSumGen.iv (2 * m) g) * -1) by lib_int, this]; rfl
  obtain ⟨e, he⟩ := sqrt_chi m hpr ((ring (2 * m + 1 + 1)).mul c (CharSumGen.iv (2 * m) g)) (by rw [chi_mul m hpr, hc, hcig]; rfl)
  have he0 : e ≠ (ring (2 * m + 1 + 1)).zero := fun e0 => nz_mul m hpr _ _ hc0 hig0 (by rw [← he, e0]; lib_ring)
  have hceg : c = (ring (2 * m + 1 + 1)).mul g ((ring (2 * m + 1 + 1)).mul e e) := by
    rw [he, show (ring (2 * m + 1 + 1)).mul g ((ring (2 * m + 1 + 1)).mul c (CharSumGen.iv (2 * m) g)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) g) g) c by lib_ring, hig]; lib_ring
  rcases Euler.euler_pm m hpr e he0 with ep | en
  · -- χ(e) = 1: e = f², c = g f⁴
    obtain ⟨f, hf⟩ := sqrt_chi m hpr e (chi_one_of m e he0 ep)
    have hf0 : f ≠ (ring (2 * m + 1 + 1)).zero := fun f0 => he0 (by rw [← hf, f0]; lib_ring)
    have h1 := Jac1.tw_cls m hpr f g hf0
    rw [show (ring (2 * m + 1 + 1)).mul g ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul f f) ((ring (2 * m + 1 + 1)).mul f f)) = c by rw [hceg, ← hf]] at h1
    rw [h1]; exact sq_T _ _ (chi_unit m hpr f hf0)
  · -- χ(e) = −1: c·g = (ge)², χ(ge) = 1, ge = f², c = f⁴/g
    have hce : chi m e = -1 := chi_neg_of m e he0 (by rw [en]; exact ne_pm m)
    obtain ⟨f, hf⟩ := sqrt_chi m hpr ((ring (2 * m + 1 + 1)).mul g e) (by rw [chi_mul m hpr, hg, hce]; rfl)
    have hf0 : f ≠ (ring (2 * m + 1 + 1)).zero := fun f0 => nz_mul m hpr _ _ hg0 he0 (by rw [← hf, f0]; lib_ring)
    have h1 := Jac1.tw_cls m hpr f (CharSumGen.iv (2 * m) g) hf0
    rw [show (ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) g) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul f f) ((ring (2 * m + 1 + 1)).mul f f)) = c by
      rw [hf, hceg, show (ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) g) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul g e) ((ring (2 * m + 1 + 1)).mul g e)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (CharSumGen.iv (2 * m) g) g) g) ((ring (2 * m + 1 + 1)).mul e e) by lib_ring, hig]; lib_ring] at h1
    rw [h1, sq_T _ _ (chi_unit m hpr f hf0), Jac4.inv_cls m hpr g hg0, sq_T _ _ (chi_unit m hpr g hg0)]

end Jac5

#print axioms Jac5.sqrt_chi
#print axioms Jac5.nz_mul
#print axioms Jac5.sq_T
#print axioms Jac5.chi_unit
#print axioms Jac5.cls4
#print axioms Jac5.clsN
