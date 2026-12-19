/-
  lang/DetPEval — evaluating integer polynomials in any commutative ring (LGL P2d-0, K7c, MG9d-3c-3h: the bridge
  from GalRep.detP over ℤ[x] to the column determinant DetN.det over a ring Q, for Cayley–Hamilton in a layer).
  For a ring map φ : ℤ → K and x ∈ K, evR p = Σ φ(p_i) x^i (LibPoly.ev on p.map φ). It is additive, scalar and
  multiplicative on addZ, scZ, mulZ (evR_addZ, evR_scZ, evR_mulZ), it only sees the coefficients (evR_cf, so
  coefficientwise equal polynomials, congruent modulo 0, have the same value: evR_pm0), and it turns the Laplace
  sign of GalRep.lapSum into the sign of DetN.lapS (evR_sg: evR (s_j p) = DetN.sgn j (evR p), by
  lang/ModTwo.sg_succ).
    evR, eq_of_pm0, evR_addZ, evR_scZ, evR_mulZ, evR_zero, evR_cf, evR_pm0, evR_sg
  Lean 4 core plus lang/ModTwo, found/Mot55, DetNChain, lib/Poly; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.ModTwo
import found.Mot55
import DetNChain
import lib.Poly
import lib.IntRing
import lib.RingTac

namespace DetPEval

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot55 (RHom)
open NumField (ZP cf PEqMod addZ scZ mulZ)

theorem eq_of_pm0 (a b k : Int) (e : a - b = 0 * k) : a = b := by
  have e2 : a = b + (a - b) := by lib_int
  rw [e2, e]
  lib_int

section
variable {R : Type} (K : CRing R) (φ : RHom intR K) (x : R)

/-- **the value Σ φ(p_i) x^i.** -/
def evR (p : ZP) : R := ev K (p.map φ.f) x

theorem evR_addZ : ∀ p q : ZP, evR K φ x (addZ p q) = K.add (evR K φ x p) (evR K φ x q)
  | [], q => (K.zero_add _).symm
  | a :: p, [] => by
    show evR K φ x (a :: p) = K.add (evR K φ x (a :: p)) K.zero
    lib_ring
  | a :: p, b :: q => by
    show K.add (φ.f (a + b)) (K.mul x (evR K φ x (addZ p q)))
      = K.add (K.add (φ.f a) (K.mul x (evR K φ x p))) (K.add (φ.f b) (K.mul x (evR K φ x q)))
    rw [evR_addZ p q, show φ.f (a + b) = K.add (φ.f a) (φ.f b) from φ.add a b]
    lib_ring

theorem evR_scZ (c : Int) : ∀ p : ZP, evR K φ x (scZ c p) = K.mul (φ.f c) (evR K φ x p)
  | [] => by
    show K.zero = K.mul (φ.f c) K.zero
    lib_ring
  | a :: p => by
    show K.add (φ.f (c * a)) (K.mul x (evR K φ x (scZ c p)))
      = K.mul (φ.f c) (K.add (φ.f a) (K.mul x (evR K φ x p)))
    rw [evR_scZ c p, show φ.f (c * a) = K.mul (φ.f c) (φ.f a) from φ.mul c a]
    lib_ring

theorem evR_mulZ (q : ZP) : ∀ p : ZP, evR K φ x (mulZ p q) = K.mul (evR K φ x p) (evR K φ x q)
  | [] => by
    show K.zero = K.mul K.zero (evR K φ x q)
    lib_ring
  | a :: p => by
    show evR K φ x (addZ (scZ a q) (0 :: mulZ p q)) = K.mul (K.add (φ.f a) (K.mul x (evR K φ x p))) (evR K φ x q)
    rw [evR_addZ, evR_scZ]
    show K.add (K.mul (φ.f a) (evR K φ x q)) (K.add (φ.f 0) (K.mul x (evR K φ x (mulZ p q)))) = _
    rw [evR_mulZ q p, show φ.f 0 = K.zero from φ.zero]
    lib_ring

theorem evR_zero : ∀ q : ZP, (∀ i, cf [] i = cf q i) → evR K φ x [] = evR K φ x q
  | [], _ => rfl
  | b :: q, h => by
    have hb : b = 0 := (h 0).symm
    have hq : evR K φ x [] = evR K φ x q := evR_zero q (fun i => h (i + 1))
    show K.zero = K.add (φ.f b) (K.mul x (evR K φ x q))
    rw [← hq, hb, show φ.f 0 = K.zero from φ.zero]
    show K.zero = K.add K.zero (K.mul x K.zero)
    lib_ring

/-- **the value only sees the coefficients.** -/
theorem evR_cf : ∀ p q : ZP, (∀ i, cf p i = cf q i) → evR K φ x p = evR K φ x q
  | [], q, h => evR_zero K φ x q h
  | a :: p, [], h => (evR_zero K φ x (a :: p) (fun i => (h i).symm)).symm
  | a :: p, b :: q, h => by
    have ha : a = b := h 0
    show K.add (φ.f a) (K.mul x (evR K φ x p)) = K.add (φ.f b) (K.mul x (evR K φ x q))
    rw [ha, evR_cf p q (fun i => h (i + 1))]

/-- **polynomials congruent modulo 0 have the same value.** -/
theorem evR_pm0 (p q : ZP) (h : PEqMod 0 p q) : evR K φ x p = evR K φ x q :=
  evR_cf K φ x p q (fun i => match h i with
    | ⟨k, e⟩ => eq_of_pm0 _ _ k e)

/-- **the Laplace sign of GalRep.lapSum becomes the sign of DetN.lapS.** -/
theorem evR_sg : ∀ (j : Nat) (p : ZP),
    evR K φ x (scZ (if j % 2 == 0 then 1 else -1) p) = DetN.sgn K j (evR K φ x p)
  | 0, p => by
    rw [evR_scZ]
    show K.mul (φ.f 1) (evR K φ x p) = evR K φ x p
    rw [show φ.f 1 = K.one from φ.one]
    exact K.one_mul _
  | j + 1, p => by
    have ih := evR_sg j p
    rw [evR_scZ] at ih
    rw [evR_scZ, ModTwo.sg_succ j]
    show K.mul (φ.f (intR.neg (if j % 2 == 0 then 1 else -1))) (evR K φ x p) = K.neg (DetN.sgn K j (evR K φ x p))
    rw [φ.neg, ← ih]
    lib_ring

end

end DetPEval

#print axioms DetPEval.eq_of_pm0
#print axioms DetPEval.evR
#print axioms DetPEval.evR_addZ
#print axioms DetPEval.evR_scZ
#print axioms DetPEval.evR_mulZ
#print axioms DetPEval.evR_zero
#print axioms DetPEval.evR_cf
#print axioms DetPEval.evR_pm0
#print axioms DetPEval.evR_sg
