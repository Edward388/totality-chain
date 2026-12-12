/-
  lang/HenselInt — a simple root modulo (ℓ, h) of an integer polynomial, from integer congruences
  (LGL P2d-0, T4, Tr23b-iii, first part). If P ≡ h q (mod ℓ) and A P + C P' ≡ 1 (mod ℓ) coefficientwise, then
  y is a simple root of P in ℤ[y]/(ℓ, h), and Newton's sequence gives AlgClos.RootSeq ℓ P h:
      P ≡ h q,  A P + C P' ≡ 1  (mod ℓ)   ⇒   ∃ r, RootSeq ℓ P h r.                                   (rootSeq_int)
    cstH        the constants ℤ → ℤ[y] as a ring map
    ev_lift     P(y) = P in ℤ[y]
    deriv_lift  (P as a polynomial over ℤ[y])' = P' with the constants lifted
    mod_list    ∀ i, m | cf d i  ⇒  d = m c for an integer list c
    nz_mod      PEqMod m p q ⇒ nz p = nz q + m x in ℤ[y]
    rootSeq_int
  Lean 4 core plus lang/HenselTower, lang/SepUnit, lang/CycSqf, lang/FpPoly; proofs by hand (lib_ring, lib_int),
  no axioms.
-/
import lang.HenselTower
import lang.SepUnit
import lang.CycSqf
import lang.FpPoly

namespace HenselInt

open NumField ZPDeg ZPRed ZPRing CycAut PDiv GalRepW AlgClos LibPoly HenselPoly HenselTower
open LibInt (intR)

/-- the constants ℤ → ℤ[y] as a ring map. -/
def cstH : Found.Mot55.RHom intR polyR where
  f := cst
  add a b := FpPoly.cst_addF a b
  mul a b := cst_mul a b
  neg a := cst_neg a
  zero := rfl
  one := rfl

/-- **P(y) = P** in ℤ[y]. -/
theorem ev_lift : ∀ g : ZP, ev polyR (liftP g) Y = nz g
  | [] => rfl
  | c :: g => by
    show polyR.add (cst c) (polyR.mul Y (ev polyR (liftP g) Y)) = nz (c :: g)
    rw [ev_lift g, CycSqf.nz_cons]

/-- the derivative of the lifted polynomial is the lifted derivative. -/
theorem deriv_lift (g : ZP) : derivP polyR (liftP g) = liftP (derivP intR g) :=
  SepUnit.derivP_map intR polyR cstH g

/-- a list whose coefficients are all divisible by m is m times an integer list. -/
theorem mod_list (m : Int) : ∀ d : ZP, (∀ i, Exists fun k : Int => cf d i = m * k) →
    Exists fun c : ZP => PEq d (scZ m c)
  | [], _ => Exists.intro [] (fun i => by
      show cf [] i = cf (scZ m []) i
      rw [cf_scZ]
      show (0 : Int) = m * 0
      lib_int)
  | a :: d, hd =>
    match hd 0, mod_list m d (fun i => hd (i + 1)) with
    | ⟨k, hk⟩, ⟨c, hc⟩ => Exists.intro (k :: c) (fun i => by
        rw [cf_scZ]
        cases i with
        | zero => exact hk
        | succ i =>
          show cf d i = m * cf c i
          rw [hc i, cf_scZ])

/-- **PEqMod m p q gives nz p = nz q + m x in ℤ[y].** -/
theorem nz_mod (m : Int) (p q : ZP) (h : PEqMod m p q) :
    Exists fun x : T => nz p = polyR.add (nz q) (polyR.mul (cst m) x) := by
  have hd : ∀ i, Exists fun k : Int => cf (addZ p (negZ q)) i = m * k := fun i =>
    match h i with
    | ⟨k, hk⟩ => Exists.intro k (by rw [cf_addZ, cf_negZ]; exact (by lib_int : cf p i + -cf q i = cf p i - cf q i).trans hk)
  obtain ⟨c, hc⟩ := mod_list m _ hd
  refine Exists.intro (nz c) ?_
  have e : nz (addZ p (negZ q)) = nz (scZ m c) := nz_peq _ _ hc
  rw [nz_add, nz_neg, nz_sc] at e
  have e2 : nz p = polyR.add (polyR.add (nz p) (polyR.neg (nz q))) (nz q) := by lib_ring
  rw [e2, e]
  lib_ring

/-- **simple root modulo (ℓ, h) from integer congruences ⇒ a root sequence.** -/
theorem rootSeq_int (ℓ : Nat) (P h q A C : ZP)
    (hq : PEqMod (Int.ofNat ℓ) P (mulZ h q))
    (hb : PEqMod (Int.ofNat ℓ) (addZ (mulZ A P) (mulZ C (derivP intR P))) [1]) :
    Exists fun r : Nat → ZP => RootSeq ℓ P h r := by
  obtain ⟨x, hx⟩ := nz_mod _ _ _ hq
  obtain ⟨z, hz⟩ := nz_mod _ _ _ hb
  rw [nz_mul] at hx
  rw [nz_add, nz_mul, nz_mul] at hz
  have h0 : ev polyR (liftP P) Y = polyR.add (polyR.mul (cst (Int.ofNat ℓ)) x) (polyR.mul (nz h) (nz q)) := by
    rw [ev_lift, hx]
    lib_ring
  have hu0 : polyR.mul (ev polyR (derivP polyR (liftP P)) Y) (nz C)
      = polyR.add polyR.one (polyR.add (polyR.mul (cst (Int.ofNat ℓ))
          (polyR.add z (polyR.neg (polyR.mul (nz A) x))))
        (polyR.mul (nz h) (polyR.neg (polyR.mul (nz A) (nz q))))) := by
    rw [deriv_lift, ev_lift]
    have e1 : polyR.mul (nz (derivP intR P)) (nz C)
        = polyR.add (polyR.add (polyR.mul (nz A) (nz P)) (polyR.mul (nz C) (nz (derivP intR P))))
          (polyR.neg (polyR.mul (nz A) (nz P))) := by lib_ring
    have e1' : nz [1] = polyR.one := rfl
    rw [e1, hz, hx, e1']
    lib_ring
  exact Exists.intro _ (rootSeq_hensel ℓ P h Y (nz C) x (nz q) _ _ h0 hu0)

end HenselInt

#print axioms HenselInt.cstH
#print axioms HenselInt.ev_lift
#print axioms HenselInt.deriv_lift
#print axioms HenselInt.mod_list
#print axioms HenselInt.nz_mod
#print axioms HenselInt.rootSeq_int
