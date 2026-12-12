/-
  lang/LiftFac — a factorization modulo M lifted to an integer identity (LGL P2d-0, T4, Tr23f-3g, K6a: the start
  of the recursive ℓ-adic factorization). For M = m + 1, a monic candidate g over ℤ/M and a cofactor B with
      h̄ = B (g ++ [1])     in (ℤ/M)[x]     (as lang/IrrModT.fac_of_not gives),
  the integer lifts G1 = ĝ ++ [1], G2 = B̂ (coefficients read as their representatives 0 … m) satisfy
      h = G1 G2 + M e     coefficientwise over ℤ, for some integer list e                     (lift_fac)
  and the same identity in polRing over any zero test on ℤ (lift_fac_mk), the form lang/FacInit starts from.
    liftZ, rho_lift, map_lift, map_lift_one, lift_fac, lift_fac_mk
  Lean 4 core plus lang/CoefIrrRed, lang/FactorRoot, found/Mot59 and lang/HenselDeg; proofs by hand (lib_ring),
  no axioms.
-/
import lang.CoefIrrRed
import lang.FactorRoot
import found.Mot59
import lang.HenselDeg
import lib.RingTac

namespace LiftFac

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (addR negR scal mulR coef_add coef_neg coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_eq)

/-- the representative 0 … m of a residue modulo m + 1, as an integer. -/
def liftZ (m : Nat) (x : ZMod.Zp m) : Int := Int.ofNat x.val

theorem rho_lift (m : Nat) (x : ZMod.Zp m) : (IntRed.rho m).f (liftZ m x) = x := by
  show castN (ZMod.ring m) x.val = x
  exact (IntCast.castN_mk m x.val).trans (ZMod.mk_val m x)

theorem map_lift (m : Nat) : ∀ l : List (ZMod.Zp m), (l.map (liftZ m)).map (IntRed.rho m).f = l
  | [] => rfl
  | x :: l => by
    show (IntRed.rho m).f (liftZ m x) :: (l.map (liftZ m)).map (IntRed.rho m).f = x :: l
    rw [rho_lift m x, map_lift m l]

theorem map_lift_one (m : Nat) : ∀ g : List (ZMod.Zp m),
    (g.map (liftZ m) ++ [intR.one]).map (IntRed.rho m).f = g ++ [(ZMod.ring m).one]
  | [] => by
    show [(IntRed.rho m).f intR.one] = [(ZMod.ring m).one]
    rw [(IntRed.rho m).one]
  | x :: g => by
    show (IntRed.rho m).f (liftZ m x) :: (g.map (liftZ m) ++ [intR.one]).map (IntRed.rho m).f
      = x :: (g ++ [(ZMod.ring m).one])
    rw [rho_lift m x, map_lift_one m g]

/-- **the integer lift of a factorization modulo m + 1.** -/
theorem lift_fac (m : Nat) (h : List Int) (g B : List (ZMod.Zp m))
    (hE : Ext (ZMod.ring m) (h.map (IntRed.rho m).f) (mulR (ZMod.ring m) B (g ++ [(ZMod.ring m).one]))) :
    Exists fun e : List Int => Ext intR h
      (addR intR (mulR intR (g.map (liftZ m) ++ [intR.one]) (B.map (liftZ m))) (scal intR (Int.ofNat (m + 1)) e)) := by
  have hz : ∀ i, (IntRed.rho m).f (coef intR (addR intR h
      (negR intR (mulR intR (g.map (liftZ m) ++ [intR.one]) (B.map (liftZ m))))) i) = (ZMod.ring m).zero := by
    intro i
    have e1 : (IntRed.rho m).f (coef intR h i) = coef (ZMod.ring m) (h.map (IntRed.rho m).f) i :=
      (FactorRoot.coef_mapH intR _ (IntRed.rho m) h i).symm
    have e2 : (IntRed.rho m).f (coef intR (mulR intR (g.map (liftZ m) ++ [intR.one]) (B.map (liftZ m))) i)
        = coef (ZMod.ring m) (mulR (ZMod.ring m) B (g ++ [(ZMod.ring m).one])) i := by
      rw [← FactorRoot.coef_mapH intR _ (IntRed.rho m)]
      have e3 := FactorRoot.map_mulR intR _ (IntRed.rho m) (B.map (liftZ m)) (g.map (liftZ m) ++ [intR.one]) i
      rw [map_lift_one m g, map_lift m B] at e3
      exact e3.trans (Found.Mot59.mul_comm' (ZMod.ring m) (g ++ [(ZMod.ring m).one]) B i)
    show (IntRed.rho m).f (coef intR (addR intR h
      (negR intR (mulR intR (g.map (liftZ m) ++ [intR.one]) (B.map (liftZ m))))) i) = (ZMod.ring m).zero
    rw [coef_add, coef_neg, (IntRed.rho m).add, (IntRed.rho m).neg, e1, e2, hE i]
    exact (ZMod.ring m).add_neg _
  obtain ⟨e, he⟩ := IntRed.red_list m _ hz
  refine ⟨e, fun i => ?_⟩
  have hi := he i
  rw [coef_add, coef_neg] at hi
  rw [coef_add, ← hi]
  lib_ring

/-- **the same identity in polRing over a zero test on ℤ.** -/
theorem lift_fac_mk (Z : ZTest intR) (m : Nat) (h : List Int) (g B : List (ZMod.Zp m))
    (hE : Ext (ZMod.ring m) (h.map (IntRed.rho m).f) (mulR (ZMod.ring m) B (g ++ [(ZMod.ring m).one]))) :
    Exists fun e : List Int => mk intR Z h = (polRing intR Z).add
      ((polRing intR Z).mul (mk intR Z (g.map (liftZ m) ++ [intR.one])) (mk intR Z (B.map (liftZ m))))
      ((polRing intR Z).mul (mk intR Z [Int.ofNat (m + 1)]) (mk intR Z e)) := by
  obtain ⟨e, he⟩ := lift_fac m h g B hE
  refine ⟨e, ?_⟩
  rw [mk_eq intR Z _ _ he, HenselDeg.mk_add, HenselDeg.mk_mul, HenselDeg.mk_scal]

end LiftFac

#print axioms LiftFac.liftZ
#print axioms LiftFac.rho_lift
#print axioms LiftFac.map_lift
#print axioms LiftFac.map_lift_one
#print axioms LiftFac.lift_fac
#print axioms LiftFac.lift_fac_mk
