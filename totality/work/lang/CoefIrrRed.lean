/-
  lang/CoefIrrRed — irreducible modulo ℓ gives the level condition CoefIrr (LGL P2d-0, T4, Tr23b: the unramified
  ℓ-adic layer). For a prime ℓ = j + 2 and a monic integer polynomial h of degree ≥ 1 whose reduction
  h̄ ∈ (ℤ/ℓ)[x] is irreducible, h satisfies GalRepW.CoefIrr ℓ h with N = 0:
      a, b monic,  a b ≡ h (mod ℓ)  ⇒  deg a = 0 or deg b = 0.                                    (coefIrr_red)
  Reducing a b ≡ h coefficientwise (IntRed.red_mul) gives h̄ = ā b̄ in (ℤ/ℓ)[x]; one factor is a unit, and a monic
  polynomial of positive degree is not a unit (NormCoprime.monic_not_unit), so its degree is 0.
    red_eq, red_fac, deg0_of_unit, coefIrr_red
  Lean 4 core plus lang/FinFac and lang/GalRepW; proofs by hand (lib_ring), no axioms.
-/
import lang.FinFac
import lang.GalRepW

namespace CoefIrrRed

open DetChain
open LibInt (intR)
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot58 (mulR)
open Found.Mot60 (PolT mk polRing mk_eq ext_mk)
open HenselDeg (mk_mul)
open MonicD (MonicD)
open NumField (ZP Monic degZ mulZ PEqMod)

/-- a ≡ b (mod p), p = j + 2, reduce to the same element of ℤ/p. -/
theorem red_eq (j : Nat) (x y k : Int) (hk : x - y = Int.ofNat (j + 1 + 1) * k) :
    (IntRed.rho (j + 1)).f x = (IntRed.rho (j + 1)).f y := by
  have e1 : (IntRed.rho (j + 1)).f (intR.add x (intR.neg y)) = (ZMod.ring (j + 1)).zero := by
    show (IntRed.rho (j + 1)).f (x - y) = _
    rw [hk]
    exact IntRed.red_mul (j + 1) k
  rw [(IntRed.rho (j + 1)).add, (IntRed.rho (j + 1)).neg] at e1
  have e2 : (IntRed.rho (j + 1)).f x = (ZMod.ring (j + 1)).add ((ZMod.ring (j + 1)).add ((IntRed.rho (j + 1)).f x)
      ((ZMod.ring (j + 1)).neg ((IntRed.rho (j + 1)).f y))) ((IntRed.rho (j + 1)).f y) := by lib_ring
  rw [e2, e1]
  lib_ring

/-- **a b ≡ h (mod p) gives h̄ = ā b̄ in (ℤ/p)[x].** -/
theorem red_fac (j : Nat) (a b h : ZP)
    (hpe : PEqMod (Int.ofNat (j + 1 + 1)) (mulZ a b) h) :
    mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h.map (IntRed.rho (j + 1)).f)
      = (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul
        (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (a.map (IntRed.rho (j + 1)).f))
        (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (b.map (IntRed.rho (j + 1)).f)) := by
  have hred : ∀ i, (IntRed.rho (j + 1)).f (coef intR (mulR intR a b) i) = (IntRed.rho (j + 1)).f (coef intR h i) :=
    fun i => by
      obtain ⟨k, hk⟩ := hpe i
      rw [KronMap.cf_eq, KronMap.cf_eq, KronMap.mulZ_eq] at hk
      exact red_eq j _ _ k hk
  have hext : Ext (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) (a.map (IntRed.rho (j + 1)).f)
      (b.map (IntRed.rho (j + 1)).f)) (h.map (IntRed.rho (j + 1)).f) := fun i =>
    (FactorRoot.map_mulR intR _ (IntRed.rho (j + 1)) b a i).symm.trans
      ((FactorRoot.coef_mapH intR _ (IntRed.rho (j + 1)) (mulR intR a b) i).trans
        ((hred i).trans (FactorRoot.coef_mapH intR _ (IntRed.rho (j + 1)) h i).symm))
  exact (mk_eq _ _ _ _ (ext_symm _ _ _ hext)).trans (mk_mul _ _ _ _)

/-- a monic integer polynomial whose reduction is a unit has degree 0. -/
theorem deg0_of_unit (j : Nat) (a : ZP) (ha : Monic a)
    (hu : LibIrrDomain.Unit' (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)))
      (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (a.map (IntRed.rho (j + 1)).f))) : degZ a = 0 := by
  obtain ⟨w, hw⟩ := hu
  have hma := ZIrrFac.monicD_of a ha
  cases hda : degZ a with
  | zero => rfl
  | succ d =>
    exfalso
    rw [hda] at hma
    exact NormCoprime.monic_not_unit (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (GaussDesc.red_pnz j) _ w d
      (MonicD.monic_ext _ _ _ (d + 1) (ext_symm _ _ _ (ext_mk _ _ _))
        (CompMonic.map_monic intR _ (IntRed.rho (j + 1)) a (d + 1) hma)) hw

/-- **irreducible modulo ℓ ⇒ CoefIrr ℓ (with N = 0).** -/
theorem coefIrr_red (j : Nat) (h : ZP) (hm : Monic h) (hd : 1 ≤ degZ h)
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)))
      (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h.map (IntRed.rho (j + 1)).f))) :
    GalRepW.CoefIrr (j + 1 + 1) h := by
  refine ⟨hm, hd, 0, fun a b ha hb hpe => ?_⟩
  have hp : (j + 1 + 1) ^ (0 + 1) = j + 1 + 1 := Nat.one_mul _
  rw [hp] at hpe
  cases hirr _ _ (red_fac j a b h hpe) with
  | inl hu => exact Or.inl (deg0_of_unit j a ha hu)
  | inr hu => exact Or.inr (deg0_of_unit j b hb hu)

end CoefIrrRed

#print axioms CoefIrrRed.red_eq
#print axioms CoefIrrRed.red_fac
#print axioms CoefIrrRed.deg0_of_unit
#print axioms CoefIrrRed.coefIrr_red
