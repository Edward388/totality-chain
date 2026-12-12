/-
  lang/UnramLayer — the unramified ℓ-adic layer of a monic integer polynomial (LGL P2d-0, T4, Tr23b done).
  For a prime ℓ = j + 2 and a monic integer polynomial P of degree e + 1 that is separable modulo ℓ
  (Ā P̄ + ū P̄' = 1 over ℤ/ℓ), there is an integer polynomial h with
      CoefIrr ℓ h   and   a root sequence r of P in ℤ_ℓ[y]/(h):  RootSeq ℓ P h r.                  (unram_layer)
  h is the lift of an irreducible monic factor h̄ of P̄ found by the finite-field factor oracle (FinFac.fac_fin);
  CoefIrr from CoefIrrRed.coefIrr_red; the root sequence from HenselRed.rootSeq_red (y is a simple root of P
  modulo (ℓ, h)).
    coef_lift, monic_lift, unram_layer
  Lean 4 core plus lang/HenselRed, lang/GaussIrr; proofs by hand, no axioms.
-/
import lang.HenselRed
import lang.GaussIrr

namespace UnramLayer

open DetChain
open LibInt (intR)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR mulR)
open Found.Mot60 (PolT mk polRing mk_val ext_mk)
open MonicD (MonicD)
open NumField (ZP)
open HenselPoly (derivP)
open HenselRed (liftL lift_map)

/-- the coefficients of the lift are the values. -/
theorem coef_lift (m : Nat) : ∀ (l : List (ZMod.Zp m)) (i : Nat),
    coef intR (liftL m l) i = Int.ofNat (coef (ZMod.ring m) l i).val
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => coef_lift m l i

/-- the lift of a monic list over ℤ/(j + 2) is monic of the same degree. -/
theorem monic_lift (j : Nat) (l : List (ZMod.Zp (j + 1))) (e : Nat) (h : MonicD (ZMod.ring (j + 1)) l e) :
    MonicD intR (liftL (j + 1) l) e :=
  And.intro ((coef_lift (j + 1) l e).trans (by rw [h.1]; rfl))
    (fun i hi => (coef_lift (j + 1) l i).trans (by rw [h.2 i hi]; rfl))

/-- **the unramified layer: separable mod ℓ ⇒ an irreducible-mod-ℓ level h with a root sequence of P.** -/
theorem unram_layer (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (P : ZP) (e : Nat) (hP : MonicD intR P (e + 1)) (A u : List (ZMod.Zp (j + 1)))
    (hs : Ext (ZMod.ring (j + 1))
      (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A (P.map (IntRed.rho (j + 1)).f))
        (mulR (ZMod.ring (j + 1)) u (derivP (ZMod.ring (j + 1)) (P.map (IntRed.rho (j + 1)).f))))
      [(ZMod.ring (j + 1)).one]) :
    Exists fun h : ZP => GalRepW.CoefIrr (j + 1 + 1) h ∧
      Exists fun r : Nat → ZP => AlgClos.RootSeq (j + 1 + 1) P h r := by
  have hPb : MonicD (ZMod.ring (j + 1)) (P.map (IntRed.rho (j + 1)).f) (e + 1) :=
    CompMonic.map_monic intR _ (IntRed.rho (j + 1)) P (e + 1) hP
  obtain ⟨H, e', hH, hirr, Q, hQ⟩ := FinFac.fac_fin (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (GaussDesc.red_pnz j)
    (FinFac.allZp (j + 1)) (FinFac.mem_allZp (j + 1)) (e + 1) (P.map (IntRed.rho (j + 1)).f) e (Nat.le_refl _) hPb
  have hm := GaussIrr.zp_monic _ _ (monic_lift j H.1 (e' + 1) hH)
  have hmk : mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((liftL (j + 1) H.1).map (IntRed.rho (j + 1)).f) = H := by
    rw [lift_map]
    exact mk_val _ _ H
  have hci : GalRepW.CoefIrr (j + 1 + 1) (liftL (j + 1) H.1) := by
    apply CoefIrrRed.coefIrr_red j _ hm.1
    · rw [hm.2]
      exact Nat.succ_le_succ (Nat.zero_le _)
    · rw [hmk]
      exact hirr
  have hq : Ext (ZMod.ring (j + 1)) (P.map (IntRed.rho (j + 1)).f) (mulR (ZMod.ring (j + 1)) H.1 Q.1) := fun i =>
    ((ext_mk _ (ZpField.zTest (j + 1)) (P.map (IntRed.rho (j + 1)).f)) i).symm.trans
      ((congrArg (fun x : PolT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) => coef (ZMod.ring (j + 1)) x.1 i) hQ).trans
        ((ext_mk _ (ZpField.zTest (j + 1)) (mulR (ZMod.ring (j + 1)) H.1 Q.1)) i))
  exact Exists.intro _ (And.intro hci (HenselRed.rootSeq_red j P H.1 Q.1 A u hq hs))

end UnramLayer

#print axioms UnramLayer.coef_lift
#print axioms UnramLayer.monic_lift
#print axioms UnramLayer.unram_layer
