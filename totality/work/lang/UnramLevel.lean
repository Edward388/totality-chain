/-
  lang/UnramLevel — the unramified ℓ-adic level of a monic integer polynomial, with its Galois property
  (LGL P2d-0, T4, Tr23c-4). For a prime ℓ = j + 2 and a monic integer polynomial P of degree e + 1, separable
  modulo ℓ (Ā P̄ + ū P̄' = 1 over ℤ/ℓ), there is an integer polynomial h with
      CoefIrr ℓ h,   a root sequence of P in ℤ_ℓ[y]/(h),   and deg h distinct root sequences of h in ℤ_ℓ[y]/(h).
                                                                                                    (unram_level)
  h is the lift of an irreducible monic factor h̄ = h0 :: hs ++ [1] of P̄ (FinFac.fac_fin, written in split form by
  MonicD.monic_split); h̄ is separable as a factor of P̄ (DerProd.sep_factor), so UnramGal.unram_gal applies.
    split_mk, fac_split, unram_level
  Lean 4 core plus lang/UnramGal; proofs by hand, no axioms.
-/
import lang.UnramGal

namespace UnramLevel

open DetChain
open LibInt (intR)
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot58 (addR mulR)
open Found.Mot60 (PolT mk polRing mk_eq mk_val ext_mk)
open MonicD (MonicD)
open NumField (ZP degZ)
open HenselPoly (derivP)
open HenselRed (liftL lift_map)

/-- a monic list of degree e + 1 has the same class as its split form h0 :: hs ++ [1]. -/
theorem split_mk (j e : Nat) (Z : Found.Mot60.ZTest (ZMod.ring (j + 1))) (H : PolT (ZMod.ring (j + 1)) Z) (hH : MonicD (ZMod.ring (j + 1)) H.1 (e + 1)) :
    mk (ZMod.ring (j + 1)) Z ((coef (ZMod.ring (j + 1)) H.1 0 :: MonicD.firstN (ZMod.ring (j + 1)) H.1.tail e) ++ [(ZMod.ring (j + 1)).one]) = H :=
  (mk_eq (ZMod.ring (j + 1)) Z _ _ (ext_symm (ZMod.ring (j + 1)) _ _ (MonicD.monic_split (ZMod.ring (j + 1)) (e + 1) H.1 hH))).trans (mk_val (ZMod.ring (j + 1)) Z H)

/-- **the split factor**: P̄ = h̄ Q̄ with h̄ = h0 :: hs ++ [1] irreducible, and P̄ separable ⇒ h̄ separable. -/
theorem fac_split (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (P : ZP) (e : Nat) (hP : MonicD intR P (e + 1)) (A u : List (ZMod.Zp (j + 1)))
    (hs : Ext (ZMod.ring (j + 1)) (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A (P.map (IntRed.rho (j + 1)).f)) (mulR (ZMod.ring (j + 1)) u (derivP (ZMod.ring (j + 1)) (P.map (IntRed.rho (j + 1)).f)))) [(ZMod.ring (j + 1)).one]) :
    Exists fun h0 : ZMod.Zp (j + 1) => Exists fun hs' : List (ZMod.Zp (j + 1)) =>
      Exists fun Q : List (ZMod.Zp (j + 1)) =>
      LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs') ++ [(ZMod.ring (j + 1)).one])) ∧ Ext (ZMod.ring (j + 1)) (P.map (IntRed.rho (j + 1)).f) (mulR (ZMod.ring (j + 1)) ((h0 :: hs') ++ [(ZMod.ring (j + 1)).one]) Q) ∧ DerProd.Sep (ZMod.ring (j + 1)) ((h0 :: hs') ++ [(ZMod.ring (j + 1)).one]) := by
  have hPb : MonicD (ZMod.ring (j + 1)) (P.map (IntRed.rho (j + 1)).f) (e + 1) := CompMonic.map_monic intR _ (IntRed.rho (j + 1)) P (e + 1) hP
  obtain ⟨H, e', hH, hirr, Q, hQ⟩ := FinFac.fac_fin (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (GaussDesc.red_pnz j)
    (FinFac.allZp (j + 1)) (FinFac.mem_allZp (j + 1)) (e + 1) (P.map (IntRed.rho (j + 1)).f) e (Nat.le_refl _) hPb
  have hmk := split_mk j e' _ H hH
  refine Exists.intro (coef (ZMod.ring (j + 1)) H.1 0) (Exists.intro (MonicD.firstN (ZMod.ring (j + 1)) H.1.tail e') (Exists.intro Q.1
    (And.intro ?_ (And.intro ?_ ?_))))
  · have h1 : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) ((ZpField.zpField j hpr).Z)) (mk (ZMod.ring (j + 1)) ((ZpField.zpField j hpr).Z) ((coef (ZMod.ring (j + 1)) H.1 0 :: MonicD.firstN (ZMod.ring (j + 1)) H.1.tail e') ++ [(ZMod.ring (j + 1)).one])) := by
      rw [hmk]
      exact hirr
    exact h1
  · apply HenselDeg.ext_of_mk (ZMod.ring (j + 1)) ((ZpField.zpField j hpr).Z)
    rw [HenselDeg.mk_mul, hmk, mk_val]
    exact hQ
  · apply DerProd.sep_factor (ZMod.ring (j + 1)) ((ZpField.zpField j hpr).Z) (P.map (IntRed.rho (j + 1)).f) Q.1 _ (Exists.intro A (Exists.intro u hs))
    rw [hmk, mk_val, hQ]
    lib_ring

/-- **the unramified level with its Galois property.** -/
theorem unram_level (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (P : ZP) (e : Nat) (hP : MonicD intR P (e + 1)) (A u : List (ZMod.Zp (j + 1)))
    (hs : Ext (ZMod.ring (j + 1)) (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A (P.map (IntRed.rho (j + 1)).f)) (mulR (ZMod.ring (j + 1)) u (derivP (ZMod.ring (j + 1)) (P.map (IntRed.rho (j + 1)).f)))) [(ZMod.ring (j + 1)).one]) :
    Exists fun h : ZP => GalRepW.CoefIrr (j + 1 + 1) h ∧ (Exists fun r : Nat → ZP => AlgClos.RootSeq (j + 1 + 1) P h r) ∧
      Exists fun rs : List (Nat → ZP) => rs.length = degZ h ∧
        (∀ r, r ∈ rs → AlgClos.RootSeq (j + 1 + 1) h h r) ∧
        ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
          AlgClos.DistinctSeq (j + 1 + 1) h (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩) := by
  obtain ⟨h0, hs', Q, hirr, hq, hsep⟩ := fac_split j hpr P e hP A u hs
  obtain ⟨A', C', hsep'⟩ := hsep
  have hm := GaussIrr.zp_monic _ _ (UnramLayer.monic_lift j _ _ (SepIrr.monicG (ZMod.ring (j + 1)) h0 hs'))
  have hci : GalRepW.CoefIrr (j + 1 + 1) (liftL (j + 1) ((h0 :: hs') ++ [(ZMod.ring (j + 1)).one])) := by
    apply CoefIrrRed.coefIrr_red j _ hm.1
    · rw [hm.2]
      exact Nat.succ_le_succ (Nat.zero_le _)
    · rw [lift_map]
      exact hirr
  exact Exists.intro _ (And.intro hci (And.intro (HenselRed.rootSeq_red j P ((h0 :: hs') ++ [(ZMod.ring (j + 1)).one]) Q A u hq hs)
    (UnramGal.unram_gal j hpr h0 hs' hirr A' C' hsep')))

end UnramLevel

#print axioms UnramLevel.split_mk
#print axioms UnramLevel.fac_split
#print axioms UnramLevel.unram_level
