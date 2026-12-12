/-
  lang/EmbLift — the ℓ-adic embedding of an unramified level into a higher one (LGL P2d-0, T4, Tr23d-5: the emb
  field of the unramified tower). For h̄ = (h0 :: hs) ++ [1] irreducible of degree d over ℤ/ℓ and
  ḡ = (g0 :: gs) ++ [1] irreducible of degree d m, with integer lifts h = liftL h̄ and g = liftL ḡ,
      ∃ r, RootSeq ℓ h g r                                                                         (emb_lift)
  (a root sequence of h in ℤ_ℓ[y]/(g)). h̄ has a root c in 𝔽_ℓ[y]/(ḡ) (lang/EmbFq), h̄ is separable
  (lang/EmbSep), and c = t̄(θ) for its reduced representative t̄ (FpFermat.ev_rep), so Hensel lifts it
  (lang/RootLift).
    emb_lift
  Lean 4 core plus lang/EmbSep and lang/RootLift; proofs by hand, no axioms.
-/
import lang.EmbSep
import lang.RootLift

namespace EmbLift

open Found.Mot60 (mk polRing)

/-- **the unramified level of degree d embeds ℓ-adically into the level of degree d m.** -/
theorem emb_lift (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h0 : ZMod.Zp (j + 1))
    (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])))
    (g0 : ZMod.Zp (j + 1)) (gs : List (ZMod.Zp (j + 1)))
    (hirr' : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((g0 :: gs) ++ [(ZMod.ring (j + 1)).one])))
    (m : Nat) (hdeg : gs.length + 1 = (hs.length + 1) * m) :
    Exists fun r : Nat → NumField.ZP => AlgClos.RootSeq (j + 1 + 1) (HenselRed.liftL (j + 1) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]))
      (HenselRed.liftL (j + 1) ((g0 :: gs) ++ [(ZMod.ring (j + 1)).one])) r := by
  obtain ⟨c, hc⟩ := EmbFq.emb_fq j hpr h0 hs hirr g0 gs hirr' m hdeg
  obtain ⟨A, C, hA⟩ := EmbSep.sep_irr j hpr h0 hs hirr
  refine Exists.intro _ (RootLift.root_lift j (g0 :: gs) (HenselRed.liftL (j + 1) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]))
    A C c.1.1 ?_ ?_)
  · rw [HenselRed.lift_map]
    exact hA
  · rw [HenselRed.lift_map, FpFermat.ev_rep]
    exact hc

end EmbLift

#print axioms EmbLift.emb_lift
