/-
  lang/GalLev — the condition Tower.galois at one level (LGL P2d-0, T4, K7c, MG9d-3c-3h). GalLev ℓ G says that G has
  degZ G root sequences over its own layer, pairwise distinct: exactly the m-th instance of Tower.galois for h m = G.
  For a monic G = g0 :: gs ++ [1], degZ G = |gs| + 1 (lang/KronIrr.monic_app), so the list of |gs| + 1 pairwise
  distinct root sequences of lang/WGalG.w_gal gives GalLev (gal_lev_of).
    GalLev, gal_lev_of
  Lean 4 core plus lang/AlgClos, lang/KronIrr; proofs by hand, no axioms.
-/
import lang.AlgClos
import lang.KronIrr

namespace GalLev

open NumField

/-- **the m-th condition of Tower.galois for h m = G.** -/
def GalLev (ℓ : Nat) (G : ZP) : Prop :=
  Exists fun rs : List (Nat → ZP) => rs.length = degZ G ∧ (∀ r, r ∈ rs → AlgClos.RootSeq ℓ G G r) ∧
    ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
      AlgClos.DistinctSeq ℓ G (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩)

/-- **|gs| + 1 pairwise distinct root sequences of G = g0 :: gs ++ [1] over its layer give GalLev.** -/
theorem gal_lev_of (ℓ : Nat) (g0 : Int) (gs : List Int)
    (h : Exists fun rs : List (Nat → List Int) => rs.length = gs.length + 1 ∧
      (∀ r, r ∈ rs → AlgClos.RootSeq ℓ ((g0 :: gs) ++ [1]) ((g0 :: gs) ++ [1]) r) ∧
      ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
        AlgClos.DistinctSeq ℓ ((g0 :: gs) ++ [1]) (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩)) :
    GalLev ℓ ((g0 :: gs) ++ [1]) :=
  h.elim fun rs hr => ⟨rs, hr.1.trans (KronIrr.monic_app (g0 :: gs)).2.symm, hr.2.1, hr.2.2⟩

end GalLev

#print axioms GalLev.GalLev
#print axioms GalLev.gal_lev_of
