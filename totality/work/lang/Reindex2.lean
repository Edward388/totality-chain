/-
  lang/Reindex2 — T51 / G4 (b1) at all n, tool for C multiplicative (CRT count): **reindexing a finite sum along a bijection
  between two different types**: gs, hs complete lists of G, H, φ : G → H with inverse ψ ⇒ Σ_{x ∈ gs} F(φ x) = Σ_{y ∈ hs} F y.
  (FiniteRecChain.reindex is the case G = H.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import FiniteRecChain

namespace Reindex2

open YMChain FiniteRecChain

variable {R : Type} (Rg : DetChain.CRing R) {G H : Type} [DecidableEq G] [DecidableEq H]

theorem reindex2 (gs : List G) (hs : List H) (hg : Complete Rg gs) (hh : Complete Rg hs)
    (φ : G → H) (ψ : H → G) (h1 : ∀ x, ψ (φ x) = x) (h2 : ∀ y, φ (ψ y) = y) (F : H → R) :
    sumK Rg (fun x => F (φ x)) gs = sumK Rg F hs := by
  have e1 : sumK Rg (fun x => F (φ x)) gs
      = sumK Rg (fun x => sumK Rg (fun y => Rg.mul (delta Rg y (φ x)) (F y)) hs) gs :=
    sumK_ext Rg _ _ (fun x => (pick Rg hs hh F (φ x)).symm) gs
  rw [e1, sumK_swap]
  refine sumK_ext Rg _ _ (fun y => ?_) hs
  have e2 : sumK Rg (fun x => Rg.mul (delta Rg y (φ x)) (F y)) gs
      = sumK Rg (fun x => Rg.mul (delta Rg x (ψ y)) (F y)) gs :=
    sumK_ext Rg _ _ (fun x => by
      show Rg.mul (delta Rg y (φ x)) (F y) = Rg.mul (delta Rg x (ψ y)) (F y)
      have : delta Rg (R := R) y (φ x) = delta Rg x (ψ y) := by
        unfold delta
        by_cases h : y = φ x
        · have h' : x = ψ y := by rw [h, h1]
          rw [ite_pos' _ _ h, ite_pos' _ _ h']
        · have h' : ¬ x = ψ y := fun h' => h (by rw [h', h2])
          rw [ite_neg' _ _ h, ite_neg' _ _ h']
      rw [this]) gs
  rw [e2, ← sumK_mul, hg (ψ y), Rg.one_mul]

end Reindex2

#print axioms Reindex2.reindex2
