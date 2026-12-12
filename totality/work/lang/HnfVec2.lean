/-
  lang/HnfVec2 — T51 / G4 (b1) at all n, (sw4) part (b′), class 2: **if the unimodular form (t, −c, m) of the j-stable HNF
  lattice is in the class (2, θ, 2), the lattice contains a vector v = (x g, x h + y k) with H₁(v) = 2 m N g = 2n**
  (value 2 of (2, θ, 2) at (1, 0), (0, 0)).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.HnfClass
import lib.IntRing

namespace HnfVec2

open Euc11 (en)
open HermRed (ml cj)
open HermChange (Hi add)

theorem two_val : Hi 2 (0, 1) 2 (1, 0) (0, 0) = 2 := rfl

theorem vec2 (g c : Int × Int) (M : Nat) (t : Int)
    (ht : en c + 1 = ((M + 1 : Nat) : Int) * t)
    (hc : ∃ u1 u2 w1 w2 : Int × Int, ∀ x y : Int × Int,
      Hi t (HnfUnimod.neg c) ((M + 1 : Nat) : Int) (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2))
        = Hi 2 (0, 1) 2 x y) :
    ∃ x y : Int × Int, en (ml x g) + en (add (ml x (HnfUnimod.neg (ml (cj c) (cj g)))) (ml y (ml (((M + 1 : Nat) : Int), 0) (cj g))))
      = (((M + 1 : Nat) : Int) * en g) * 2 := by
  obtain ⟨u1, u2, w1, w2, hf⟩ := hc
  refine ⟨add (ml (1, 0) u1) (ml (0, 0) w1), add (ml (1, 0) u2) (ml (0, 0) w2), ?_⟩
  rw [HnfForm.form, HnfUnimod.restrict g c _ _ _ t ht, hf (1, 0) (0, 0), two_val]

end HnfVec2

#print axioms HnfVec2.two_val
#print axioms HnfVec2.vec2
