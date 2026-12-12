/-
  lang/HnfVec1 — T51 / G4 (b1) at all n, (sw4) part (b′), class 1: **if the unimodular form (t, −c, m) of the j-stable HNF
  lattice (rows (g, h), (0, k), h = −c̄ ḡ, k = m ḡ) is in the class N(x + B y) + N(y), the lattice contains a vector
  v = (x g, x h + y k) with H₁(v) = N(x g) + N(x h + y k) = m N g = n** (lang/HnfForm.form, lang/HnfUnimod.restrict).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.HnfClass
import lib.IntRing

namespace HnfVec1

open Euc11 (en)
open HermRed (ml cj)
open HermChange (Hi add)

theorem one_val (Bv : Int × Int) : en (add (1, 0) (ml Bv (0, 0))) + en (0, 0) = 1 :=
  show ((1 : Int) + (Bv.1 * 0 - 3 * (Bv.2 * 0))) * ((1 : Int) + (Bv.1 * 0 - 3 * (Bv.2 * 0)))
      + ((1 : Int) + (Bv.1 * 0 - 3 * (Bv.2 * 0))) * ((0 : Int) + (Bv.1 * 0 + Bv.2 * 0 + Bv.2 * 0))
      + 3 * (((0 : Int) + (Bv.1 * 0 + Bv.2 * 0 + Bv.2 * 0)) * ((0 : Int) + (Bv.1 * 0 + Bv.2 * 0 + Bv.2 * 0)))
      + ((0 : Int) * 0 + 0 * 0 + 3 * (0 * 0)) = 1 by lib_int

theorem vec1 (g c : Int × Int) (M : Nat) (t : Int)
    (ht : en c + 1 = ((M + 1 : Nat) : Int) * t)
    (hc : ∃ u1 u2 w1 w2 Bv : Int × Int, ∀ x y : Int × Int,
      Hi t (HnfUnimod.neg c) ((M + 1 : Nat) : Int) (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2))
        = en (add x (ml Bv y)) + en y) :
    ∃ x y : Int × Int, en (ml x g) + en (add (ml x (HnfUnimod.neg (ml (cj c) (cj g)))) (ml y (ml (((M + 1 : Nat) : Int), 0) (cj g))))
      = ((M + 1 : Nat) : Int) * en g := by
  obtain ⟨u1, u2, w1, w2, Bv, hf⟩ := hc
  refine ⟨add (ml (1, 0) u1) (ml (0, 0) w1), add (ml (1, 0) u2) (ml (0, 0) w2), ?_⟩
  rw [HnfForm.form, HnfUnimod.restrict g c _ _ _ t ht, hf (1, 0) (0, 0), one_val Bv]
  generalize ((M + 1 : Nat) : Int) * en g = A
  lib_int

end HnfVec1

#print axioms HnfVec1.one_val
#print axioms HnfVec1.vec1
