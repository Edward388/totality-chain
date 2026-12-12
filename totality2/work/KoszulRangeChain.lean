/-
  KoszulRangeChain — T35 R1: "cohomology vanishes outside the range" ⟺ "Koszul form with a
  regular sequence", for l0 = 1 and l0 = 2.

  The patched complex of Calegari–Geraghty is, in the good case, the Koszul complex of
  f_1, …, f_{l0} over the patched ring; its cohomology is concentrated in the top degree of
  the range [q0, q0 + l0] exactly when the lower Koszul homology vanishes.

    l0 = 1:  range1_iff         H_1(x) = 0  ⟺  x regular
    l0 = 2:  range2_of_regular  (x, y) regular  ⇒  H_2 = 0 and H_1 = 0       (DetChain.koszul2_*)
             regular_of_range2  x regular and H_1 = 0  ⇒  (x, y) regular
             range2_iff         for x regular:  H_1 = 0  ⟺  (x, y) regular
  The hypothesis "x regular" cannot be dropped in a general ring: over ℤ/6 with (x, y) = (2, 3)
  the Koszul complex is exact (the ideal is the unit ideal) while 2·3 = 0 (NUMERIC_KOSZUL.txt).
  In a Noetherian local ring with x, y in the maximal ideal it can be dropped (Matsumura,
  Commutative Ring Theory, Thm 16.5); that step is cited, not proved here.

  Lean 4 core only, proofs by hand, no axioms.
-/
import DetChain

namespace KoszulRangeChain

open DetChain

variable {R : Type} (K : CRing R)

/-- `H_1` of the length-one Koszul complex `0 → R --x--> R → 0` vanishes. -/
def H1zero1 (x : R) : Prop := ∀ r, K.mul r x = K.zero → r = K.zero

/-- `H_2` of the length-two Koszul complex vanishes. -/
def H2zero (x y : R) : Prop := ∀ r, d2 K x y r = (K.zero, K.zero) → r = K.zero

/-- `H_1` of the length-two Koszul complex vanishes. -/
def H1zero (x y : R) : Prop := ∀ a b, d1 K x y (a, b) = K.zero → ∃ r, (a, b) = d2 K x y r

theorem range1_iff (x : R) : H1zero1 K x ↔ Regular1 K x := Iff.rfl

theorem range2_of_regular (x y : R) (h : Regular2 K x y) : H2zero K x y ∧ H1zero K x y :=
  ⟨fun r hr => koszul2_H2 K x y h r hr, fun a b hab => koszul2_H1 K x y h a b hab⟩

theorem regular_of_range2 (x y : R) (hx : Regular1 K x) (h1 : H1zero K x y) : Regular2 K x y := by
  refine ⟨hx, fun b c hbc => ?_⟩
  -- (−c) x + b y = 0
  have hd : d1 K x y (K.neg c, b) = K.zero := by
    show K.add (K.mul (K.neg c) x) (K.mul b y) = K.zero
    rw [neg_mul_left, hbc, add_neg']
  obtain ⟨r, hr⟩ := h1 (K.neg c) b hd
  exact ⟨r, congrArg Prod.snd hr⟩

theorem range2_iff (x y : R) (hx : Regular1 K x) : H1zero K x y ↔ Regular2 K x y :=
  ⟨regular_of_range2 K x y hx, fun h => (range2_of_regular K x y h).2⟩

end KoszulRangeChain

#print axioms KoszulRangeChain.range1_iff
#print axioms KoszulRangeChain.range2_of_regular
#print axioms KoszulRangeChain.regular_of_range2
#print axioms KoszulRangeChain.range2_iff
