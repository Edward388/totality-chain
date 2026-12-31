/-
  lib/OrdLeLC2.lean — T46 shared library, cycle 159: linear-combination inequality with general nonnegative coefficients `lib_le_lc' K P [h…] [c…] [hc…]`.

  le xᵢ yᵢ, cᵢ ≥ 0 (hcᵢ : P.nn cᵢ), sub b a = Σ cᵢ · sub yᵢ xᵢ (lib_ring) ⇒ le a b.   (OrdLeLC handles only natural-number coefficients)
  Tests: 0 ≤ c, x ≤ y ⇒ c x ≤ c y + 0;  use over ℚ (ratR ratPos).
  Lean 4 core only, no axioms.
-/
import lib.OrdLeLC
import lib.RatField

namespace LibOrdLeLC2
open DetChain LibRing LibCS LibGron Lean Meta Elab Tactic

variable {R : Type} (K : CRing R) (P : Pos K)

theorem step' {S T x y c : R} (hc : P.nn c) (hST : le K P S T) (h : le K P x y) :
    le K P (K.add S (K.mul c x)) (K.add T (K.mul c y)) :=
  le_add2 K P hST (le_mul_left K P hc h)

elab "lib_le_lc'" K:term:max P:term:max " [" hs:term,* "]" " [" cs:term,* "]" " [" hcs:term,* "]" : tactic => withMainContext do
  let hs := hs.getElems
  let cs := cs.getElems
  let hcs := hcs.getElems
  if hs.size != cs.size || hs.size != hcs.size then throwError "lib_le_lc': list lengths differ"
  let mut acc ← `(LibOrdLeLC.start $K $P)
  for i in [0:hs.size] do
    acc ← `(LibOrdLeLC2.step' $K $P (c := $(cs[i]!)) $(hcs[i]!) $acc $(hs[i]!))
  evalTactic (← `(tactic| exact LibOrdLeLC.fin $K $P $acc (by lib_ring)))

theorem t1 (x y c : R) (hc : P.nn c) (h : le K P x y) : le K P (K.mul c x) (K.mul c y) := by
  lib_le_lc' K P [h] [c] [hc]

/-- Over ℚ. -/
theorem t_rat (x y : LibRat.Q) (h : le LibRat.ratR LibRat.ratPos x y) :
    le LibRat.ratR LibRat.ratPos (LibRat.ratR.add x x) (LibRat.ratR.add y y) := by
  lib_le_lc LibRat.ratR LibRat.ratPos [h] [2]

end LibOrdLeLC2

#print axioms LibOrdLeLC2.t1
#print axioms LibOrdLeLC2.t_rat

#print axioms LibOrdLeLC2.step'
