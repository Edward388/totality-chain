/-
  ym/CellTwo — T45, CL1-b3 (Band0, region of BandP, step 47m-15b): the loss of the box from Gaussian weights of cells, as a scheme.
  C is a list of cells of configurations near flat connections, p B the periodic Gaussian weight of the cell B on the box with the time side T, q B the weight of the
  antiperiodic part.  Z₁ and Z₂ are the partition functions for T and 2 T.  Three statements are needed:
    Up      Z₁ ≤ c₁ Σ_B p B                      (large fields and the error of the quadratic form)
    Dn      p B · q B ≤ c₂ Z₂ for every cell B    (the doubled configuration of ym/DblForm)
    Rt      p B ≤ c₃ q B for every cell B         (the ratio of two determinants, ym/TwBox, and the modes of mass 0)
    loss    **they give Z₁² ≤ c₁² c₂ c₃ M² Z₂, M the number of cells**
  For BandP it is enough that c₁, c₂, c₃, M are at most powers of β in the region β ≥ (volume)^c.  Up, Dn and Rt are hypotheses here and are not proved for the lattice;
  this file is a scheme for the proof and not a bound of the loss.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.DblForm
import ym.CutSize

namespace CellTwo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussSum (sm)
open SU2Char (cN)

/-- a product of two numbers whose squares are at most W -/
theorem two (x y W : Q) (h1 : ratO.le (ratR.mul x x) W) (h2 : ratO.le (ratR.mul y y) W) : ratO.le (ratR.mul x y) W := by
  have hf : ratR.add WedgeLoss.hf WedgeLoss.hf = ratR.one := WedgeLoss.hf2
  have h0 : ratO.le ratR.zero WedgeLoss.hf := StepPair.hf_nn
  have s := TwistGap.sq0 ratR ratO (ratR.add x (ratR.neg y))
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ h0 (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h1) (to_sub ratR ratO _ _ h2)) s)) ?_
  generalize WedgeLoss.hf = c at hf
  refine Eq.trans (b := ratR.mul (ratR.add c c) (ratR.add W (ratR.neg (ratR.mul x y)))) ?_ (by lib_ring)
  rw [hf]
  lib_ring

section
variable {A : Type} (p : A → Q) (W : Q)

/-- a sum of n numbers whose squares are at most W, times one of them -/
theorem one_s (y : Q) (hy : ratO.le (ratR.mul y y) W) : ∀ l : List A, (∀ B, B ∈ l → ratO.le (ratR.mul (p B) (p B)) W) → ratO.le (ratR.mul y (sm ratR p l)) (ratR.mul (cN ratR l.length) W)
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul y ratR.zero = ratR.mul ratR.zero W
    lib_ring)
  | B :: l, h => by
    have a := two y (p B) W hy (h B (List.Mem.head _))
    have b := one_s y hy l (fun B' g => h B' (List.Mem.tail _ g))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR l.length)) W) (ratR.neg (ratR.mul y (ratR.add (p B) (sm ratR p l)))) = _
    generalize cN ratR l.length = u
    generalize sm ratR p l = v
    lib_ring

/-- **the square of a sum of n numbers whose squares are at most W** -/
theorem sq_s : ∀ l : List A, (∀ B, B ∈ l → ratO.le (ratR.mul (p B) (p B)) W) →
    ratO.le (ratR.mul (sm ratR p l) (sm ratR p l)) (ratR.mul (ratR.mul (cN ratR l.length) (cN ratR l.length)) W)
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul ratR.zero ratR.zero = ratR.mul (ratR.mul ratR.zero ratR.zero) W
    lib_ring)
  | B :: l, h => by
    have h' := fun B' g => h B' (List.Mem.tail B g)
    have a := h B (List.Mem.head _)
    have b := one_s p W (p B) a l h'
    have c := sq_s l h'
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b) (to_sub ratR ratO _ _ b))) (to_sub ratR ratO _ _ c)) ?_
    show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR l.length)) (ratR.add ratR.one (cN ratR l.length))) W) (ratR.neg (ratR.mul (ratR.add (p B) (sm ratR p l)) (ratR.add (p B) (sm ratR p l)))) = _
    generalize cN ratR l.length = u
    generalize sm ratR p l = v
    lib_ring
end

section
variable {A : Type} (C : List A) (p q : A → Q) (Z1 Z2 c1 c2 c3 : Q)

/-- **the partition function from above by the cells** (a hypothesis for the lattice) -/
def Up : Prop := ratO.le Z1 (ratR.mul c1 (sm ratR p C))
/-- **the doubled box from below by one cell** (a hypothesis for the lattice) -/
def Dn : Prop := ∀ B, B ∈ C → ratO.le (ratR.mul (p B) (q B)) (ratR.mul c2 Z2)
/-- **the ratio of the periodic and the antiperiodic weight** (a hypothesis for the lattice) -/
def Rt : Prop := ∀ B, B ∈ C → ratO.le (p B) (ratR.mul c3 (q B))

variable (p0 : ∀ B, B ∈ C → ratO.le ratR.zero (p B)) (z1 : ratO.le ratR.zero Z1) (c10 : ratO.le ratR.zero c1) (c30 : ratO.le ratR.zero c3)

include p0 z1 c10 c30 in
/-- **the loss from the three statements** -/
theorem loss (hU : Up C p Z1 c1) (hD : Dn C p q Z2 c2) (hR : Rt C p q c3) :
    ratO.le (ratR.mul Z1 Z1) (ratR.mul (ratR.mul (ratR.mul (ratR.mul c1 c1) (ratR.mul c2 c3)) (ratR.mul (cN ratR C.length) (cN ratR C.length))) Z2) := by
  have w : ∀ B, B ∈ C → ratO.le (ratR.mul (p B) (p B)) (ratR.mul (ratR.mul c2 c3) Z2) := fun B hB => by
    have a := ratO.mul_nonneg _ _ (p0 B hB) (to_sub ratR ratO _ _ (hR B hB))
    have b := ratO.mul_nonneg _ _ c30 (to_sub ratR ratO _ _ (hD B hB))
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) (by lib_ring)
  have s := sq_s p _ C w
  have t := CSGap.sq_mono ratR ratO Z1 _ z1 hU
  have u := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ c10 c10) (to_sub ratR ratO _ _ s)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ t) u) ?_
  generalize cN ratR C.length = n
  generalize sm ratR p C = v
  lib_ring
end

end CellTwo
#print axioms CellTwo.two
#print axioms CellTwo.one_s
#print axioms CellTwo.sq_s
#print axioms CellTwo.loss
