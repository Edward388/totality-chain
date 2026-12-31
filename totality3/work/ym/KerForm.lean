/-
  ym/KerForm — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route a, part 4): the kernel of a slice at two points
  of the chart, with a gauge transformation near 1, between two exponentials of the quadratic form.
    sum_a    ax + Mx = 2 Mx − (Mx − ax), with the half of ym/ActForm.A2
    ker_up   **V(emb z, h emb z') ≤ ex_N(2 Mx − h₂ j (e Qf − Er))**, j (e + e²) = 1, h₂ = 1/2
    ker_lo   **ex_N(2 Mx − h₂ i ((e + e²) Qf + Er)) ≤ V(emb z, h emb z')**, i e = 1, when the exponent on the left is not negative
  Here ex_N is the exponential series cut at N, the one of the kernel.  The error Er is the one of ym/ActForm and grows with the box.  The sum
  over the transformation h is not carried out.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ActForm
import ym.TruncGo

namespace KerForm

open YMChain UVRec GaussSum CellLoss PathShift CubeMono LargeCut
open SU2Char (cN)
open HolMove (kk kk_nn)
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open FlatStep (pl)
open SU2Char (cN)
open FlatLoss (join)
open HolMove (kk)
open LargeCut (ws tr sq)
open TrunStep (wb smb ax_bd)
open SliceTree (sL tL Lb Pb)
open KerChart (emb)
open CurlMove (m1 plq)
open PlaqMove (Nb)
open ChartQuad (Bs yy sz)
open GridUn (Al)
open ActForm (A2 Qf Er)

/-- twice the bound -/
def M2 (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) : Q := ratR.add (Mx a b L P) (Mx a b L P)

/-- **the exponent by the defect** -/
theorem sum_a (n : Nat) (P : List (Nat × Nat × Nat × Nat)) (a b : Q) (L : List Nat) (x y : Cf ratR n) (h2 : Q) (hh2 : ratR.add h2 h2 = ratR.one) :
    ratR.add (ax ratR a b L P n x y) (Mx a b L P) = ratR.add (M2 a b L P) (ratR.neg (ratR.mul h2 (A2 n P a b L x y))) := by
  have e : ratR.mul h2 (A2 n P a b L x y) = ratR.mul (ratR.add h2 h2) (ratR.add (Mx a b L P) (ratR.neg (ax ratR a b L P n x y))) := by
    unfold ActForm.A2
    generalize Mx a b L P = u
    generalize ax ratR a b L P n x y = w
    lib_ring
  rw [e, hh2]
  unfold M2
  generalize Mx a b L P = u
  generalize ax ratR a b L P n x y = w
  lib_ring

/-- a factor divided out, from below -/
theorem dv_lo (c j X E A : Q) (j0 : ratO.le ratR.zero j) (hj : ratR.mul j c = ratR.one) (h : ratO.le X (ratR.add (ratR.mul c A) E)) :
    ratO.le (ratR.mul j (ratR.add X (ratR.neg E))) A := by
  have e : A = ratR.mul (ratR.mul j c) A := by rw [hj, ratR.one_mul]
  rw [e]
  exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ j0 (to_sub ratR ratO _ _ h)) (by lib_ring)

/-- a factor divided out, from above -/
theorem dv_up (c i X A : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i c = ratR.one) (h : ratO.le (ratR.mul c A) X) : ratO.le A (ratR.mul i X) := by
  have e : A = ratR.mul (ratR.mul i c) A := by rw [hi, ratR.one_mul]
  rw [e]
  exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (to_sub ratR ratO _ _ h)) (by lib_ring)

section
variable (q m v : Nat) (s t : Nat → Nat) (z z' : Cf ratR 3 × Cf ratR (m + m)) (h : Cf ratR v) (P : List (Nat × Nat × Nat × Nat))
  (hP : ∀ p, p ∈ P → Cl (m + m + 3 + m) s t p) (a b : Q) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
  (L : List Nat) (hL : ∀ l, l ∈ L → l < m + m + 3 + m) (c : Q) (c0 : ratO.le ratR.zero c) (δ : Q) (hh : ∀ i, CurlMove.Sm ratR ratO c (vl ratR v h i))
  (hy : ∀ l, l ∈ L → CurlMove.Sm ratR ratO c (yy q m z' l)) (hc : ∀ l, l ∈ L → Nb ratR ratO (m1 ratR (qm ratR (Bs q m z'.1 l) (qc ratR (Bs q m z.1 l)))) δ)
  (η : Q) (η0 : ratO.le ratR.zero η) (al : Al η (m + m) z.2) (al' : Al η (m + m) z'.2) (p : Q)
  (hp : ∀ r, r ∈ P → Nb ratR ratO (m1 ratR (plq ratR (Bs q m z.1) r)) p) (hp' : ∀ r, r ∈ P → Nb ratR ratO (m1 ratR (plq ratR (Bs q m z'.1) r)) p)
  (e : Q) (e0 : ratO.le ratR.zero e) (N : Nat) (h2 : Q) (h20 : ratO.le ratR.zero h2) (hh2 : ratR.add h2 h2 = ratR.one)

/-- the exponent of the upper bound -/
def Xu (h2 j e X E M : Q) : Q := ratR.add M (ratR.neg (ratR.mul h2 (ratR.mul j (ratR.add (ratR.mul e X) (ratR.neg E)))))
/-- the exponent of the lower bound -/
def Xl (h2 i e X E M : Q) : Q := ratR.add M (ratR.neg (ratR.mul h2 (ratR.mul i (ratR.add (ratR.mul (ratR.add e (ratR.mul e e)) X) E))))

include hP a0 b0 hL c0 hh hy hc η0 al al' hp hp' e0 h20 hh2 in
/-- **the kernel from above** -/
theorem ker_up (j : Q) (j0 : ratO.le ratR.zero j) (hj : ratR.mul j (ratR.add e (ratR.mul e e)) = ratR.one) :
    ratO.le (Ve (m + m + 3 + m) a b L P N (emb q m z) (ga v (m + m + 3 + m) s t h (emb q m z')))
      (ExpGain.ex N (Xu h2 j e (Qf q m v s t z z' h P a b L) (Er a b L.length P.length c δ η p e) (M2 a b L P))) := by
  obtain ⟨p0, _⟩ := ax_bd (m + m + 3 + m) a b L P a0 b0 (emb q m z) (ga v (m + m + 3 + m) s t h (emb q m z'))
  have g := dv_lo _ j _ _ _ j0 hj (ActForm.lo q m v s t z z' h P hP a b a0 b0 L hL c c0 δ hh hy hc η η0 al al' p hp hp' e e0)
  rw [TruncGo.ve_e]
  refine ex_mo _ _ _ p0 ?_
  rw [sum_a _ P a b L _ _ h2 hh2]
  unfold Xu
  exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ h20 (to_sub ratR ratO _ _ g)) (by lib_ring)

include hP a0 b0 hL c0 hh hy hc η0 al al' hp hp' e0 h20 hh2 in
/-- **the kernel from below** -/
theorem ker_lo (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i e = ratR.one)
    (h0 : ratO.le ratR.zero (Xl h2 i e (Qf q m v s t z z' h P a b L) (Er a b L.length P.length c δ η p e) (M2 a b L P))) :
    ratO.le (ExpGain.ex N (Xl h2 i e (Qf q m v s t z z' h P a b L) (Er a b L.length P.length c δ η p e) (M2 a b L P)))
      (Ve (m + m + 3 + m) a b L P N (emb q m z) (ga v (m + m + 3 + m) s t h (emb q m z'))) := by
  have g := dv_up _ i _ _ i0 hi (ActForm.up q m v s t z z' h P hP a b a0 b0 L hL c c0 δ hh hy hc η η0 al al' p hp hp' e e0)
  rw [TruncGo.ve_e]
  refine ex_mo _ _ _ h0 ?_
  rw [sum_a _ P a b L _ _ h2 hh2]
  unfold Xl
  exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ h20 (to_sub ratR ratO _ _ g)) (by lib_ring)
end

end KerForm
#print axioms KerForm.sum_a
#print axioms KerForm.dv_lo
#print axioms KerForm.dv_up
#print axioms KerForm.ker_up
#print axioms KerForm.ker_lo
