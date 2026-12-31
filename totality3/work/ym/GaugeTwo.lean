/-
  ym/GaugeTwo — T45, CL1-b3 (Band0, region of BandP, step 47m-15au): the gauge-fixed form of the doubled box against the square of that of the box.
    high      H' L² ≤ W⁴ and W ≤ C L give H' ≤ C² W²
    high_box  **∏ p(|curl B|² + μ' |B|²) ≤ C² W²** for the maps, the numbering and the tree of ym/TreeMass, C = (16 + μ)^r (1 + μ a²)^a, if μ' (2 + 32 a²) ≤ μ
    twice     with W₂ ≤ E W², the scalar ratio of the doubled box, and m W² ≤ K H, the lower bound of ym/GaugeLow: **m² H₂ ≤ (C E K)² H²**
  The scalar ratio (ym/ScalRat) is not joined here, and the numbering of a box and its tree are hypotheses.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RootUp

namespace GaugeTwo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open OrthSys OpHodge SiteForm LinkBox GaugeLow TreeMass RootUp
open PivAdd (PD pd pd_nn)
open PivFun (Is su)
open NumSys (Nm')
open SU2Char (cN)

theorem sq_le (x y : Q) (x0 : ratO.le ratR.zero x) (y0 : ratO.le ratR.zero y) (h : ratO.le x y) : ratO.le (ratR.mul x x) (ratR.mul y y) := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) (nn_add ratR ratO _ _ x0 y0)) ?_
  lib_ring

theorem high (H L W C : Q) (hW : Pos ratR ratO W) (H0 : ratO.le ratR.zero H) (L0 : ratO.le ratR.zero L) (C0 : ratO.le ratR.zero C)
    (h1 : ratO.le (ratR.mul (ratR.mul L L) H) (ratR.mul (ratR.mul W W) (ratR.mul W W))) (h2 : ratO.le W (ratR.mul C L)) : ratO.le H (ratR.mul (ratR.mul C C) (ratR.mul W W)) := by
  have p := HomPos.pos_mul _ _ hW hW
  have s := sq_le _ _ hW.1 (ratO.mul_nonneg _ _ C0 L0) h2
  refine ratO.pos_cancel _ _ (ratR.mul W W) p.1 p.2 ?_
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ H0 (to_sub ratR ratO _ _ s)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ C0 C0) (to_sub ratR ratO _ _ h1))) ?_
  lib_ring

/-- **the doubled box** -/
theorem twice (H2 W2 W H C E K m : Q) (W20 : ratO.le ratR.zero W2) (E0 : ratO.le ratR.zero E) (m0 : ratO.le ratR.zero m)
    (h1 : ratO.le H2 (ratR.mul (ratR.mul C C) (ratR.mul W2 W2))) (h2 : ratO.le W2 (ratR.mul E (ratR.mul W W))) (h3 : ratO.le (ratR.mul m (ratR.mul W W)) (ratR.mul K H)) :
    ratO.le (ratR.mul (ratR.mul m m) H2) (ratR.mul (ratR.mul (ratR.mul C (ratR.mul E K)) (ratR.mul C (ratR.mul E K))) (ratR.mul H H)) := by
  have w0 := TwistGap.sq0 ratR ratO W
  have s2 := sq_le _ _ W20 (ratO.mul_nonneg _ _ E0 w0) h2
  have s3 := sq_le _ _ (ratO.mul_nonneg _ _ m0 w0) (ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ m0 w0) h3) h3
  have cc := TwistGap.sq0 ratR ratO C
  have mm := TwistGap.sq0 ratR ratO m
  have ce := TwistGap.sq0 ratR ratO (ratR.mul C E)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ mm (to_sub ratR ratO _ _ h1)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ mm cc) (to_sub ratR ratO _ _ s2)))
    (ratO.mul_nonneg _ _ ce (to_sub ratR ratO _ _ s3))) ?_
  lib_ring

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (cm : ∀ i j f x, U i (U j f) x = U j (U i f) x) (r a b : Nat)
  (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ') (σ t1 t2 : Nat → Nat) (hb : Nb 4 (r + a) (a + b) σ t1 t2) (hM : (r + a) * 4 = a + b)
  (p : Nat → Nat → Q) (hp : ∀ φ i, i < a → dd' U r κ κ' t1 t2 φ i = ratR.add (φ i) (su i (fun j => ratR.mul (p i j) (φ j))))
  (hq : ∀ i, i < a → (∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.zero) ∨ ∃ q, q < i ∧ ∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.neg (φ q))

/-- (16 + μ)^r (1 + μ a²)^a -/
def Ch (r a : Nat) (μ : Q) : Q := ratR.mul (PivGau.pc (Cr 4 μ) r) (PivGau.pc (ratR.add ratR.one (ratR.mul μ (ratR.mul (cN ratR a) (cN ratR a)))) a)

theorem ch_nn (r a : Nat) (μ : Q) (hμ : Pos ratR ratO μ) : ratO.le ratR.zero (Ch r a μ) := by
  have ca := SU2CharExp.cN_nn ratR ratO RootLow.o1 a
  refine ratO.mul_nonneg _ _ (pc_nn _ (cr_pos 4 μ hμ) r) (pc_nn _ (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hμ.1 (ratO.mul_nonneg _ _ ca ca)) ?_)) a)
  generalize ratR.mul μ (ratR.mul (cN ratR a) (cN ratR a)) = z
  lib_ring

include hs o cm hN hb hM hp hq in
/-- **the box from above** -/
theorem high_box (μ μ' : Q) (hμ : Pos ratR ratO μ) (m0 : ratO.le ratR.zero μ') (h : ratO.le (ratR.mul μ' (Cm 4 a)) μ) (DW : PD (r + a)) (hW : Is (r + a) DW (Ws U R 4 (r + a) κ κ' μ)) (DH : PD b)
    (hH : Is b DH (fun B => ratR.add (cB (s := s) U 4 (Bf a κ' (fun i y => σ ((r + a) * i + y)) B)) (ratR.mul μ' (su 4 (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i)))))) :
    ratO.le (pd b DH) (ratR.mul (ratR.mul (Ch r a μ) (Ch r a μ)) (ratR.mul (pd (r + a) DW) (pd (r + a) DW))) := by
  obtain ⟨DL, hL⟩ := dl_ex hs U R o 4 r a b κ κ' hN σ t1 t2 hb p hp
  have h1 := GaugeUp.up_box hs U R o cm r a b κ κ' hN σ t1 t2 hb hM p hp μ μ' (masses hs U R o 4 r a b κ κ' hN σ t1 t2 hb p hp hq μ μ' m0 h) DW hW DL hL DH hH
  have h2 := dl_w hs U R o 4 r a b κ κ' hN σ t1 t2 hb p hp hq μ hμ DW hW DL hL
  refine high _ (pd a DL) _ _ (pd_pos _ _ hW.1) (pd_nn b DH hH.1) (pd_nn a DL hL.1) (ch_nn r a μ hμ) h1 (ratO.le_trans _ _ _ h2 (R2aAbs.leq ratR ratO _ _ ?_))
  exact (ratR.mul_assoc _ _ _).symm
end

end GaugeTwo
#print axioms GaugeTwo.sq_le
#print axioms GaugeTwo.high
#print axioms GaugeTwo.twice
#print axioms GaugeTwo.ch_nn
#print axioms GaugeTwo.high_box
