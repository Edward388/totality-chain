/-
  ym/PlaqSix — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14r): the moments of one plaquette in each of the six planes.
    Mm       the inequality (β^m / m!) ⟨(1 − w)^m⟩ ≤ ((κ + 1)²)^16 Z in the limit, for the insertion Dq of ym/GridLst
    m01      ym/PlaqMom.mom in this form
    m02, m12, m03, m13, m23   **the other five planes**, by the exchanges of the directions
    six      **every plane has a site of the box at which the inequality holds**, with the same constants, for all boxes whose sides are powers of two and at least 2
  BandPlaq.PlaqB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PlaqMom

namespace PlaqSix

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct TrFlux LimLe GSeq
open TwistBox (St pls)
open LinkIntegral (pwR)
open SU2Char (cN)
open BoxDbl (b2)
open FluxSwap (s0 s0_ab)
open ChessWord (p2)
open ChessEvn (qe qe_cl)
open ChessTop (cc)
open PlaqMom (bd_c mom)
open GridLst
open ChessFour (h01 a0 a1)

/-- a side: a power of two, at least 2 -/
def Sd (a : Nat) : Prop := ∃ k, p2 k + p2 k = a + 1

theorem sd_2 (a : Nat) (h : Sd a) : 1 < a + 1 := by
  obtain ⟨k, h⟩ := h
  obtain ⟨r, e⟩ := ChessWord.p2_s k
  rw [← h, e, show r + 1 + (r + 1) = 1 + 1 + (r + r) by lib_nat]
  exact Nat.le_add_right _ _

section
variable (g : Q) (m κ : Nat)

/-- **the inequality for a grid** -/
def Mm (s : St) (X Y Z T : List Nat) (p : Nat × Nat) : Prop :=
  Le (fun q => ratR.mul (cc (b2 g) m) (Dq g s (gr m X Y Z T p) q)) (fun q => ratR.mul (pwR ratR (cN ratR ((κ + 1) * (κ + 1))) 16) (Dq g s [] q))

theorem mm_cg (s s' : St) (X Y Z T X' Y' Z' T' : List Nat) (p p' : Nat × Nat) (h : Mm g m κ s' X' Y' Z' T' p')
    (e : ∀ q, Dq g s (gr m X Y Z T p) q = Dq g s' (gr m X' Y' Z' T' p') q) (e0 : ∀ q, Dq g s [] q = Dq g s' [] q) : Mm g m κ s X Y Z T p :=
  ChessChn.le_cg _ _ _ _ h (fun q => congrArg (ratR.mul _) (e q)) (fun q => congrArg (ratR.mul _) (e0 q))

variable (hg : ratO.le ratR.zero g) (hκ : ratO.le (ratR.mul (b2 g) (cN ratR 96)) (cN ratR κ))

include hg hκ in
/-- **the plane (0, 1)** -/
theorem m01 (a b c d : Nat) (ha : Sd a) (hb : Sd b) (hc : Sd c) (hd : Sd d) : Mm g m κ (a + 1, b + 1, c + 1, d + 1) [0] [0] [1] [1] (0, 1) := by
  have hs : GSeq.Big (a + 1, b + 1, c + 1, d + 1) := ⟨sd_2 a ha, sd_2 b hb, sd_2 c hc, sd_2 d hd⟩
  obtain ⟨ka, ha⟩ := ha
  obtain ⟨kb, hb⟩ := hb
  obtain ⟨kc, hc⟩ := hc
  obtain ⟨kd, hd⟩ := hd
  have h := mom g hg m a b c d (ka + 1) (kb + 1) kc kd ha hb hc hd hs κ hκ
  have o := ok_gr m (a + 1) (b + 1) (c + 1) (d + 1) [0] [0] [1] [1] (0, 1) (a0 a) (a0 b) (a1 c kc hc) (a1 d kd hd) h01
  have o0 : ObsSwap.OkS (bx (a + 1, b + 1, c + 1) d) [] := fun _ h => nomatch h
  have e1 := eq_le _ _ (qe_cl (a + 1, b + 1, c + 1) d g s0 hg s0_ab _ o)
  have e2 := eq_ge _ _ (qe_cl (a + 1, b + 1, c + 1) d g s0 hg s0_ab _ o0)
  have c0 : ratO.le ratR.zero (cc (b2 g) m) := ratO.mul_nonneg _ _ (ExpRat.cfQ_nn m) (ExpBump.pw0 _ (BoxDbl.b2_nn g hg) m)
  have c1 := ExpBump.pw0 _ (SU2CharExp.cN_nn ratR ratO ExpBump.o1 ((κ + 1) * (κ + 1))) 16
  have f1 := le_mul _ _ (fun _ => cc (b2 g) m) (bd_c _ c0) (fun _ => c0) e1
  have f2 := le_mul _ _ (fun _ => pwR ratR (cN ratR ((κ + 1) * (κ + 1))) 16) (bd_c _ c1) (fun _ => c1) e2
  exact ChessChn.le_cg _ _ _ _ (le_tran _ _ _ f1 (le_tran _ _ _ h f2)) (fun q => congrArg (ratR.mul _) (in_dq (a + 1, b + 1, c + 1) d g _ o q).symm)
    (fun q => congrArg (ratR.mul _) (in_dq (a + 1, b + 1, c + 1) d g _ o0 q).symm)

theorem sa0 (a : Nat) : Al [0] (a + 1) := a0 a
theorem sa1 (a : Nat) (h : Sd a) : Al [1] (a + 1) := by
  obtain ⟨k, h⟩ := h
  exact a1 a k h

theorem i02 : (0, 2) ∈ pls := ChessFour.h02
theorem i03 : (0, 3) ∈ pls := ChessFour.h03
theorem i13 : (1, 3) ∈ pls := ChessFour.h13
theorem i23 : (2, 3) ∈ pls := ChessFour.h23
theorem i12 : (1, 2) ∈ pls := .tail _ (.tail _ (.tail _ (.head _)))

include hg hκ in
theorem m02 (a b c d : Nat) (ha : Sd a) (hb : Sd b) (hc : Sd c) (hd : Sd d) : Mm g m κ (a + 1, b + 1, c + 1, d + 1) [0] [1] [0] [1] (0, 2) :=
  mm_cg g m κ _ _ _ _ _ _ _ _ _ _ _ _ (m01 g m κ hg hκ a c b d ha hc hb hd) (sw12 g m _ _ _ _ [0] [1] [0] [1] (0, 2) (sa0 a) (sa1 b hb) (sa0 c) (sa1 d hd) i02) (nl12 g _ _ _ _)

include hg hκ in
theorem m12 (a b c d : Nat) (ha : Sd a) (hb : Sd b) (hc : Sd c) (hd : Sd d) : Mm g m κ (a + 1, b + 1, c + 1, d + 1) [1] [0] [0] [1] (1, 2) :=
  mm_cg g m κ _ _ _ _ _ _ _ _ _ _ _ _ (m02 g m κ hg hκ b a c d hb ha hc hd) (sw01 g m _ _ _ _ [1] [0] [0] [1] (1, 2) (sa1 a ha) (sa0 b) (sa0 c) (sa1 d hd) i12) (nl01 g _ _ _ _)

include hg hκ in
theorem m03 (a b c d : Nat) (ha : Sd a) (hb : Sd b) (hc : Sd c) (hd : Sd d) : Mm g m κ (a + 1, b + 1, c + 1, d + 1) [0] [1] [1] [0] (0, 3) :=
  mm_cg g m κ _ _ _ _ _ _ _ _ _ _ _ _ (m02 g m κ hg hκ a b d c ha hb hd hc) (sw23 g m _ _ _ _ [0] [1] [1] [0] (0, 3) (sa0 a) (sa1 b hb) (sa1 c hc) (sa0 d) i03) (nl23 g _ _ _ _)

include hg hκ in
theorem m13 (a b c d : Nat) (ha : Sd a) (hb : Sd b) (hc : Sd c) (hd : Sd d) : Mm g m κ (a + 1, b + 1, c + 1, d + 1) [1] [0] [1] [0] (1, 3) :=
  mm_cg g m κ _ _ _ _ _ _ _ _ _ _ _ _ (m12 g m κ hg hκ a b d c ha hb hd hc) (sw23 g m _ _ _ _ [1] [0] [1] [0] (1, 3) (sa1 a ha) (sa0 b) (sa1 c hc) (sa0 d) i13) (nl23 g _ _ _ _)

include hg hκ in
theorem m23 (a b c d : Nat) (ha : Sd a) (hb : Sd b) (hc : Sd c) (hd : Sd d) : Mm g m κ (a + 1, b + 1, c + 1, d + 1) [1] [1] [0] [0] (2, 3) :=
  mm_cg g m κ _ _ _ _ _ _ _ _ _ _ _ _ (m13 g m κ hg hκ a c b d ha hc hb hd) (sw12 g m _ _ _ _ [1] [1] [0] [0] (2, 3) (sa1 a ha) (sa1 b hb) (sa0 c) (sa0 d) i23) (nl12 g _ _ _ _)

include hg hκ in
/-- **all six planes** -/
theorem six (a b c d : Nat) (ha : Sd a) (hb : Sd b) (hc : Sd c) (hd : Sd d) (p : Nat × Nat) (hp : p ∈ pls) :
    ∃ x y z t, x < a + 1 ∧ y < b + 1 ∧ z < c + 1 ∧ t < d + 1 ∧ Mm g m κ (a + 1, b + 1, c + 1, d + 1) [x] [y] [z] [t] p := by
  have z0 : ∀ n, 0 < n + 1 := fun n => Nat.succ_pos n
  refine GBox.all6 (fun p => ∃ x y z t, x < a + 1 ∧ y < b + 1 ∧ z < c + 1 ∧ t < d + 1 ∧ Mm g m κ (a + 1, b + 1, c + 1, d + 1) [x] [y] [z] [t] p) ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · exact ⟨0, 0, 1, 1, z0 a, z0 b, sd_2 c hc, sd_2 d hd, m01 g m κ hg hκ a b c d ha hb hc hd⟩
  · exact ⟨0, 1, 0, 1, z0 a, sd_2 b hb, z0 c, sd_2 d hd, m02 g m κ hg hκ a b c d ha hb hc hd⟩
  · exact ⟨0, 1, 1, 0, z0 a, sd_2 b hb, sd_2 c hc, z0 d, m03 g m κ hg hκ a b c d ha hb hc hd⟩
  · exact ⟨1, 0, 0, 1, sd_2 a ha, z0 b, z0 c, sd_2 d hd, m12 g m κ hg hκ a b c d ha hb hc hd⟩
  · exact ⟨1, 0, 1, 0, sd_2 a ha, z0 b, sd_2 c hc, z0 d, m13 g m κ hg hκ a b c d ha hb hc hd⟩
  · exact ⟨1, 1, 0, 0, sd_2 a ha, sd_2 b hb, z0 c, z0 d, m23 g m κ hg hκ a b c d ha hb hc hd⟩
end

end PlaqSix
#print axioms PlaqSix.sd_2
#print axioms PlaqSix.mm_cg
#print axioms PlaqSix.m01
#print axioms PlaqSix.sa0
#print axioms PlaqSix.sa1
#print axioms PlaqSix.i02
#print axioms PlaqSix.i03
#print axioms PlaqSix.i13
#print axioms PlaqSix.i23
#print axioms PlaqSix.i12
#print axioms PlaqSix.m02
#print axioms PlaqSix.m12
#print axioms PlaqSix.m03
#print axioms PlaqSix.m13
#print axioms PlaqSix.m23
#print axioms PlaqSix.six
