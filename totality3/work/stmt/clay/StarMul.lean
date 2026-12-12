/-
  stmt/clay/StarMul — T45C-g7a step 1: the conjugate transpose reverses products of the formal coordinate matrices
  of stmt/clay/GaugeGrp, at the level of evaluations:
      (A B)* = B* A*   entrywise, real and imaginary parts.
    sumR_congr   termwise equal evaluations give equal evaluations of sumR
    neg_sumR     −Σ f = Σ (−f) under evaluation
    star_mul     the identity above
  Used for the invariance of a Haar integral under U ↦ U* (g7a, reflection positivity).
  Lean 4 core only, proofs by hand, no axioms.
-/
import stmt.clay.GaugeGrpLem

namespace Open.YangMillsC.StarMul

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem LibRing

theorem sumR_congr (ρ : Nat → Q) (f g : Nat → MP) (h : ∀ k, evP ρ (f k) = evP ρ (g k)) :
    ∀ n, evP ρ (sumR f n) = evP ρ (sumR g n)
  | 0 => rfl
  | n + 1 => by
    show evP ρ (mpAdd (sumR f n) (f n)) = evP ρ (mpAdd (sumR g n) (g n))
    rw [evP_add, evP_add, sumR_congr ρ f g h n, h n]

theorem neg_sumR (ρ : Nat → Q) (f : Nat → MP) :
    ∀ n, evP ρ (mpNeg (sumR f n)) = evP ρ (sumR (fun k => mpNeg (f k)) n)
  | 0 => by
    rw [evP_neg]
    show ratR.neg ratR.zero = ratR.zero
    lib_ring
  | n + 1 => by
    show evP ρ (mpNeg (mpAdd (sumR f n) (f n))) = evP ρ (mpAdd (sumR (fun k => mpNeg (f k)) n) (mpNeg (f n)))
    rw [evP_neg, evP_add, evP_add, ← neg_sumR ρ f n, evP_neg, evP_neg]
    generalize evP ρ (sumR f n) = a
    generalize evP ρ (f n) = b
    show ratR.neg (ratR.add a b) = ratR.add (ratR.neg a) (ratR.neg b)
    lib_ring

theorem t_re (ρ : Nat → Q) (a1 a2 b1 b2 : MP) :
    evP ρ (mpSub (mpMul a1 b1) (mpMul a2 b2)) = evP ρ (mpSub (mpMul b1 a1) (mpMul (mpNeg b2) (mpNeg a2))) := by
  rw [evP_sub, evP_sub, evP_mul, evP_mul, evP_mul, evP_mul, evP_neg, evP_neg]
  generalize evP ρ a1 = x1
  generalize evP ρ a2 = x2
  generalize evP ρ b1 = y1
  generalize evP ρ b2 = y2
  show ratR.add (ratR.mul x1 y1) (ratR.neg (ratR.mul x2 y2)) =
    ratR.add (ratR.mul y1 x1) (ratR.neg (ratR.mul (ratR.neg y2) (ratR.neg x2)))
  lib_ring

theorem t_im (ρ : Nat → Q) (a1 a2 b1 b2 : MP) :
    evP ρ (mpNeg (mpAdd (mpMul a1 b2) (mpMul a2 b1))) = evP ρ (mpAdd (mpMul b1 (mpNeg a2)) (mpMul (mpNeg b2) a1)) := by
  rw [evP_neg, evP_add, evP_add, evP_mul, evP_mul, evP_mul, evP_mul, evP_neg, evP_neg]
  generalize evP ρ a1 = x1
  generalize evP ρ a2 = x2
  generalize evP ρ b1 = y1
  generalize evP ρ b2 = y2
  show ratR.neg (ratR.add (ratR.mul x1 y2) (ratR.mul x2 y1)) =
    ratR.add (ratR.mul y1 (ratR.neg x2)) (ratR.mul (ratR.neg y2) x1)
  lib_ring

/-- **(A B)* = B* A*** (evaluations of the real and imaginary parts of every entry) -/
theorem star_mul (N : Nat) (A B : CM) (i j : Nat) (ρ : Nat → Q) :
    evP ρ ((cmStar (cmMul N A B)) i j).1 = evP ρ ((cmMul N (cmStar B) (cmStar A)) i j).1 ∧
      evP ρ ((cmStar (cmMul N A B)) i j).2 = evP ρ ((cmMul N (cmStar B) (cmStar A)) i j).2 := by
  constructor
  · show evP ρ (sumR (fun k => mpSub (mpMul (A j k).1 (B k i).1) (mpMul (A j k).2 (B k i).2)) N) =
      evP ρ (sumR (fun k => mpSub (mpMul (B k i).1 (A j k).1) (mpMul (mpNeg (B k i).2) (mpNeg (A j k).2))) N)
    exact sumR_congr ρ _ _ (fun k => t_re ρ (A j k).1 (A j k).2 (B k i).1 (B k i).2) N
  · show evP ρ (mpNeg (sumR (fun k => mpAdd (mpMul (A j k).1 (B k i).2) (mpMul (A j k).2 (B k i).1)) N)) =
      evP ρ (sumR (fun k => mpAdd (mpMul (B k i).1 (mpNeg (A j k).2)) (mpMul (mpNeg (B k i).2) (A j k).1)) N)
    rw [neg_sumR]
    exact sumR_congr ρ _ _ (fun k => t_im ρ (A j k).1 (A j k).2 (B k i).1 (B k i).2) N

end Open.YangMillsC.StarMul

#print axioms Open.YangMillsC.StarMul.sumR_congr
#print axioms Open.YangMillsC.StarMul.neg_sumR
#print axioms Open.YangMillsC.StarMul.t_re
#print axioms Open.YangMillsC.StarMul.t_im
#print axioms Open.YangMillsC.StarMul.star_mul
