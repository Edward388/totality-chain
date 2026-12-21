/-
  lib/acc/AccAffBij.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3c, step c3b):
  affine maps of points are bijections. Over a finite field (FFData), for a base point b and a nonzero scalar c,
  aff b c h is the point with coordinates b_i + c h_i (length of h). It is injective (aff_inj, cancel with the
  inverse invF c), keeps the list of all points polysL els k (aff_mem), and is onto it (aff_onto, with the inverse map
  affInv). So counting a test at the points b + c h over all h equals counting it over all points (cnt_aff): a point
  of a random line with a fixed nonzero parameter is a uniformly random point.
    aff, affInv, len_aff, len_affInv, cancel_lin, aff_inj, aff_affInv, all_mem, aff_mem, aff_onto, cnt_aff
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCntPerm

namespace LibAccAffBij
open DetChain LibRing LibPoly LibKumTower LibAccFFInterp LibAccMajVote LibAccLineFit LibAccCntPerm

variable {R : Type} (F : FFData R)

/-- The point b + c h (coordinates of b read as zero when missing). -/
def aff (b : List R) (c : R) : List R → List R
  | [] => []
  | h :: hs => F.K.add (b.headD F.K.zero) (F.K.mul c h) :: aff b.tail c hs

/-- The inverse point (y − b) / c. -/
def affInv (b : List R) (c : R) : List R → List R
  | [] => []
  | y :: ys => F.K.mul (invF F c) (sub F.K y (b.headD F.K.zero)) :: affInv b.tail c ys

theorem len_aff : ∀ (b : List R) (c : R) (h : List R), (aff F b c h).length = h.length
  | _, _, [] => rfl
  | b, c, _ :: hs => congrArg (· + 1) (len_aff b.tail c hs)

theorem len_affInv : ∀ (b : List R) (c : R) (y : List R), (affInv F b c y).length = y.length
  | _, _, [] => rfl
  | b, c, _ :: ys => congrArg (· + 1) (len_affInv b.tail c ys)

theorem cancel_lin (b0 c u : R) (hc : c ≠ F.K.zero) :
    u = F.K.mul (invF F c) (sub F.K (F.K.add b0 (F.K.mul c u)) b0) := by
  have e : F.K.mul (invF F c) (sub F.K (F.K.add b0 (F.K.mul c u)) b0) = F.K.mul (F.K.mul (invF F c) c) u := by
    unfold sub; generalize invF F c = ic; lib_ring
  rw [e, invF_mul F c hc]
  lib_ring

theorem aff_inj (c : R) (hc : c ≠ F.K.zero) : ∀ (b x y : List R), aff F b c x = aff F b c y → x = y
  | _, [], [], _ => rfl
  | _, [], _ :: _, e => nomatch e
  | _, _ :: _, [], e => nomatch e
  | b, u :: x, v :: y, e => by
    have e1 := List.cons.inj e
    have hu := cancel_lin F (b.headD F.K.zero) c u hc
    have hv := cancel_lin F (b.headD F.K.zero) c v hc
    rw [e1.1] at hu
    rw [hu, ← hv, aff_inj c hc b.tail x y e1.2]

theorem aff_affInv (c : R) (hc : c ≠ F.K.zero) : ∀ (b y : List R), aff F b c (affInv F b c y) = y
  | _, [] => rfl
  | b, y :: ys => by
    show F.K.add (b.headD F.K.zero) (F.K.mul c (F.K.mul (invF F c) (sub F.K y (b.headD F.K.zero)))) ::
      aff F b.tail c (affInv F b.tail c ys) = y :: ys
    rw [aff_affInv c hc b.tail ys]
    refine congrArg (· :: ys) ?_
    have e : F.K.add (b.headD F.K.zero) (F.K.mul c (F.K.mul (invF F c) (sub F.K y (b.headD F.K.zero)))) =
        F.K.add (b.headD F.K.zero) (F.K.mul (F.K.mul (invF F c) c) (sub F.K y (b.headD F.K.zero))) := by
      generalize invF F c = ic; generalize b.headD F.K.zero = b0; lib_ring
    rw [e, invF_mul F c hc]
    unfold sub
    generalize b.headD F.K.zero = b0
    lib_ring

theorem all_mem : ∀ p : List R, p ∈ polysL F.els p.length := mem_polysL F.els F.comp

theorem aff_mem (b : List R) (c : R) (k : Nat) (x : List R) (hx : x ∈ polysL F.els k) :
    aff F b c x ∈ polysL F.els k := by
  have h1 := all_mem F (aff F b c x)
  rw [len_aff, len_polysL_mem F.els k x hx] at h1
  exact h1

theorem aff_onto (b : List R) (c : R) (hc : c ≠ F.K.zero) (k : Nat) (y : List R) (hy : y ∈ polysL F.els k) :
    ∃ x, x ∈ polysL F.els k ∧ aff F b c x = y := by
  refine ⟨affInv F b c y, ?_, aff_affInv F c hc b y⟩
  have h1 := all_mem F (affInv F b c y)
  rw [len_affInv, len_polysL_mem F.els k y hy] at h1
  exact h1

/-- **Counting at b + c h over all h equals counting over all points.** -/
theorem cnt_aff (t : List R → Bool) (b : List R) (c : R) (hc : c ≠ F.K.zero) (k : Nat) :
    cntB (fun h => t (aff F b c h)) (polysL F.els k) = cntB t (polysL F.els k) := by
  letI : DecidableEq R := F.dec
  exact cnt_bij t (aff F b c) (polysL F.els k) (dist_polysL F.els F.dist k)
    (fun x y e => aff_inj F c hc b x y e) (fun x hx => aff_mem F b c k x hx) (fun y hy => aff_onto F b c hc k y hy)

end LibAccAffBij

#print axioms LibAccAffBij.len_aff
#print axioms LibAccAffBij.len_affInv
#print axioms LibAccAffBij.cancel_lin
#print axioms LibAccAffBij.aff_inj
#print axioms LibAccAffBij.aff_affInv
#print axioms LibAccAffBij.all_mem
#print axioms LibAccAffBij.aff_mem
#print axioms LibAccAffBij.aff_onto
#print axioms LibAccAffBij.cnt_aff
