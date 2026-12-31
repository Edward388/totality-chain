/-
  ym/SliceAng — T45, CL1-b3 (Band0, step 47m-9b2, route d, part 97): the overlap of the kernel of a time slice at distant configurations, over the rationals.
    nrm      for v > 0 and δ > 0 there is a rational u > 0 with 1 − δ ≤ u² v ≤ 1
    ang      **for the kernel k of 2(m+1) steps of a symmetric kernel, k ≥ 0 and k(x,x) > 0: if on a path x_0, x_1, ... all neighbours have
             k(x_j,x_{j+1})² ≥ (1 − d) k(x_j,x_j) k(x_{j+1},x_{j+1}), 0 ≤ d ≤ 1, then for every δ > 0 with s = 1 − δ − (n+1)² (d + 2δ) ≥ 0
             k(x_0,x_{n+1})² ≥ s² k(x_0,x_0) k(x_{n+1},x_{n+1})**
  No roots and no choice: only the finitely many factors u for the points of the path are used.  The overlaps of neighbours are a HYPOTHESIS; to have them for
  the box with one bound of n² d for all sides is OPEN.  A fixed truncation of the action.  Lean 4 core only, no axioms.
-/
import ym.TwRoot
import ym.SliceTri

namespace SliceAng

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP SphPos SliceKer SliceTri
open SU2Char (cN)
open GaussLoss (tw)

/-- **a rational factor which nearly normalises** -/
theorem nrm (v δ : Q) (hv : YMChain.Pos ratR ratO v) (hd : YMChain.Pos ratR ratO δ) :
    ∃ u, ratO.le ratR.zero u ∧ ratO.le (ratR.add ratR.one (ratR.neg δ)) (ratR.mul (ratR.mul u u) v) ∧ ratO.le (ratR.mul (ratR.mul u u) v) ratR.one := by
  have w0 := inv_pos v hv
  have wv : ratR.mul v (invQ v) = ratR.one := mul_invQ v hv.2
  revert w0 wv
  generalize invQ v = w
  intro w0 wv
  have o1 : ratO.le ratR.zero ratR.one := GaussPos.one_nn ratR ratO
  have g1 : YMChain.Pos ratR ratO (ratR.add ratR.one w) := HomPos.pos_ge _ (UVRec.of_cert ratR ratO _ _ _ w0.1 (by lib_ring))
  have i0 := inv_pos _ g1
  have iv : ratR.mul (ratR.add ratR.one w) (invQ (ratR.add ratR.one w)) = ratR.one := mul_invQ _ g1.2
  revert i0 iv
  generalize invQ (ratR.add ratR.one w) = i
  intro i0 iv
  obtain ⟨r, hr, r1, r2⟩ := sqrt_near w (ratR.mul (ratR.mul δ w) i) w0 (HomPos.pos_mul _ _ (HomPos.pos_mul _ _ hd w0) i0)
  refine ⟨r, hr.1, ?_, ?_⟩
  · have a := ratO.mul_nonneg _ _ hv.1 (UVRec.to_sub ratR ratO _ _ r2)
    have b : ratO.le ratR.zero (ratR.add (ratR.add ratR.one w) (ratR.neg r)) := by
      have c := UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ r1) (SphPos.sq0 (ratR.add ratR.one (ratR.neg r)))) hr.1
      refine ratO.le_trans _ _ _ c (R2aAbs.leq ratR ratO _ _ ?_)
      lib_ring
    have c := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hd.1 i0.1) b
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a c) ?_
    have e : ratR.add (ratR.mul v (ratR.add (ratR.mul (ratR.mul (ratR.mul δ w) i) r) (ratR.neg (ratR.add w (ratR.neg (ratR.mul r r))))))
        (ratR.mul (ratR.mul δ i) (ratR.add (ratR.add ratR.one w) (ratR.neg r))) =
        ratR.add (ratR.add (ratR.mul (ratR.mul v w) (ratR.add (ratR.mul (ratR.mul δ i) r) (ratR.neg ratR.one))) (ratR.mul (ratR.mul r r) v))
          (ratR.add (ratR.mul δ (ratR.mul (ratR.add ratR.one w) i)) (ratR.neg (ratR.mul (ratR.mul δ i) r))) := by lib_ring
    rw [e, wv, iv]
    lib_ring
  · refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hv.1 (UVRec.to_sub ratR ratO _ _ r1)) ?_
    rw [← wv]
    lib_ring

/-- put a value in front -/
def cs (a : Q) (f : Nat → Q) : Nat → Q
  | 0 => a
  | k + 1 => f k

/-- finitely many choices -/
theorem fch : ∀ (n : Nat) (P : Nat → Q → Prop), (∀ k, ∃ a, P k a) → ∃ f : Nat → Q, ∀ k, k ≤ n → P k (f k)
  | 0, P, h => by
    obtain ⟨a, ha⟩ := h 0
    refine ⟨fun _ => a, fun k hk => ?_⟩
    cases k with
    | zero => exact ha
    | succ k => exact absurd hk (Nat.not_succ_le_zero k)
  | n + 1, P, h => by
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨f, hf⟩ := fch n (fun k => P (k + 1)) (fun k => h (k + 1))
    refine ⟨cs a f, fun k hk => ?_⟩
    cases k with
    | zero => exact ha
    | succ k => exact hf k (Nat.le_of_succ_le_succ hk)

/-- stop at n -/
def cl : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | n + 1, j + 1 => cl n j + 1

theorem cl_le : ∀ n j, cl n j ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, 0 => Nat.zero_le _
  | n + 1, j + 1 => Nat.succ_le_succ (cl_le n j)

theorem cl_self : ∀ n, cl n n = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (cl_self n)

theorem cl_step : ∀ n j, cl n (j + 1) = cl n j ∨ cl n (j + 1) = cl n j + 1
  | 0, _ => Or.inl rfl
  | 0 + 1, 0 => Or.inr rfl
  | n + 1 + 1, 0 => Or.inr rfl
  | n + 1, j + 1 => by
    cases cl_step n j with
    | inl h => exact Or.inl (congrArg (· + 1) h)
    | inr h => exact Or.inr (congrArg (· + 1) h)

/-- **the kernel of a slice at distant configurations** -/
theorem ang (S : Nat) (V : MP) (hV : Sy S V) (m : Nat) (k0 : ∀ x y : Pt S, ratO.le ratR.zero (Kr S (kp S V (m + m + 1)) x y))
    (kd : ∀ x : Pt S, YMChain.Pos ratR ratO (Kr S (kp S V (m + m + 1)) x x)) (p : Nat → Pt S) (d : Q) (d0 : ratO.le ratR.zero d) (d1 : ratO.le d ratR.one)
    (h : ∀ j, ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg d)) (ratR.mul (Kr S (kp S V (m + m + 1)) (p j) (p j)) (Kr S (kp S V (m + m + 1)) (p (j + 1)) (p (j + 1)))))
      (ratR.mul (Kr S (kp S V (m + m + 1)) (p j) (p (j + 1))) (Kr S (kp S V (m + m + 1)) (p j) (p (j + 1))))) (n : Nat) (δ : Q) (hd : YMChain.Pos ratR ratO δ) (hd1 : ratO.le δ ratR.one) (s : Q)
    (hs : s = ratR.add (ratR.add ratR.one (ratR.neg δ)) (ratR.neg (ratR.mul (ratR.mul (cN ratR (n + 1)) (cN ratR (n + 1))) (ratR.add d (ratR.add δ δ))))) (s0 : ratO.le ratR.zero s) :
    ratO.le (ratR.mul (ratR.mul s s) (ratR.mul (Kr S (kp S V (m + m + 1)) (p 0) (p 0)) (Kr S (kp S V (m + m + 1)) (p (n + 1)) (p (n + 1)))))
      (ratR.mul (Kr S (kp S V (m + m + 1)) (p 0) (p (n + 1))) (Kr S (kp S V (m + m + 1)) (p 0) (p (n + 1)))) := by
  have ps := ps3 S V hV m
  revert k0 kd h ps
  generalize Kr S (kp S V (m + m + 1)) = k
  intro k0 kd h ps
  obtain ⟨f, hf⟩ := fch (n + 1) (fun j u => ratO.le ratR.zero u ∧ ratO.le (ratR.add ratR.one (ratR.neg δ)) (ratR.mul (ratR.mul u u) (k (p j) (p j))) ∧ ratO.le (ratR.mul (ratR.mul u u) (k (p j) (p j))) ratR.one)
    (fun j => nrm _ δ (kd (p j)) hd)
  have o1 : ratO.le ratR.zero ratR.one := GaussPos.one_nn ratR ratO
  have t2 : YMChain.Pos ratR ratO (tw ratR) := HomPos.pos_ge _ (UVRec.of_cert ratR ratO _ _ _ o1 (by
    unfold tw
    lib_ring))
  have d1' := UVRec.to_sub ratR ratO _ _ d1
  have hd1' := UVRec.to_sub ratR ratO _ _ hd1
  have a := TwRoot.ovl ratR ratO (fun i j : Nat => k (p (cl (n + 1) i)) (p (cl (n + 1) j))) (fun i => f (cl (n + 1) i))
    (fun x y z a b c => ps (p (cl (n + 1) x)) (p (cl (n + 1) y)) (p (cl (n + 1) z)) a b c) δ
    (fun x => (hf _ (cl_le (n + 1) x)).2.1) (fun x => (hf _ (cl_le (n + 1) x)).2.2) (fun x => (hf _ (cl_le (n + 1) x)).1) (fun x y => k0 _ _)
    o1 (invQ (tw ratR)) (inv_pos _ t2).1 (mul_invQ _ t2.2) (fun j => j) d (ratR.add d (ratR.add δ δ)) (fun j => invQ (cN ratR (j + 1)))
    (fun j => (inv_pos _ (BallMass.cn1 j)).1) (fun j => (ratR.mul_comm _ _).trans (mul_invQ _ (BallMass.cn1 j).2)) d1' hd1' ?_ (fun j => ?_) n s hs s0
  · have e0 : cl (n + 1) 0 = 0 := rfl
    revert a
    show ratO.le (ratR.mul (ratR.mul s s) (ratR.mul (k (p (cl (n + 1) 0)) (p (cl (n + 1) 0))) (k (p (cl (n + 1) (n + 1))) (p (cl (n + 1) (n + 1))))))
      (ratR.mul (k (p (cl (n + 1) 0)) (p (cl (n + 1) (n + 1)))) (k (p (cl (n + 1) 0)) (p (cl (n + 1) (n + 1))))) → _
    rw [cl_self, e0]
    exact fun a => a
  · refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ d0 (UVRec.nn_add ratR ratO _ _ hd.1 hd.1)) (ratO.mul_nonneg _ _ d1' (ratO.mul_nonneg _ _ hd.1 hd.1))) ?_
    lib_ring
  · show ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg d)) (ratR.mul (k (p (cl (n + 1) j)) (p (cl (n + 1) j))) (k (p (cl (n + 1) (j + 1))) (p (cl (n + 1) (j + 1))))))
      (ratR.mul (k (p (cl (n + 1) j)) (p (cl (n + 1) (j + 1)))) (k (p (cl (n + 1) j)) (p (cl (n + 1) (j + 1)))))
    cases cl_step (n + 1) j with
    | inl e =>
      rw [e]
      generalize p (cl (n + 1) j) = x
      refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ d0 (ratO.mul_nonneg _ _ (k0 x x) (k0 x x))) ?_
      lib_ring
    | inr e =>
      rw [e]
      exact h _

end SliceAng
#print axioms SliceAng.nrm
#print axioms SliceAng.fch
#print axioms SliceAng.cl_le
#print axioms SliceAng.cl_self
#print axioms SliceAng.cl_step
#print axioms SliceAng.ang
