/-
  ym/SmoothDec — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14v1): the decay of the smoothing S = 1 − h T for a symmetric operator T with T ≥ 0 and 1 − h T ≥ 0.
    tel     a sequence whose decrements do not grow: (n + 1) u(m + n) ≤ s(m)
    one     **(n + 1) h a · T Sⁿ a ≤ a · a**
    two     **(n + 1)² h² (T a) · S²ⁿ (T a) ≤ a · a**
    curl    **for T = B* B:  (2n + 1) h Σ_p (B_p · Sⁿ a)² ≤ a · a**, so the curvature of a field smoothed n times loses the factor 1 / (2n + 1) against the field itself
  For the covariant curl of ym/CurlOp at a fixed configuration the hypotheses hold by CurlOp.opC and CurlOp.gap, for every configuration.  The bound is by the field a, not by its curvature, and it
  is for one configuration; the change of the operator with the configuration is not treated.  DefClos.FamB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GramOp

namespace SmoothDec

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss CubeMono NeuField
open SU2Char (cN)

/-- **a sum of decrements** -/
theorem tel (s u : Nat → Q) (hs : ∀ k, s (k + 1) = ratR.add (s k) (ratR.neg (u k))) (hu : ∀ k, ratO.le (u (k + 1)) (u k)) (s0 : ∀ k, ratO.le ratR.zero (s k)) (m n : Nat) :
    ratO.le (ratR.mul (cN ratR (n + 1)) (u (m + n))) (s m) := by
  have k : ∀ n, ratO.le (ratR.add (ratR.mul (cN ratR (n + 1)) (u (m + n))) (s (m + n + 1))) (s m) := fun n => by
    induction n with
    | zero =>
      refine R2aAbs.leq ratR ratO _ _ ?_
      show ratR.add (ratR.mul (ratR.add ratR.one ratR.zero) (u m)) (s (m + 1)) = s m
      rw [hs m]
      generalize u m = x
      generalize s m = y
      lib_ring
    | succ n ih =>
      refine ratO.le_trans _ _ _ ?_ ih
      have t := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO LimLe.one_pos.1 (n + 1)) (UVRec.to_sub ratR ratO _ _ (hu (m + n)))
      refine of_cert ratR ratO _ _ _ t ?_
      show ratR.add _ (ratR.neg (ratR.add (ratR.mul (ratR.add ratR.one (cN ratR (n + 1))) (u (m + n + 1))) (s (m + n + 1 + 1)))) = _
      rw [hs (m + n + 1)]
      generalize u (m + n + 1) = x
      generalize s (m + n + 1) = y
      generalize u (m + n) = z
      generalize cN ratR (n + 1) = c
      lib_ring
  refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (s0 (m + n + 1)) ?_) (k n)
  generalize ratR.mul (cN ratR (n + 1)) (u (m + n)) = x
  lib_ring

variable {A : Type} (L : List A) (T : (A → Q) → A → Q) (H : Op L T) (h : Q) (h0 : ratO.le ratR.zero h)
  (P : ∀ x, ratO.le ratR.zero (ip L x (S1 T h x))) (p : ∀ x, ratO.le ratR.zero (ip L x (T x)))

/-- the three sequences -/
def q0 (a : A → Q) (k : Nat) : Q := ip L a (pw T h a k)
def q1 (a : A → Q) (k : Nat) : Q := ratR.mul h (ip L a (pw T h (T a) k))
def q2 (a : A → Q) (k : Nat) : Q := ratR.mul h (ratR.mul h (ip L (T a) (pw T h (T a) k)))

theorem st (x y : A → Q) (k : Nat) : ip L x (pw T h y (k + 1)) = ratR.add (ip L x (pw T h y k)) (ratR.neg (ratR.mul h (ip L x (T (pw T h y k))))) := by
  show ip L x (fun i => ratR.add (pw T h y k i) (ratR.mul (ratR.neg h) (T (pw T h y k) i))) = _
  rw [ip_ad, ip_c]
  generalize ip L x (T (pw T h y k)) = u
  generalize ip L x (pw T h y k) = v
  lib_ring

include H in
theorem s01 (a : A → Q) (k : Nat) : q0 L T h a (k + 1) = ratR.add (q0 L T h a k) (ratR.neg (q1 L T h a k)) := by
  unfold q0 q1
  rw [st, ip_cg L a a (T (pw T h a k)) (pw T h (T a) k) (fun _ => rfl) (fun i => (pw_T L T H h a k i).symm)]

include H in
theorem s12 (a : A → Q) (k : Nat) : q1 L T h a (k + 1) = ratR.add (q1 L T h a k) (ratR.neg (q2 L T h a k)) := by
  unfold q1 q2
  rw [st, ← H.sa]
  generalize ip L (T a) (pw T h (T a) k) = u
  generalize ip L a (pw T h (T a) k) = v
  lib_ring

include H P in
theorem n0 (a : A → Q) (k : Nat) : ratO.le ratR.zero (q0 L T h a k) := by
  unfold q0
  rw [ip_sy]
  exact pw_nn L T H h P a k

include H P h0 in
theorem n2 (a : A → Q) (k : Nat) : ratO.le ratR.zero (q2 L T h a k) := by
  unfold q2
  rw [ip_sy]
  exact ratO.mul_nonneg _ _ h0 (ratO.mul_nonneg _ _ h0 (pw_nn L T H h P (T a) k))

include H P h0 in
theorem d1 (a : A → Q) (k : Nat) : ratO.le (q1 L T h a (k + 1)) (q1 L T h a k) := by
  rw [s12 L T H h a k]
  refine of_cert ratR ratO _ _ _ (n2 L T H h h0 P a k) ?_
  generalize q1 L T h a k = x
  lib_ring

include H P h0 p in
theorem n1 (a : A → Q) (k : Nat) : ratO.le ratR.zero (q1 L T h a k) := by
  obtain ⟨n, e | e⟩ := par k
  · rw [e]
    exact ratO.mul_nonneg _ _ h0 (rem L T H h p a n)
  · refine ratO.le_trans _ _ _ ?_ (d1 L T H h h0 P a k)
    rw [e, show n + n + 1 + 1 = (n + 1) + (n + 1) by lib_nat]
    exact ratO.mul_nonneg _ _ h0 (rem L T H h p a (n + 1))

include H P h0 p in
theorem d2 (a : A → Q) (k : Nat) : ratO.le (q2 L T h a (k + 1)) (q2 L T h a k) := by
  have e : q2 L T h a (k + 1) = ratR.add (q2 L T h a k) (ratR.neg (ratR.mul h (ratR.mul h (q1 L T h (T a) k)))) := by
    unfold q1 q2
    rw [st, ip_cg L (T a) (T a) (T (pw T h (T a) k)) (pw T h (T (T a)) k) (fun _ => rfl) (fun i => (pw_T L T H h (T a) k i).symm)]
    generalize ip L (T a) (pw T h (T (T a)) k) = u
    generalize ip L (T a) (pw T h (T a) k) = v
    lib_ring
  rw [e]
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ h0 (ratO.mul_nonneg _ _ h0 (n1 L T H h h0 P p (T a) k))) ?_
  generalize q2 L T h a k = x
  lib_ring

include H P h0 in
/-- **the energy after n steps** -/
theorem one (a : A → Q) (n : Nat) : ratO.le (ratR.mul (cN ratR (n + 1)) (ratR.mul h (ip L a (pw T h (T a) n)))) (ip L a a) := by
  have k := tel (q0 L T h a) (q1 L T h a) (s01 L T H h a) (d1 L T H h h0 P a) (n0 L T H h P a) 0 n
  rw [Nat.zero_add] at k
  exact k

include H P h0 p in
/-- **the square of the gradient after n steps** -/
theorem two (a : A → Q) (n : Nat) :
    ratO.le (ratR.mul (ratR.mul (cN ratR (n + 1)) (cN ratR (n + 1))) (ratR.mul h (ratR.mul h (ip L (T a) (pw T h (T a) (n + n)))))) (ip L a a) := by
  have k := tel (q1 L T h a) (q2 L T h a) (s12 L T H h a) (d2 L T H h h0 P p a) (n1 L T H h h0 P p a) n n
  have c := B2Box.cN_nn ratR ratO LimLe.one_pos.1 (n + 1)
  have m := ratO.mul_nonneg _ _ c (UVRec.to_sub ratR ratO _ _ k)
  refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ m ?_) (one L T H h h0 P a n)
  show ratR.add (ratR.mul (cN ratR (n + 1)) (q1 L T h a n)) (ratR.neg (ratR.mul (ratR.mul (cN ratR (n + 1)) (cN ratR (n + 1))) (q2 L T h a (n + n)))) = _
  generalize cN ratR (n + 1) = x
  generalize q1 L T h a n = y
  generalize q2 L T h a (n + n) = z
  lib_ring

include H in
theorem s1_cg (x y : A → Q) (e : ∀ i, x i = y i) (i : A) : S1 T h x i = S1 T h y i := by
  show ratR.add (x i) (ratR.mul (ratR.neg h) (T x i)) = ratR.add (y i) (ratR.mul (ratR.neg h) (T y i))
  rw [e i, H.cg x y e i]

include H in
/-- the powers commute with one step -/
theorem comm (y : A → Q) : ∀ j i, pw T h (S1 T h y) j i = S1 T h (pw T h y j) i
  | 0, _ => rfl
  | j + 1, i => s1_cg L T H h _ _ (comm y j) i

section
variable {B : Type} (R : List B) (m : B → A → Q) (PB : ∀ x, ratO.le ratR.zero (ip L x (S1 (GramOp.T L R m) h x)))

include h0 PB in
/-- **the curvature of the smoothed field** -/
theorem curl (a : A → Q) (n : Nat) :
    ratO.le (ratR.mul (cN ratR (n + n + 1)) (ratR.mul h (sm ratR (fun p => ratR.mul (ip L (m p) (pw (GramOp.T L R m) h a n)) (ip L (m p) (pw (GramOp.T L R m) h a n))) R))) (ip L a a) := by
  have H := GramOp.op L R m
  have k := one L (GramOp.T L R m) H h h0 PB a (n + n)
  have e : sm ratR (fun p => ratR.mul (ip L (m p) (pw (GramOp.T L R m) h a n)) (ip L (m p) (pw (GramOp.T L R m) h a n))) R = ip L a (pw (GramOp.T L R m) h (GramOp.T L R m a) (n + n)) := by
    rw [← GramOp.quad L R m]
    have e1 : ip L (pw (GramOp.T L R m) h a n) (GramOp.T L R m (pw (GramOp.T L R m) h a n)) = ip L (pw (GramOp.T L R m) h a n) (pw (GramOp.T L R m) h (GramOp.T L R m a) n) :=
      ip_cg L _ _ _ _ (fun _ => rfl) (fun i => (pw_T L _ H h a n i).symm)
    have e2 : ∀ (j : Nat) (x y : A → Q), ip L (pw (GramOp.T L R m) h x j) y = ip L x (pw (GramOp.T L R m) h y j) := fun j => by
      induction j with
      | zero => exact fun _ _ => rfl
      | succ j ih =>
        intro x y
        show ip L (S1 (GramOp.T L R m) h (pw (GramOp.T L R m) h x j)) y = ip L x (S1 (GramOp.T L R m) h (pw (GramOp.T L R m) h y j))
        rw [s1_sa L _ H h, ih]
        exact ip_cg L _ _ _ _ (fun _ => rfl) (comm L _ H h y j)
    have e3 : ∀ j i, pw (GramOp.T L R m) h (pw (GramOp.T L R m) h (GramOp.T L R m a) n) j i = pw (GramOp.T L R m) h (GramOp.T L R m a) (n + j) i := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih => exact fun i => s1_cg L _ H h _ _ ih i
    rw [e1, e2, ip_cg L a a _ _ (fun _ => rfl) (e3 n)]
  rw [e]
  exact k
end

end SmoothDec
#print axioms SmoothDec.tel
#print axioms SmoothDec.st
#print axioms SmoothDec.s01
#print axioms SmoothDec.s12
#print axioms SmoothDec.n0
#print axioms SmoothDec.n2
#print axioms SmoothDec.d1
#print axioms SmoothDec.n1
#print axioms SmoothDec.d2
#print axioms SmoothDec.one
#print axioms SmoothDec.two
#print axioms SmoothDec.s1_cg
#print axioms SmoothDec.comm
#print axioms SmoothDec.curl
