/-
  ym/ScaleSys — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15c): when a system of identities for the differences of the observables closes, with sums over many scales.
  d_k are the differences of the means and ν_k ≥ 0 weights, as in ym/LocClose.
    sum_b    a sum Σ m_t d(j_t) with |m_t| ≤ n_t is at most (Σ n_t ν(j_t)) M, when |d_j| ≤ ν_j M for all j
    wt       the weight 1/((n+1)(n+2)) of the scale n;  wt_sum: **Σ_(n<N) wt n ≤ 1 for every N**
    Row      an identity b d_k = s_k + Σ m_t d(j_t) + h Σ_(n<N) d(q n), where s_k is the part which is not a difference of the family, with |s_k| ≤ ν_k a, and the weight of q n is at most u wt n,
             and Σ n_t ν(j_t) + h u ≤ c ν_k
    cl       **if every observable of the family has such an identity, the system LocClose.Cl holds with the constants a and c, which do not contain the numbers N of the scales**
    fin      so b |d_k| ≤ 2 ν_k a when 2 c ≤ b and there is some bound of the family
  The sum over the scales is that of the terms of the second order in ym/CurvTel, N being the number of steps of the smoothing.  That the averages of these terms have differences with the weight wt n is NOT proved
  here; by hand it is the decay r^(−4), r² the number of steps.  DefClos.FamB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LocClose

namespace ScaleSys

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CurlOp LocClose
open YMChain (Pos)
open SU2Char (cN)

/-! ## the weights of the scales -/

/-- 1/(n+1) -/
def iv (n : Nat) : Q := invQ (cN ratR (n + 1))
/-- the weight of the scale n -/
def wt (n : Nat) : Q := ratR.mul (iv n) (iv (n + 1))
/-- the sum over n < N -/
def sN (f : Nat → Q) : Nat → Q
  | 0 => ratR.zero
  | n + 1 => ratR.add (sN f n) (f n)

theorem cn_0 (n : Nat) : ratO.le ratR.zero (cN ratR n) := B2Box.cN_nn ratR ratO LimLe.one_pos.1 n
theorem cn_p (n : Nat) : Pos ratR ratO (cN ratR (n + 1)) := LimLe.pos_add _ _ LimLe.one_pos (cn_0 n)
theorem iv_0 (n : Nat) : ratO.le ratR.zero (iv n) := (SphPos.inv_pos _ (cn_p n)).1
theorem iv_e (n : Nat) : ratR.mul (ratR.add ratR.one (cN ratR n)) (iv n) = ratR.one := mul_invQ _ (cn_p n).2
theorem wt_0 (n : Nat) : ratO.le ratR.zero (wt n) := ratO.mul_nonneg _ _ (iv_0 n) (iv_0 (n + 1))

/-- 1/(n+1) − 1/(n+2) -/
theorem wt_e (n : Nat) : ratR.add (iv (n + 1)) (wt n) = iv n := by
  have a := iv_e n
  have b : ratR.mul (ratR.add ratR.one (ratR.add ratR.one (cN ratR n))) (iv (n + 1)) = ratR.one := iv_e (n + 1)
  unfold wt
  generalize iv n = x at a ⊢
  generalize iv (n + 1) = y at b ⊢
  generalize cN ratR n = t at a b
  have c : ratR.add y (ratR.mul x y) = ratR.add (ratR.mul x (ratR.mul (ratR.add ratR.one (ratR.add ratR.one t)) y)) (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.add ratR.one t) x))) y) := by lib_ring
  rw [c, a, b]
  lib_ring

theorem wt_t : ∀ N, ratR.add (sN wt N) (iv N) = iv 0
  | 0 => ratR.zero_add _
  | N + 1 => by
    have a := wt_e N
    have b := wt_t N
    show ratR.add (ratR.add (sN wt N) (wt N)) (iv (N + 1)) = iv 0
    rw [← b, ← a]
    lib_ring

/-- **the sum of the weights** -/
theorem wt_sum (N : Nat) : ratO.le (sN wt N) ratR.one := by
  have o : iv 0 = ratR.one := by
    have a := iv_e 0
    have z : ratR.mul (ratR.add ratR.one (cN ratR 0)) (iv 0) = iv 0 := by
      show ratR.mul (ratR.add ratR.one ratR.zero) (iv 0) = iv 0
      generalize iv 0 = x
      lib_ring
    exact z.symm.trans a
  have t := wt_t N
  rw [o] at t
  refine of_cert ratR ratO _ _ _ (iv_0 N) ?_
  rw [← t]
  lib_ring

/-! ## the sums -/

section
variable {K : Type} (ν d : K → Q)

/-- Σ m d(j) and Σ n ν(j) over a list of (m, n, j) -/
def sd : List (Q × Q × K) → Q
  | [] => ratR.zero
  | t :: l => ratR.add (ratR.mul t.1 (d t.2.2)) (sd l)
def sv : List (Q × Q × K) → Q
  | [] => ratR.zero
  | t :: l => ratR.add (ratR.mul t.2.1 (ν t.2.2)) (sv l)

theorem ab_z (M : Q) : Ab ratR.zero (ratR.mul ratR.zero M) := by
  have e : ∀ x : Q, x = ratR.zero → ratO.le ratR.zero x := fun x h => by
    rw [h]
    exact ratO.le_refl _
  constructor
  · apply e
    lib_ring
  · apply e
    lib_ring

theorem ab_t (x y z : Q) (h : y = z) (k : Ab x y) : Ab x z := by
  rw [← h]
  exact k

/-- **a finite sum** -/
theorem sum_b (M : Q) (h : Bn ν d M) : ∀ l : List (Q × Q × K), (∀ t, t ∈ l → Ab t.1 t.2.1) → Ab (sd d l) (ratR.mul (sv ν l) M)
  | [], _ => ab_z M
  | t :: l, k => by
    have a := ab_add _ _ _ _ (ab_mul _ _ _ _ (k t (List.Mem.head _)) (h t.2.2)) (sum_b M h l (fun s hs => k s (List.Mem.tail _ hs)))
    refine ab_t _ _ _ ?_ a
    show _ = ratR.mul (ratR.add (ratR.mul t.2.1 (ν t.2.2)) (sv ν l)) M
    generalize ν t.2.2 = x
    generalize sv ν l = y
    generalize t.2.1 = z
    lib_ring

/-- **a sum over the scales** -/
theorem scl (M u : Q) (M0 : ratO.le ratR.zero M) (h : Bn ν d M) (q : Nat → K) (hq : ∀ n, ratO.le (ν (q n)) (ratR.mul u (wt n))) : ∀ N,
    Ab (sN (fun n => d (q n)) N) (ratR.mul (ratR.mul u (sN wt N)) M)
  | 0 => by
    refine ab_t _ _ _ ?_ (ab_z M)
    show _ = ratR.mul (ratR.mul u ratR.zero) M
    lib_ring
  | N + 1 => by
    have w : ratO.le (ratR.mul (ν (q N)) M) (ratR.mul (ratR.mul u (wt N)) M) := by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (hq N)) M0) ?_
      lib_ring
    have a := ab_add _ _ _ _ (scl M u M0 h q hq N) (ab_le _ _ _ (h (q N)) w)
    refine ab_t _ _ _ ?_ a
    show _ = ratR.mul (ratR.mul u (ratR.add (sN wt N) (wt N))) M
    generalize sN wt N = x
    generalize wt N = y
    lib_ring

/-- **the identity of one observable** -/
structure Row (a b c h : Q) (k : K) : Type where
  s : Q
  l : List (Q × Q × K)
  N : Nat
  q : Nat → K
  u : Q
  u0 : ratO.le ratR.zero u
  id : ratR.mul b (d k) = ratR.add s (ratR.add (sd d l) (ratR.mul h (sN (fun n => d (q n)) N)))
  hs : Ab s (ratR.mul (ν k) a)
  hl : ∀ t, t ∈ l → Ab t.1 t.2.1
  hq : ∀ n, ratO.le (ν (q n)) (ratR.mul u (wt n))
  hc : ratO.le (ratR.add (sv ν l) (ratR.mul h u)) (ratR.mul c (ν k))

/-- one identity -/
theorem one (a b c h : Q) (h0 : ratO.le ratR.zero h) (k : K) (r : Row ν d a b c h k) (M : Q) (M0 : ratO.le ratR.zero M) (hM : Bn ν d M) :
    Ab (ratR.mul b (d k)) (ratR.mul (ν k) (ratR.add a (ratR.mul c M))) := by
  have x := ab_add _ _ _ _ r.hs (ab_add _ _ _ _ (sum_b ν d M hM r.l r.hl) (ab_c h _ _ h0 (scl ν d M r.u M0 hM r.q r.hq r.N)))
  rw [← r.id] at x
  refine ab_le _ _ _ x ?_
  have p := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ r.hc) M0
  have w := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h0 r.u0) (UVRec.to_sub ratR ratO _ _ (wt_sum r.N))) M0
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p w) ?_
  generalize sN wt r.N = x
  generalize sv ν r.l = y
  generalize r.u = z
  generalize ν k = v
  lib_ring

/-- **the system** -/
theorem cl (a b c h : Q) (h0 : ratO.le ratR.zero h) (H : ∀ k, Row ν d a b c h k) : Cl ν d a b c := fun M M0 hM k => one ν d a b c h h0 k (H k) M M0 hM

/-- **the bound, free of the number of scales** -/
theorem fin (a b c h : Q) (h0 : ratO.le ratR.zero h) (n0 : ∀ k, ratO.le ratR.zero (ν k)) (a0 : ratO.le ratR.zero a) (hb : Pos ratR ratO b) (hc : ratO.le (ratR.add c c) b)
    (H : ∀ k, Row ν d a b c h k) (M : Q) (hM : Bn ν d M) (k : K) : Ab (ratR.mul b (d k)) (ratR.mul (ν k) (ratR.add a a)) :=
  LocClose.fin ν d a b c n0 a0 hb hc (cl ν d a b c h h0 H) M hM k
end

end ScaleSys
#print axioms ScaleSys.cn_0
#print axioms ScaleSys.cn_p
#print axioms ScaleSys.iv_0
#print axioms ScaleSys.iv_e
#print axioms ScaleSys.wt_0
#print axioms ScaleSys.wt_e
#print axioms ScaleSys.wt_t
#print axioms ScaleSys.wt_sum
#print axioms ScaleSys.ab_z
#print axioms ScaleSys.ab_t
#print axioms ScaleSys.sum_b
#print axioms ScaleSys.scl
#print axioms ScaleSys.one
#print axioms ScaleSys.cl
#print axioms ScaleSys.fin
