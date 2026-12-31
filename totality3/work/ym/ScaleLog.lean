/-
  ym/ScaleLog — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15e2): closed systems with sums over the scales when the weights fall only like 1/(n+1).
  By counting of powers the terms of the second order of the curvature are marginal in four dimensions: the weight 1/((n+1)(n+2)) of ym/ScaleSys is then too much to ask, and 1/(n+1) is what one expects.
    har      **Σ_(n<2^m) 1/(n+1) ≤ m + 1**
    Row      an identity as in ym/ScaleSys, with any weights w ≥ 0 of the scales and a bound W of their sum
    cl, fin  the system LocClose.Cl and its bound, with W in the condition for the constant c
    log      **with the weights u/(n+1) and at most 2^m steps the system closes if 2 c ≤ b, where c ν_k is at least Σ n_t ν(j_t) + h u (m + 1)**
  With b = 1 + β, 2^m the number of steps, of the order of L², the condition is that log L is at most a constant times β; this agrees with what was found by hand before.  That the observables of the lattice
  have these weights is NOT proved.  Boxes with larger log L stay out of reach of this route.  DefClos.FamB, Band0, OneCell and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FreeDec

namespace ScaleLog

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec CurlOp LocClose ScaleSys
open YMChain (Pos)
open SU2Char (cN)
open FreeDec (n2)

/-! ## the sum of 1/(n+1) -/

theorem iv_m (n : Nat) : ∀ k, ratO.le (iv (n + k)) (iv n)
  | 0 => ratO.le_refl _
  | k + 1 => by
    refine ratO.le_trans _ _ _ ?_ (iv_m n k)
    refine of_cert ratR ratO _ _ _ (wt_0 (n + k)) ?_
    have a := wt_e (n + k)
    show ratR.add (iv (n + k)) (ratR.neg (iv (n + k + 1))) = _
    rw [← a]
    lib_ring

/-- n further terms after the first n add at most 1 -/
theorem blk (n : Nat) : ratO.le (sN (fun e => iv (n + e)) n) ratR.one := by
  have a := PoinLine.s_mo (fun e => iv (n + e)) (fun _ => iv n) n (fun e _ => iv_m n e)
  rw [PoinLine.s_c] at a
  refine ratO.le_trans _ _ _ a ?_
  have b := iv_e n
  refine of_cert ratR ratO _ _ _ (iv_0 n) ?_
  rw [← b]
  generalize iv n = x
  generalize cN ratR n = c
  lib_ring

/-- **the sum up to 2^m** -/
theorem har : ∀ m, ratO.le (sN iv (n2 m)) (cN ratR (m + 1))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show ratR.add ratR.zero (iv 0) = ratR.add ratR.one ratR.zero
      have a := iv_e 0
      have b : ratR.mul (ratR.add ratR.one (cN ratR 0)) (iv 0) = ratR.add ratR.zero (iv 0) := by
        show ratR.mul (ratR.add ratR.one ratR.zero) (iv 0) = _
        generalize iv 0 = x
        lib_ring
      rw [← b, a]
      lib_ring)
  | m + 1 => by
    have a := har m
    have b := blk (n2 m)
    have c : sN iv (n2 (m + 1)) = ratR.add (sN iv (n2 m)) (sN (fun e => iv (n2 m + e)) (n2 m)) := PoinLine.s_cut iv (n2 m) (n2 m)
    rw [c]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) ?_
    show ratR.add (ratR.add ratR.one (cN ratR (m + 1))) _ = _
    generalize cN ratR (m + 1) = x
    generalize sN iv (n2 m) = y
    generalize sN (fun e => iv (n2 m + e)) (n2 m) = z
    lib_ring

/-! ## the system -/

section
variable {K : Type} (ν d : K → Q)

theorem scl (w : Nat → Q) (M u : Q) (M0 : ratO.le ratR.zero M) (h : Bn ν d M) (q : Nat → K) (hq : ∀ n, ratO.le (ν (q n)) (ratR.mul u (w n))) : ∀ N,
    Ab (sN (fun n => d (q n)) N) (ratR.mul (ratR.mul u (sN w N)) M)
  | 0 => by
    refine ab_t _ _ _ ?_ (ab_z M)
    show _ = ratR.mul (ratR.mul u ratR.zero) M
    lib_ring
  | N + 1 => by
    have k : ratO.le (ratR.mul (ν (q N)) M) (ratR.mul (ratR.mul u (w N)) M) := by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (hq N)) M0) ?_
      lib_ring
    have a := ab_add _ _ _ _ (scl w M u M0 h q hq N) (ab_le _ _ _ (h (q N)) k)
    refine ab_t _ _ _ ?_ a
    show _ = ratR.mul (ratR.mul u (ratR.add (sN w N) (w N))) M
    generalize sN w N = x
    generalize w N = y
    lib_ring

/-- **the identity of one observable** -/
structure Row (w : Nat → Q) (a b c h : Q) (k : K) : Type where
  s : Q
  l : List (Q × Q × K)
  N : Nat
  q : Nat → K
  u : Q
  W : Q
  u0 : ratO.le ratR.zero u
  id : ratR.mul b (d k) = ratR.add s (ratR.add (sd d l) (ratR.mul h (sN (fun n => d (q n)) N)))
  hs : Ab s (ratR.mul (ν k) a)
  hl : ∀ t, t ∈ l → Ab t.1 t.2.1
  hq : ∀ n, ratO.le (ν (q n)) (ratR.mul u (w n))
  hW : ratO.le (sN w N) W
  hc : ratO.le (ratR.add (sv ν l) (ratR.mul (ratR.mul h u) W)) (ratR.mul c (ν k))

variable (w : Nat → Q) (a b c h : Q) (h0 : ratO.le ratR.zero h)

include h0 in
/-- **the system** -/
theorem cl (H : ∀ k, Row ν d w a b c h k) : Cl ν d a b c := fun M M0 hM k => by
  have r := H k
  have x := ab_add _ _ _ _ r.hs (ab_add _ _ _ _ (sum_b ν d M hM r.l r.hl) (ab_c h _ _ h0 (scl ν d w M r.u M0 hM r.q r.hq r.N)))
  rw [← r.id] at x
  refine ab_le _ _ _ x ?_
  have p := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ r.hc) M0
  have v := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h0 r.u0) (UVRec.to_sub ratR ratO _ _ r.hW)) M0
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p v) ?_
  generalize sN w r.N = x
  generalize sv ν r.l = y
  generalize r.u = z
  generalize r.W = z'
  generalize ν k = v'
  lib_ring

include h0 in
theorem fin (n0 : ∀ k, ratO.le ratR.zero (ν k)) (a0 : ratO.le ratR.zero a) (hb : Pos ratR ratO b) (hc : ratO.le (ratR.add c c) b)
    (H : ∀ k, Row ν d w a b c h k) (M : Q) (hM : Bn ν d M) (k : K) : Ab (ratR.mul b (d k)) (ratR.mul (ν k) (ratR.add a a)) :=
  LocClose.fin ν d a b c n0 a0 hb hc (cl ν d w a b c h h0 H) M hM k
end

/-- **the marginal case**: at most 2^m steps with the weights u/(n+1) -/
def log {K : Type} (ν d : K → Q) (a b c h : Q) (k : K) (m : Nat) (s : Q) (l : List (Q × Q × K)) (q : Nat → K) (u : Q) (u0 : ratO.le ratR.zero u)
    (id : ratR.mul b (d k) = ratR.add s (ratR.add (sd d l) (ratR.mul h (sN (fun n => d (q n)) (n2 m))))) (hs : Ab s (ratR.mul (ν k) a)) (hl : ∀ t, t ∈ l → Ab t.1 t.2.1)
    (hq : ∀ n, ratO.le (ν (q n)) (ratR.mul u (iv n))) (hc : ratO.le (ratR.add (sv ν l) (ratR.mul (ratR.mul h u) (cN ratR (m + 1)))) (ratR.mul c (ν k))) : Row ν d iv a b c h k :=
  ⟨s, l, n2 m, q, u, cN ratR (m + 1), u0, id, hs, hl, hq, har m, hc⟩

end ScaleLog
#print axioms ScaleLog.iv_m
#print axioms ScaleLog.blk
#print axioms ScaleLog.har
#print axioms ScaleLog.scl
#print axioms ScaleLog.cl
#print axioms ScaleLog.fin
