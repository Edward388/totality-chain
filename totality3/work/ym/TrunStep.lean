/-
  ym/TrunStep — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 36): the one step inequality of ym/GaugeMid for the kernel
  V = E_N(M + action), E_N the exponential series up to the degree N, M a bound of the action.
  The truncated exponential is not log-convex.  With arguments ≥ 0 (this is what the constant M is for) one has
  E_N(u) E_N(v) ≥ E_N(u + v) and E_N(w)² ≤ E_2N(2 w), and the terms between N and 2N are small.
    ex_low    E_N(x + y) ≤ E_N(x) E_N(y) for x, y ≥ 0
    ex_fine   2^d E_(n+d+J)(s) ≤ (2^d + 1) E_(n+d)(s) when 2 s ≤ n + 1
    one       **2^d E_N(w)² ≤ (2^d + 1) E_2N(c) E_N(u) E_N(v) when 2 w ≤ u + v + c**, N = n + d, 2 (u + v) ≤ n + 1
    ex0       a function with ex0(u) ≥ 1 + u, ex0 ≥ 0 and ex0(-δ) = 1/(1 + δ) for δ ≥ 0
    ax_bd     the action of a slice is bounded by M = a |L| + 2 b |P|
    cof       the coefficients of E_N(M + x) as a polynomial in x
    hs2       **the hypothesis of ym/GaugeMid on one step, for displacements of size t which commute from one step to the next**, with the
              cost κ - 1, (2^d + 1) E_2N(c) ≤ 2^d κ, c the bound of the second difference of the action
  For a fixed slice κ is as near to E(c) as one likes when N is large.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SliceTK
import ym.ExpGain
import ym.SlabLoss
import ym.GSeq
import ym.CellPick
import lib.SqrtSeq

namespace TrunStep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open LinkIntegral (pwR)
open SU2Char (cN)
open ExpProdE (sumR sumR_split expR)
open ExpRat (cfQ)
open ExpGain
open RadMom (ab)
open UVRec (of_cert to_sub nn_add)

theorem ex_mo (N : Nat) (x y : Q) (hx : ratO.le ratR.zero x) (h : ratO.le x y) : ratO.le (ex N x) (ex N y) := by
  have n : ratO.le (ratR.neg x) y := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ hx hx) (to_sub ratR ratO _ _ h)) (by lib_ring)
  exact (GSeq.ab_exp N x y ⟨h, n⟩).1

/-- **a lower bound of the product** -/
theorem ex_low (N : Nat) (x y : Q) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y) : ratO.le (ex N (ratR.add x y)) (ratR.mul (ex N x) (ex N y)) := by
  let f : Nat → Q := fun i => Nat.rec (motive := fun _ => Q) x (fun _ _ => y) i
  have hf : ∀ i, ratO.le ratR.zero (f i) := fun i => by
    cases i with
    | zero => exact hx
    | succ i => exact hy
  have h := SlabLoss.sum_prod f hf N 2
  have e1 : sumR ratR f 2 = ratR.add x y := by
    show ratR.add (ratR.add ratR.zero x) y = ratR.add x y
    lib_ring
  have e2 : ExpProdE.prodR ratR cfQ N f 2 = ratR.mul (ex N x) (ex N y) := by
    show ratR.mul (ratR.mul ratR.one (ex N x)) (ex N y) = ratR.mul (ex N x) (ex N y)
    rw [ratR.one_mul]
  rw [e1, e2] at h
  exact h

theorem ex_up (x : Q) (hx : ratO.le ratR.zero x) (n : Nat) : ∀ d, ratO.le (ex n x) (ex (n + d) x)
  | 0 => ratO.le_refl _
  | d + 1 => ratO.le_trans _ _ _ (ex_up x hx n d) (by
      show ratO.le (ex (n + d) x) (ratR.add (ex (n + d) x) (tk x (n + d + 1)))
      refine of_cert ratR ratO _ _ _ (tk_nn x hx (n + d + 1)) ?_
      generalize ex (n + d) x = a
      generalize tk x (n + d + 1) = b
      lib_ring)

theorem tk_d (x : Q) (hx : ratO.le ratR.zero x) (n : Nat) (h : ratO.le (ratR.add x x) (cN ratR (n + 1))) : ∀ d, ratO.le (ratR.mul (cN ratR (2 ^ d)) (tk x (n + d))) (tk x n)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul (ratR.add ratR.one ratR.zero) (tk x n) = tk x n
      generalize tk x n = a
      lib_ring)
  | d + 1 => by
    have i := tk_d x hx n h d
    have p := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn (2 ^ d)) (to_sub ratR ratO _ _ (tk_half x hx n h d))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p (to_sub ratR ratO _ _ i)) ?_
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by
      show 2 ^ d * 2 = _
      lib_nat, SU2Char.cN_add]
    show ratR.add (tk x n) (ratR.neg (ratR.mul (ratR.add (cN ratR (2 ^ d)) (cN ratR (2 ^ d))) (tk x (n + d + 1)))) = _
    generalize cN ratR (2 ^ d) = z
    generalize tk x (n + d + 1) = a
    generalize tk x (n + d) = b
    generalize tk x n = c
    lib_ring

/-- **the terms beyond n + d** -/
theorem ex_fine (x : Q) (hx : ratO.le ratR.zero x) (n d J : Nat) (h : ratO.le (ratR.add x x) (cN ratR (n + 1))) :
    ratO.le (ratR.mul (cN ratR (2 ^ d)) (ex (n + d + J) x)) (ratR.mul (cN ratR (2 ^ d + 1)) (ex (n + d) x)) := by
  have h' := ratO.le_trans _ _ _ h (SU2CharExp.cN_mono ratR ratO one_nn (n + 1) (n + d + 1) (Nat.succ_le_succ (Nat.le_add_right n d)))
  have a := ex_tail_aux x hx (n + d) h' J
  have b := tk_d x hx n h d
  have t : ratO.le (tk x n) (ex (n + d) x) := by
    refine ratO.le_trans _ _ _ ?_ (ex_up x hx n d)
    have q := ExpProdTail.sumR_nn ratR ratO (tk x) (tk_nn x hx) n
    refine of_cert ratR ratO _ _ _ q ?_
    show ratR.add (ratR.add (sumR ratR (tk x) n) (tk x n)) (ratR.neg (tk x n)) = _
    generalize tk x n = u
    generalize sumR ratR (tk x) n = v
    lib_ring
  have z0 := B2Box.cN_nn ratR ratO one_nn (2 ^ d)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ z0 (to_sub ratR ratO _ _ a)) (ratO.mul_nonneg _ _ z0 (tk_nn x hx (n + d + J))))
    (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b) (to_sub ratR ratO _ _ t))) ?_
  rw [SU2Char.cN_add, SU2CharExp.cN_one]
  generalize cN ratR (2 ^ d) = z
  generalize ex (n + d + J) x = p1
  generalize tk x (n + d + J) = p2
  generalize ex (n + d) x = p3
  generalize tk x (n + d) = p4
  generalize tk x n = p5
  lib_ring

theorem two_pos : ∀ d : Nat, 1 ≤ 2 ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => Nat.le_trans (two_pos d) (Nat.le_mul_of_pos_right (2 ^ d) (by decide))

/-- **one kernel** -/
theorem one (n d : Nat) (u v w c : Q) (u0 : ratO.le ratR.zero u) (v0 : ratO.le ratR.zero v) (w0 : ratO.le ratR.zero w) (c0 : ratO.le ratR.zero c)
    (hn : ratO.le (ratR.add (ratR.add u v) (ratR.add u v)) (cN ratR (n + 1))) (h : ratO.le (ratR.add w w) (ratR.add (ratR.add u v) c)) (κ : Q)
    (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ex (n + d + (n + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ)) :
    ratO.le (ratR.mul (ex (n + d) w) (ex (n + d) w)) (ratR.mul κ (ratR.mul (ex (n + d) u) (ex (n + d) v))) := by
  have s0 := nn_add ratR ratO _ _ u0 v0
  have a1 := ratO.le_trans _ _ _ (ex_mul (n + d) (n + d) w w w0 w0) (ratO.le_trans _ _ _ (ex_mo _ _ _ (nn_add ratR ratO _ _ w0 w0) h) (ex_low (n + d + (n + d)) _ c s0 c0))
  have a2 := ex_fine (ratR.add u v) s0 n d (n + d) hn
  have a3 := ex_low (n + d) u v u0 v0
  have z0 := B2Box.cN_nn ratR ratO one_nn (2 ^ d)
  have z1 := B2Box.cN_nn ratR ratO one_nn (2 ^ d + 1)
  have e0 := ex_nn (n + d + (n + d)) c c0
  have f0 := ratO.mul_nonneg _ _ (ex_nn (n + d) u u0) (ex_nn (n + d) v v0)
  have p : YMChain.Pos ratR ratO (cN ratR (2 ^ d)) := SU2CharExp.pos_of_ge_one ratR ratO one_nn LibRat.one_ne_zero _ (two_pos d)
  apply VThetaLo.le_of_sub_nn ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ p
  refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ z0 (to_sub ratR ratO _ _ a1)) (ratO.mul_nonneg _ _ e0 (to_sub ratR ratO _ _ a2)))
    (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ z1 e0) (to_sub ratR ratO _ _ a3)) (ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ hκ)))) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize ex (n + d + (n + d)) c = e
  generalize ex (n + d + (n + d)) (ratR.add u v) = b1
  generalize ex (n + d) (ratR.add u v) = b2
  generalize ex (n + d) u = b3
  generalize ex (n + d) v = b4
  generalize ex (n + d) w = b5
  generalize cN ratR (2 ^ d) = x
  generalize cN ratR (2 ^ d + 1) = y
  lib_ring

/-! ## the function of the tangent inequality -/

theorem of_nn (x : Q) (h : ratPos.nn x) : ratO.le ratR.zero x := nn_of_eq (by
  unfold LibRing.sub
  lib_ring) h
theorem to_nn (x : Q) (h : ratO.le ratR.zero x) : ratPos.nn x := nn_of_eq (by
  unfold LibRing.sub
  lib_ring) h

/-- 1 + u for u ≥ 0, 1/(1 - u) for u < 0 -/
def ex0 (u : Q) : Q := cond (LibIVTRoot.sgnQ u) (ratR.add ratR.one u) (invQ (ratR.add ratR.one (ratR.neg u)))

theorem ge1 (δ : Q) (h : ratO.le ratR.zero δ) : ratO.le ratR.one (ratR.add ratR.one δ) := of_cert ratR ratO _ _ _ h (by lib_ring)
theorem inv1 (δ : Q) (h : ratO.le ratR.zero δ) : ratR.mul (ratR.add ratR.one δ) (invQ (ratR.add ratR.one δ)) = ratR.one ∧ ratO.le ratR.zero (invQ (ratR.add ratR.one δ)) := by
  have p := HomPos.pos_ge _ (ge1 δ h)
  exact ⟨mul_invQ _ p.2, (SphPos.inv_pos _ p).1⟩

theorem ex0_nn (u : Q) : ratO.le ratR.zero (ex0 u) := by
  unfold ex0
  cases h : LibIVTRoot.sgnQ u with
  | true => exact nn_add ratR ratO _ _ one_nn (of_nn _ (LibIVTRoot.sgnQ_t u h))
  | false => exact (inv1 _ (of_nn _ (LibIVTRoot.sgnQ_f u h))).2

/-- **above the tangent** -/
theorem ex0_tan (u : Q) : ratO.le (ratR.add ratR.one u) (ex0 u) := by
  unfold ex0
  cases h : LibIVTRoot.sgnQ u with
  | true => exact ratO.le_refl _
  | false =>
    have d0 := of_nn _ (LibIVTRoot.sgnQ_f u h)
    obtain ⟨e, i0⟩ := inv1 _ d0
    show ratO.le (ratR.add ratR.one u) (invQ (ratR.add ratR.one (ratR.neg u)))
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (SphPos.sq0 u)) ?_
    generalize invQ (ratR.add ratR.one (ratR.neg u)) = i at *
    refine Eq.trans (b := ratR.add (ratR.mul i (ratR.mul u u)) (ratR.mul (ratR.add ratR.one u) (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg u)) i) (ratR.neg ratR.one)))) (by lib_ring) ?_
    rw [e]
    lib_ring

theorem ex0_ng (δ : Q) (h : ratO.le ratR.zero δ) : ratR.mul (ex0 (ratR.neg δ)) (ratR.add ratR.one δ) = ratR.one := by
  unfold ex0
  cases k : LibIVTRoot.sgnQ (ratR.neg δ) with
  | true =>
    have a := of_nn _ (LibIVTRoot.sgnQ_t _ k)
    have z : δ = ratR.zero := ratO.le_antisymm _ _ (of_cert ratR ratO _ _ _ a (by lib_ring)) h
    show ratR.mul (ratR.add ratR.one (ratR.neg δ)) (ratR.add ratR.one δ) = ratR.one
    rw [z]
    lib_ring
  | false =>
    show ratR.mul (invQ (ratR.add ratR.one (ratR.neg (ratR.neg δ)))) (ratR.add ratR.one δ) = ratR.one
    have e : ratR.neg (ratR.neg δ) = δ := by lib_ring
    rw [e, ratR.mul_comm]
    exact (inv1 δ h).1

/-- **two kernels** -/
theorem pair (κ a a' a'' b b' b'' : Q) (k1 : ratO.le ratR.zero (ratR.add κ (ratR.neg ratR.one)))
    (n2 : ratO.le ratR.zero (ratR.mul b' b''))
    (h1 : ratO.le (ratR.mul a a) (ratR.mul κ (ratR.mul a' a''))) (h2 : ratO.le (ratR.mul b b) (ratR.mul κ (ratR.mul b' b''))) :
    ratO.le (ratR.mul (ratR.mul (ex0 (ratR.neg (ratR.add κ (ratR.neg ratR.one)))) (ratR.mul a b)) (ratR.mul (ex0 (ratR.neg (ratR.add κ (ratR.neg ratR.one)))) (ratR.mul a b)))
      (ratR.mul (ratR.mul a' b') (ratR.mul a'' b'')) := by
  have e := ex0_ng _ k1
  generalize ex0 (ratR.neg (ratR.add κ (ratR.neg ratR.one))) = i at *
  have e' : ratR.mul i κ = ratR.one := by
    rw [← e]
    lib_ring
  have κ0 : ratO.le ratR.zero κ := ratO.le_trans _ _ _ (nn_add ratR ratO _ _ k1 one_nn) (R2aAbs.leq ratR ratO _ _ (by lib_ring))
  have q := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ κ0 n2) (to_sub ratR ratO _ _ h1)) (ratO.mul_nonneg _ _ (SphPos.sq0 a) (to_sub ratR ratO _ _ h2))
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 i) q) ?_
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.mul i κ) (ratR.mul i κ)) (ratR.mul (ratR.mul a' b') (ratR.mul a'' b''))) (ratR.neg (ratR.mul (ratR.mul i (ratR.mul a b)) (ratR.mul i (ratR.mul a b))))) ?_ (by lib_ring)
  rw [e']
  lib_ring

/-! ## the coefficients -/

open JointPoly (po)

def lst : (Nat → Q) → Nat → List Q
  | _, 0 => []
  | f, n + 1 => f 0 :: lst (fun k => f (k + 1)) n
theorem po_lst (x : Q) : ∀ (n : Nat) (f : Nat → Q), po (lst f n) x = sumR ratR (fun k => ratR.mul (f k) (pwR ratR x k)) n
  | 0, _ => rfl
  | n + 1, f => by
    rw [sumR_split]
    show ratR.add (f 0) (ratR.mul x (po (lst (fun k => f (k + 1)) n) x)) = ratR.add (ratR.mul (f 0) ratR.one) (sumR ratR (fun k => ratR.mul (f (k + 1)) (ratR.mul (pwR ratR x k) x)) n)
    have out : ∀ (g : Nat → Q) (m : Nat), ratR.mul x (sumR ratR (fun k => ratR.mul (g k) (pwR ratR x k)) m) = sumR ratR (fun k => ratR.mul (g k) (ratR.mul (pwR ratR x k) x)) m := fun g m => by
      induction m with
      | zero =>
        show ratR.mul x ratR.zero = ratR.zero
        lib_ring
      | succ m ih =>
        show ratR.mul x (ratR.add (sumR ratR (fun k => ratR.mul (g k) (pwR ratR x k)) m) (ratR.mul (g m) (pwR ratR x m))) = ratR.add (sumR ratR (fun k => ratR.mul (g k) (ratR.mul (pwR ratR x k) x)) m) (ratR.mul (g m) (ratR.mul (pwR ratR x m) x))
        rw [← ih]
        generalize sumR ratR (fun k => ratR.mul (g k) (pwR ratR x k)) m = s
        generalize pwR ratR x m = p
        generalize g m = c
        lib_ring
    rw [po_lst x n (fun k => f (k + 1)), out (fun k => f (k + 1)) n, ratR.mul_comm (f 0), ratR.one_mul]

/-- c + (x + M) q(x) -/
def mx (M : Q) : Q → List Q → List Q
  | c, [] => [c]
  | c, q :: r => ratR.add c (ratR.mul M q) :: mx M q r
theorem po_mx (M x : Q) : ∀ (r : List Q) (c : Q), po (mx M c r) x = ratR.add c (ratR.mul (ratR.add x M) (po r x))
  | [], c => by
    show ratR.add c (ratR.mul x ratR.zero) = ratR.add c (ratR.mul (ratR.add x M) ratR.zero)
    lib_ring
  | q :: r, c => by
    show ratR.add (ratR.add c (ratR.mul M q)) (ratR.mul x (po (mx M q r) x)) = ratR.add c (ratR.mul (ratR.add x M) (ratR.add q (ratR.mul x (po r x))))
    rw [po_mx M x r q]
    generalize po r x = z
    lib_ring
def shl (M : Q) : List Q → List Q
  | [] => []
  | c :: r => mx M c (shl M r)
theorem po_shl (M x : Q) : ∀ r : List Q, po (shl M r) x = po r (ratR.add x M)
  | [] => rfl
  | c :: r => by
    show po (mx M c (shl M r)) x = ratR.add c (ratR.mul (ratR.add x M) (po r (ratR.add x M)))
    rw [po_mx, po_shl M x r]

/-- **the coefficients of E_N(M + x)** -/
def cof (M : Q) (N : Nat) : List Q := shl M (lst cfQ (N + 1))
theorem po_cof (M x : Q) (N : Nat) : po (cof M N) x = ex N (ratR.add x M) := (po_shl M x _).trans (po_lst _ (N + 1) cfQ)

/-! ## the slice -/

open TwistGap SheetSum GaussSum CellLoss PlaqMove FlatStep GroupMv SliceGp LinkInv GaugeAct PathMean TwoLoop
open StepCost (S)

theorem wb (q : H4 Q) (h : qn ratR q = ratR.one) : ratO.le ratR.zero (ratR.add ratR.one q.w) ∧ ratO.le ratR.zero (ratR.add ratR.one (ratR.neg q.w)) := by
  obtain ⟨a, b⟩ := CellPick.w_le ⟨q, h⟩
  have a' : ratO.le ratR.zero (ratR.add HaarChi.two (ratR.mul HaarChi.two q.w)) := a
  have b' : ratO.le ratR.zero (ratR.add HaarChi.two (ratR.neg (ratR.mul HaarChi.two q.w))) := b
  unfold HaarChi.two at a' b'
  constructor
  · refine CurlMove.half ratR ratO _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ a' (R2aAbs.leq ratR ratO _ _ (by lib_ring))))
  · refine CurlMove.half ratR ratO _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ b' (R2aAbs.leq ratR ratO _ _ (by lib_ring))))

theorem smb {A : Type} (f : A → Q) (h : ∀ a, ratO.le ratR.zero (ratR.add ratR.one (f a)) ∧ ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (f a)))) : ∀ l : List A,
    ratO.le ratR.zero (ratR.add (cN ratR l.length) (sm ratR f l)) ∧ ratO.le ratR.zero (ratR.add (cN ratR l.length) (ratR.neg (sm ratR f l)))
  | [] => by
    have z : ratO.le ratR.zero (ratR.add ratR.zero ratR.zero) := nn_add ratR ratO _ _ (ratO.le_refl _) (ratO.le_refl _)
    refine ⟨z, ratO.le_trans _ _ _ z (R2aAbs.leq ratR ratO _ _ ?_)⟩
    show ratR.add ratR.zero ratR.zero = ratR.add ratR.zero (ratR.neg ratR.zero)
    lib_ring
  | a :: l => by
    obtain ⟨p, q⟩ := smb f h l
    obtain ⟨p', q'⟩ := h a
    constructor
    · refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ p' p) (R2aAbs.leq ratR ratO _ _ ?_)
      show _ = ratR.add (ratR.add ratR.one (cN ratR l.length)) (ratR.add (f a) (sm ratR f l))
      generalize cN ratR l.length = z
      generalize sm ratR f l = s
      generalize f a = t
      lib_ring
    · refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ q' q) (R2aAbs.leq ratR ratO _ _ ?_)
      show _ = ratR.add (ratR.add ratR.one (cN ratR l.length)) (ratR.neg (ratR.add (f a) (sm ratR f l)))
      generalize cN ratR l.length = z
      generalize sm ratR f l = s
      generalize f a = t
      lib_ring

section
variable (n : Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)

/-- the bound of the action -/
def Mx : Q := ratR.add (ratR.mul a (cN ratR L.length)) (ratR.mul b (ratR.add (cN ratR P.length) (cN ratR P.length)))

include a0 b0 in
theorem ax_bd (x y : Cf ratR n) : ratO.le ratR.zero (ratR.add (ax ratR a b L P n x y) (Mx a b L P)) ∧ ratO.le (ratR.add (ax ratR a b L P n x y) (Mx a b L P)) (ratR.add (Mx a b L P) (Mx a b L P)) := by
  have ux := vl_un ratR n
  have uq : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
  have um := RectStokes.un_mul ratR
  obtain ⟨t1, t2⟩ := smb (fun l => S ratR (vl ratR n x l) (vl ratR n y l)) (fun l => wb _ (um _ _ (ux x l) (uq _ (ux y l)))) L
  have pb : ∀ z : Cf ratR n, _ := fun z => smb (pl ratR (vl ratR n z)) (fun p => wb _ (um _ _ (um _ _ (um _ _ (ux z _) (ux z _)) (uq _ (ux z _))) (uq _ (ux z _)))) P
  obtain ⟨u1, u2⟩ := pb x
  obtain ⟨v1, v2⟩ := pb y
  have e : ax ratR a b L P n x y = ratR.add (ratR.mul a (sm ratR (fun l => S ratR (vl ratR n x l) (vl ratR n y l)) L)) (ratR.mul b (ratR.add (sm ratR (pl ratR (vl ratR n x)) P) (sm ratR (pl ratR (vl ratR n y)) P))) := rfl
  rw [e]
  unfold Mx
  generalize sm ratR (fun l => S ratR (vl ratR n x l) (vl ratR n y l)) L = s1 at *
  generalize sm ratR (pl ratR (vl ratR n x)) P = s2 at *
  generalize sm ratR (pl ratR (vl ratR n y)) P = s3 at *
  generalize cN ratR L.length = z1 at *
  generalize cN ratR P.length = z2 at *
  constructor
  · exact ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 t1) (ratO.mul_nonneg _ _ b0 (nn_add ratR ratO _ _ u1 v1))) (R2aAbs.leq ratR ratO _ _ (by lib_ring))
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 t2) (ratO.mul_nonneg _ _ b0 (nn_add ratR ratO _ _ u2 v2))) (by lib_ring)

/-- **the kernel of the slice**, E_N(M + action) -/
def Ve (N : Nat) : Cf ratR n → Cf ratR n → Q := Va n a b L P (cof (Mx a b L P) N)

include a0 b0 in
theorem ve_nn (N : Nat) (x y : Cf ratR n) : ratO.le ratR.zero (Ve n a b L P N x y) := by
  show ratO.le ratR.zero (po (cof (Mx a b L P) N) (ax ratR a b L P n x y))
  rw [po_cof]
  exact ex_nn N _ (ax_bd n a b L P a0 b0 x y).1

/-- two displacements of size t which commute, with 1 - re(g h*) ≤ τ -/
structure Two (t τ : Q) (g h : Cf ratR n) : Prop where
  dg : ∀ l, Dp ratR ratO t (vl ratR n g l)
  dh : ∀ l, Dp ratR ratO t (vl ratR n h l)
  cm : ∀ l, qm ratR (vl ratR n g l) (qc ratR (vl ratR n h l)) = qm ratR (qc ratR (vl ratR n h l)) (vl ratR n g l)
  ht : ∀ l, ratO.le (ratR.add ratR.one (ratR.neg (qm ratR (vl ratR n g l) (qc ratR (vl ratR n h l))).w)) τ

variable (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1))) (t τ c κ : Q) (t0 : ratO.le ratR.zero t) (c0 : ratO.le ratR.zero c)
  (hc : ratO.le (cs ratR a b τ t L.length P.length) c) (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ))

include a0 b0 hN t0 c0 hc hκ in
theorem step (g h : Cf ratR n) (T : Two n t τ g h) (x y : Cf ratR n) :
    ratO.le (ratR.mul (Ve n a b L P (N + d) x y) (Ve n a b L P (N + d) x y))
      (ratR.mul κ (ratR.mul (Ve n a b L P (N + d) ((cfG ratR n).mu x g) ((cfG ratR n).mu y h)) (Ve n a b L P (N + d) ((cfG ratR n).mu x ((cfG ratR n).iv g)) ((cfG ratR n).mu y ((cfG ratR n).iv h))))) := by
  have s := ratO.le_trans _ _ _ (s2_le ratR a b L P n ratO rtQ' a0 b0 one_nn t τ t0 g h x y T.dg T.dh T.cm T.ht) hc
  have e : ∀ x y, Ve n a b L P (N + d) x y = ex (N + d) (ratR.add (ax ratR a b L P n x y) (Mx a b L P)) := fun x y => po_cof _ _ _
  rw [e, e, e]
  obtain ⟨w1, _⟩ := ax_bd n a b L P a0 b0 x y
  obtain ⟨u1, u2⟩ := ax_bd n a b L P a0 b0 ((cfG ratR n).mu x g) ((cfG ratR n).mu y h)
  obtain ⟨v1, v2⟩ := ax_bd n a b L P a0 b0 ((cfG ratR n).mu x ((cfG ratR n).iv g)) ((cfG ratR n).mu y ((cfG ratR n).iv h))
  unfold s2 at s
  generalize ax ratR a b L P n x y = p at *
  generalize ax ratR a b L P n ((cfG ratR n).mu x g) ((cfG ratR n).mu y h) = q at *
  generalize ax ratR a b L P n ((cfG ratR n).mu x ((cfG ratR n).iv g)) ((cfG ratR n).mu y ((cfG ratR n).iv h)) = r at *
  generalize Mx a b L P = M at *
  refine one N d _ _ _ c u1 v1 w1 c0 (ratO.le_trans _ _ _ ?_ hN) ?_ κ hκ
  · have k := nn_add ratR ratO _ _ (to_sub ratR ratO _ _ u2) (to_sub ratR ratO _ _ v2)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ k k) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))))))) M) _ = _
    lib_ring
  · exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ s) (by lib_ring)
where
  rtQ' := PolyLoss.rtQ

include a0 b0 hN t0 c0 hc hκ in
/-- **the hypothesis of ym/GaugeMid on one step** -/
theorem hs2 (k1 : ratO.le ratR.one κ) (g h g' h' : Cf ratR n) (T : Two n t τ g h) (T' : Two n t τ g' h') (δ : Nat → Cf ratR n × Cf ratR n → Cf ratR n × Cf ratR n → Q) (s : Nat)
    (x y : Cf ratR n × Cf ratR n) (hδ : δ s x y = ratR.add κ (ratR.neg ratR.one)) :
    ratO.le (ratR.mul (PathMean.g ratR (V2 ratR (Ve n a b L P (N + d))) ex0 δ s x y) (PathMean.g ratR (V2 ratR (Ve n a b L P (N + d))) ex0 δ s x y))
      (ratR.mul (V2 ratR (Ve n a b L P (N + d)) ((cfG ratR n).mu x.1 g, (cfG ratR n).mu x.2 g') ((cfG ratR n).mu y.1 h, (cfG ratR n).mu y.2 h'))
        (V2 ratR (Ve n a b L P (N + d)) ((cfG ratR n).mu x.1 ((cfG ratR n).iv g), (cfG ratR n).mu x.2 ((cfG ratR n).iv g')) ((cfG ratR n).mu y.1 ((cfG ratR n).iv h), (cfG ratR n).mu y.2 ((cfG ratR n).iv h')))) := by
  unfold PathMean.g V2
  rw [hδ]
  have nn := ve_nn n a b L P a0 b0 (N + d)
  exact pair κ _ _ _ _ _ _ (to_sub ratR ratO _ _ k1) (ratO.mul_nonneg _ _ (nn _ _) (nn _ _))
    (step n a b L P a0 b0 N d hN t τ c κ t0 c0 hc hκ g h T x.1 y.1) (step n a b L P a0 b0 N d hN t τ c κ t0 c0 hc hκ g' h' T' x.2 y.2)

end

end TrunStep

#print axioms TrunStep.ex_low
#print axioms TrunStep.ex_fine
#print axioms TrunStep.one
#print axioms TrunStep.ex0_tan
#print axioms TrunStep.ex0_ng
#print axioms TrunStep.pair
#print axioms TrunStep.po_cof
#print axioms TrunStep.ax_bd
#print axioms TrunStep.step
#print axioms TrunStep.hs2
