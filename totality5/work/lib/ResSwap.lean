/-
  lib/ResSwap.lean — T46 shared library: Res(g, f) = (−1)^(mn) Res(f, g)  (deg f = m ≥ 1, deg g = n; any commutative ring).
  The Sylvester matrix of (g, f) is that of (f, g) with the g-block moved to the top: m times "last row to the top"
  (UnitRow.moveR, sign (−1)^(N−1) each).
    sg_add, sg_pw, sg_two_mul, sg_mul_succ      signs
    sub_one_sub, sub_shift                      index arithmetic (no propext)
    Cr, cr_step, det_cr                         after k moves: rows N−k … N−1 on top
    res_swap                                    det (sylv m g f) = (−1)^(mn) det (sylv n f g)
    sg_sq, res_swap'                            the inverse form
    res_split_first                             Res(Π_i (x − a_i), g) = (−1)^(mn) Π_i g(a_i)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.UnitRow
import lib.SylvRes
import lib.ResMulA
import lib.ResPoisson

namespace LibResSwap
open DetChain LibRing LibDet LibSylvRes LibUnitRow LibDetPolyList

variable {R : Type} (K : CRing R)

theorem sg_add (a : Nat) : ∀ b, sg K (a + b) = K.mul (sg K a) (sg K b)
  | 0 => by show sg K a = K.mul (sg K a) K.one; lib_ring
  | b + 1 => by
    show K.mul (sg K (a + b)) (K.neg K.one) = K.mul (sg K a) (K.mul (sg K b) (K.neg K.one))
    rw [sg_add a b]; lib_ring

theorem sg_pw (a : Nat) : ∀ m, pw K (sg K a) m = sg K (a * m)
  | 0 => rfl
  | m + 1 => by
    show K.mul (pw K (sg K a) m) (sg K a) = sg K (a * m + a)
    rw [sg_pw a m, sg_add]

theorem sg_two_mul : ∀ y, sg K (2 * y) = K.one
  | 0 => rfl
  | y + 1 => by
    show K.mul (K.mul (sg K (2 * y)) (K.neg K.one)) (K.neg K.one) = K.one
    rw [sg_two_mul y]; lib_ring

/-- k (k + 1) is even. -/
theorem sg_mul_succ : ∀ k, sg K (k * (k + 1)) = K.one
  | 0 => rfl
  | k + 1 => by
    rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by lib_nat, sg_add, sg_mul_succ k, sg_two_mul]; lib_ring

theorem sub_one_sub (N : Nat) : ∀ k, N - 1 - k = N - (k + 1)
  | 0 => rfl
  | k + 1 => by
    show Nat.pred (N - 1 - k) = Nat.pred (N - (k + 1))
    rw [sub_one_sub N k]

theorem sub_shift (N k i : Nat) (h : k + 1 ≤ N) : N - (k + 1) + (i + 1) = N - k + i := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd, add_sub_left', show k + 1 + d = k + (d + 1) by lib_nat, add_sub_left']; lib_nat

/-- after k moves of the last row to the top (size M + 1). -/
def Cr (M : Nat) (A : Nat → Nat → R) (k : Nat) : Nat → Nat → R :=
  fun r j => cond (Nat.blt r k) (A (M + 1 - k + r) j) (A (r - k) j)

theorem cr_step (M : Nat) (A : Nat → Nat → R) (k : Nat) (hk : k < M + 1) :
    det K (M + 1) (Cr M A (k + 1)) = K.mul (sg K M) (det K (M + 1) (Cr M A k)) := by
  rw [← det_moveR K (M + 1) M (Cr M A k) (Nat.lt_succ_self M)]
  refine det_ext K (M + 1) _ _ (fun r j hr _ => ?_)
  cases r with
  | zero =>
    rw [moveR_zero]
    show A (M + 1 - (k + 1) + 0) j = cond (Nat.blt M k) _ (A (M - k) j)
    have hb : Nat.blt M k = false := by
      cases e : Nat.blt M k with
      | false => rfl
      | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) (Nat.le_of_lt_succ hk)) (Nat.lt_irrefl _)
    rw [hb, show M - k = M + 1 - 1 - k from rfl, sub_one_sub]; rfl
  | succ i =>
    rw [moveR_succ]
    have hi : Nat.blt i M = true := Nat.ble_eq_true_of_le (Nat.le_of_succ_le_succ hr)
    rw [hi]
    show cond (Nat.blt i k) (A (M + 1 - (k + 1) + (i + 1)) j) (A (i + 1 - (k + 1)) j) = cond (Nat.blt i k) (A (M + 1 - k + i) j) (A (i - k) j)
    rw [sub_shift (M + 1) k i hk, Nat.succ_sub_succ]

theorem det_cr (M : Nat) (A : Nat → Nat → R) : ∀ k, k ≤ M + 1 →
    det K (M + 1) (Cr M A k) = K.mul (pw K (sg K M) k) (det K (M + 1) A)
  | 0, _ => by
    rw [det_ext K (M + 1) (Cr M A 0) A (fun r j _ _ => rfl)]
    show _ = K.mul K.one _; lib_ring
  | k + 1, hk => by
    rw [cr_step K M A k hk, det_cr M A k (Nat.le_of_succ_le hk)]
    show _ = K.mul (K.mul (pw K (sg K M) k) (sg K M)) _; lib_ring

/-- **Res(g, f) = (−1)^(mn) Res(f, g)**, deg f = m' + 1, deg g = n. -/
theorem res_swap (n m' : Nat) (f g : List R) :
    det K ((m' + 1) + n) (sylv K (m' + 1) g f) = K.mul (sg K ((m' + 1) * n)) (det K (n + (m' + 1)) (sylv K n f g)) := by
  have hN : n + (m' + 1) = (n + m') + 1 := by lib_nat
  have hN2 : (m' + 1) + n = (n + m') + 1 := by lib_nat
  rw [hN, hN2]
  have hC : det K (n + m' + 1) (sylv K (m' + 1) g f) = det K (n + m' + 1) (Cr (n + m') (sylv K n f g) (m' + 1)) :=
    det_ext K _ _ _ (fun r j hr _ => by
      show cf K (cond (Nat.blt r (m' + 1)) (zeros K r ++ g) (zeros K (r - (m' + 1)) ++ f)) j
        = cond (Nat.blt r (m' + 1)) (sylv K n f g (n + m' + 1 - (m' + 1) + r) j) (sylv K n f g (r - (m' + 1)) j)
      rw [show n + m' + 1 - (m' + 1) = n from (congrArg (· - (m' + 1)) (show n + m' + 1 = (m' + 1) + n by lib_nat)).trans
        (add_sub_left' (m' + 1) n)]
      cases e : Nat.blt r (m' + 1) with
      | true =>
        show cf K (zeros K r ++ g) j = cf K (cond (Nat.blt (n + r) n) (zeros K (n + r) ++ f) (zeros K (n + r - n) ++ g)) j
        rw [LibResMulA.blt_false_of_le (Nat.le_add_right n r), add_sub_left']; rfl
      | false =>
        have hge : m' + 1 ≤ r := by
          cases Nat.lt_or_ge r (m' + 1) with
          | inl h => exact absurd (Nat.ble_eq_true_of_le h) (by show ¬ Nat.blt r (m' + 1) = true; rw [e]; exact Bool.noConfusion)
          | inr h => exact h
        obtain ⟨d, hd⟩ := Nat.le.dest hge
        have hdn : d < n := by
          have : (m' + 1) + d < (m' + 1) + n := by rw [hd]; exact Nat.lt_of_lt_of_le hr (Nat.le_of_eq (by lib_nat))
          exact Nat.lt_of_add_lt_add_left this
        rw [← hd, add_sub_left']
        show cf K (zeros K d ++ f) j = cf K (cond (Nat.blt d n) (zeros K d ++ f) (zeros K (d - n) ++ g)) j
        rw [blt_true hdn]; rfl)
  rw [hC, det_cr K (n + m') _ (m' + 1) (Nat.succ_le_succ (Nat.le_add_left m' n)), sg_pw,
    show (n + m') * (m' + 1) = (m' + 1) * n + m' * (m' + 1) by lib_nat, sg_add, sg_mul_succ]
  lib_ring

theorem sg_sq (k : Nat) : K.mul (sg K k) (sg K k) = K.one := by
  rw [← sg_add, show k + k = 2 * k by lib_nat, sg_two_mul]

/-- **Res(f, g) = (−1)^(mn) Res(g, f).** -/
theorem res_swap' (n m' : Nat) (f g : List R) :
    det K (n + (m' + 1)) (sylv K n f g) = K.mul (sg K ((m' + 1) * n)) (det K ((m' + 1) + n) (sylv K (m' + 1) g f)) := by
  calc det K (n + (m' + 1)) (sylv K n f g)
      = K.mul (K.mul (sg K ((m' + 1) * n)) (sg K ((m' + 1) * n))) (det K (n + (m' + 1)) (sylv K n f g)) := by
        rw [sg_sq]; lib_ring
    _ = K.mul (sg K ((m' + 1) * n)) (K.mul (sg K ((m' + 1) * n)) (det K (n + (m' + 1)) (sylv K n f g))) := by lib_ring
    _ = _ := by rw [res_swap]

/-- **Res(Π_i (x − a_i), g) = (−1)^(mn) Π_i g(a_i)**  (m = number of a_i ≥ 1, deg g = n). -/
theorem res_split_first (n : Nat) (g : List R) (hg : g.length = n + 1) (a : R) (as : List R) :
    det K (n + (as.length + 1)) (sylv K n (LibResRoots.prodLin K (a :: as)) g)
      = K.mul (sg K ((as.length + 1) * n)) (LibResPoisson.prodF K g (a :: as)) := by
  rw [res_swap' K n as.length]
  exact congrArg (K.mul _) (LibResPoisson.res_poisson K n g hg (a :: as))

end LibResSwap

#print axioms LibResSwap.sg_add
#print axioms LibResSwap.sg_pw
#print axioms LibResSwap.sg_two_mul
#print axioms LibResSwap.sg_mul_succ
#print axioms LibResSwap.sub_one_sub
#print axioms LibResSwap.sub_shift
#print axioms LibResSwap.cr_step
#print axioms LibResSwap.det_cr
#print axioms LibResSwap.res_swap
#print axioms LibResSwap.sg_sq
#print axioms LibResSwap.res_swap'
#print axioms LibResSwap.res_split_first
