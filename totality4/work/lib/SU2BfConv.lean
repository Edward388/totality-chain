/-
  lib/SU2BfConv.lean — T46 shared library: Haar orthogonality of SU(2) multiplicities in combinatorial form.
  With Bf(m, n) the multiplicity of chi_n in t^m (lib/SatoTateExp):
    edge         Σ_(n<R+1) f(n) (g(n−1) + g(n+1)) = Σ_(n<R+1) f(n) g(n+1) + Σ_(n<R) f(n+1) g(n)    (g(−1) = 0)
    shift        a, b ≤ R  ->  Σ_(n<R+1) Bf(a, n) Bf(b + 1, n) = Σ_(n<R+1) Bf(a + 1, n) Bf(b, n)
    conv0        a + b ≤ R  ->  Σ_(n<R+1) Bf(a, n) Bf(b, n) = Bf(a + b, 0)
    sum_sq       2m ≤ R  ->  Σ_(n<R+1) Bf(m, n)^2 = Bf(2m, 0)      (sum of squares = Catalan / Haar moment)
    conv_check   Σ_(n≤6) Bf(6, n)^2 = 132
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2WalkImages

namespace LibSU2BfConv
open LibSatoTateExp (Bf)
open LibSU2WalkImages

/-- gs g n = g(n − 1) + g(n + 1), with g(−1) = 0. -/
def gs (g : Nat → Nat) : Nat → Nat
  | 0 => g 1
  | n + 1 => g n + g (n + 2)

/-- **Edge form of the neighbour sum.** -/
theorem edge (f g : Nat → Nat) : ∀ R,
    sN (fun n => f n * gs g n) (R + 1) = sN (fun n => f n * g (n + 1)) (R + 1) + sN (fun n => f (n + 1) * g n) R
  | 0 => by
    show 0 + f 0 * g 1 = 0 + f 0 * g (0 + 1) + 0
    rfl
  | R + 1 => by
    show sN (fun n => f n * gs g n) (R + 1) + f (R + 1) * (g R + g (R + 2))
      = sN (fun n => f n * g (n + 1)) (R + 1) + f (R + 1) * g (R + 1 + 1) + (sN (fun n => f (n + 1) * g n) R + f (R + 1) * g R)
    rw [edge f g R]
    generalize sN (fun n => f n * g (n + 1)) (R + 1) = a; generalize sN (fun n => f (n + 1) * g n) R = b
    generalize f (R + 1) = c; generalize g R = d; generalize g (R + 2) = e
    show a + b + c * (d + e) = a + c * e + (b + c * d)
    lib_nat

theorem gs_Bf (b : Nat) : ∀ n, Bf (b + 1) n = gs (Bf b) n
  | 0 => rfl
  | n + 1 => by show Bf b (n + 2) + Bf b n = Bf b n + Bf b (n + 2); exact Nat.add_comm _ _

/-- **Shift: Σ Bf(a, n) Bf(b + 1, n) = Σ Bf(a + 1, n) Bf(b, n).** -/
theorem shift (a b R : Nat) (ha : a ≤ R) (hb : b ≤ R) :
    sN (fun n => Bf a n * Bf (b + 1) n) (R + 1) = sN (fun n => Bf (a + 1) n * Bf b n) (R + 1) := by
  rw [sN_congr _ (fun n => Bf a n * gs (Bf b) n) (fun n => by rw [gs_Bf]) (R + 1),
    sN_congr (fun n => Bf (a + 1) n * Bf b n) (fun n => Bf b n * gs (Bf a) n) (fun n => by rw [gs_Bf, Nat.mul_comm]) (R + 1),
    edge, edge]
  have t1 : Bf b (R + 1) = 0 := LibSU2WalkReflect.Bf_far b (R + 1) (Nat.lt_succ_of_le hb)
  have t2 : Bf a (R + 1) = 0 := LibSU2WalkReflect.Bf_far a (R + 1) (Nat.lt_succ_of_le ha)
  show sN (fun n => Bf a n * Bf b (n + 1)) R + Bf a R * Bf b (R + 1) + sN (fun n => Bf a (n + 1) * Bf b n) R
    = sN (fun n => Bf b n * Bf a (n + 1)) R + Bf b R * Bf a (R + 1) + sN (fun n => Bf b (n + 1) * Bf a n) R
  rw [t1, t2, sN_congr (fun n => Bf b n * Bf a (n + 1)) (fun n => Bf a (n + 1) * Bf b n) (fun n => Nat.mul_comm _ _) R,
    sN_congr (fun n => Bf b (n + 1) * Bf a n) (fun n => Bf a n * Bf b (n + 1)) (fun n => Nat.mul_comm _ _) R]
  generalize sN (fun n => Bf a n * Bf b (n + 1)) R = x; generalize sN (fun n => Bf a (n + 1) * Bf b n) R = y
  show x + Bf a R * 0 + y = y + Bf b R * 0 + x
  rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero, Nat.add_comm]

theorem conv_zero (a R : Nat) : sN (fun n => Bf a n * Bf 0 n) (R + 1) = Bf a 0 := by
  rw [sN_front]
  rw [sN_zero (fun r => Bf a (r + 1) * Bf 0 (r + 1)) R (fun r _ => by
    show Bf a (r + 1) * 0 = 0; exact Nat.mul_zero _)]
  show Bf a 0 * 1 + 0 = Bf a 0
  rw [Nat.mul_one]; rfl

/-- **Convolution: Σ_(n ≤ R) Bf(a, n) Bf(b, n) = Bf(a + b, 0) when a + b ≤ R.** -/
theorem conv0 (R : Nat) : ∀ b a, a + b ≤ R → sN (fun n => Bf a n * Bf b n) (R + 1) = Bf (a + b) 0
  | 0, a, _ => conv_zero a R
  | b + 1, a, h => by
    rw [shift a b R (Nat.le_trans (Nat.le_add_right a (b + 1)) h)
      (Nat.le_trans (Nat.le_trans (Nat.le_succ b) (Nat.le_add_left (b + 1) a)) h),
      conv0 R b (a + 1) (by rw [show a + 1 + b = a + (b + 1) by lib_nat]; exact h),
      show a + 1 + b = a + (b + 1) by lib_nat]

/-- **Sum of squares: Σ_(n ≤ R) Bf(m, n)^2 = Bf(2m, 0) when 2m ≤ R.** -/
theorem sum_sq (m R : Nat) (h : m + m ≤ R) : sN (fun n => Bf m n * Bf m n) (R + 1) = Bf (m + m) 0 :=
  conv0 R m m h

/-- **Spot check: Σ_(n ≤ 6) Bf(6, n)^2 = 132 = Bf(12, 0).** -/
theorem conv_check : sN (fun n => Bf 6 n * Bf 6 n) 7 = 132 ∧ Bf 12 0 = 132 := by decide

end LibSU2BfConv

#print axioms LibSU2BfConv.edge
#print axioms LibSU2BfConv.gs_Bf
#print axioms LibSU2BfConv.shift
#print axioms LibSU2BfConv.conv_zero
#print axioms LibSU2BfConv.conv0
#print axioms LibSU2BfConv.sum_sq
#print axioms LibSU2BfConv.conv_check
