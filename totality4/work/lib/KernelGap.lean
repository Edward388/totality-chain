/-
  lib/KernelGap.lean — T46 shared library: the gap of a finite kernel with positive entries, in the natural numbers
  (lib/KernelMix).
    T(x, y) = q(y) + u(x, y) with row sums W, the rows of u have the sum V, and Q = Σ q, so W = Q + V.
    row_split    W = Q + V
    two_up, two_lo    Z = Σ p, a = Σ p h, b = Σ p f, f ≤ M:
                 Z Σ p h T^n f ≤ W^n a b + Z a V^n M   and   W^n a b ≤ Z Σ p h T^n f + a Z V^n M
    bern         n Q V^n ≤ V W^n, hence V^n / W^n ≤ V / (n Q)
    pos_gap      if every entry of T is at least 1 then q = 1 works and V + |X| = W
    pos_two      the two-point function of a positive kernel: n |X| times the difference is at most W^n a Z V M
    gap_check    spot check
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KernelMix
import lib.GroupSum
import lib.IntRing

namespace LibKernelGap
open LibSum LibSemi LibKernelMix

variable {X : Type} (l : List X) (T u : X → X → Nat) (q : X → Nat) (W V : Nat)

theorem row_split (hT : ∀ x y, T x y = q y + u x y) (hW : ∀ x, sum natS (T x) l = W) (hV : ∀ x, sum natS (u x) l = V) (x : X) :
    W = sum natS q l + V := by
  rw [← hW x, ← hV x, sum_ext natS _ _ (hT x) l]; exact sum_add natS q (u x) l

variable (p h f : X → Nat) (M : Nat)

theorem sum_p (c : Nat) (k : X → Nat) (g : X → Nat) (hg : ∀ x, g x ≤ c) : sum natS (fun x => k x * g x) l ≤ sum natS k l * c :=
  Nat.le_trans (sum_le _ (fun x => k x * c) (fun x => Nat.mul_le_mul (Nat.le_refl _) (hg x)) l)
    (Nat.le_of_eq (sum_mul natS c k l).symm)

section Two
variable (hT : ∀ x y, T x y = q y + u x y) (hW : ∀ x, sum natS (T x) l = W) (hV : ∀ x, sum natS (u x) l = V)
  (hp : ∀ y, sum natS (fun x => p x * T x y) l = W * p y) (hf : ∀ x, f x ≤ M)

include hT hW hV hp hf in
/-- **Upper bound for the two-point function.** -/
theorem two_up (n : Nat) : sum natS p l * sum natS (fun x => p x * h x * itk natS l T f n x) l
    ≤ pw natS W n * (sum natS (fun x => p x * h x) l * sum natS (fun y => p y * f y) l)
      + sum natS p l * (sum natS (fun x => p x * h x) l * (pw natS V n * M)) :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (two_point natS l T u q W hT hW p hp h f n))
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl _)
      (sum_p l _ (fun x => p x * h x) _ (bnd l u V (fun x => Nat.le_of_eq (hV x)) f M hf n)))))

include hT hW hV hp hf in
/-- **Lower bound for the two-point function.** -/
theorem two_lo (n : Nat) : pw natS W n * (sum natS (fun x => p x * h x) l * sum natS (fun y => p y * f y) l)
    ≤ sum natS p l * sum natS (fun x => p x * h x * itk natS l T f n x) l
      + sum natS (fun x => p x * h x) l * (sum natS p l * (pw natS V n * M)) :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (two_point natS l T u q W hT hW p hp h f n).symm)
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl _)
      (sum_p l _ p _ (bnd l u V (fun x => Nat.le_of_eq (hV x)) f M hf n)))))

end Two

/-- **The ratio (V / W)^n is at most V / (n Q).** -/
theorem bern (Q V W : Nat) (h : W = Q + V) : ∀ n, n * Q * pw natS V n ≤ V * pw natS W n
  | 0 => Nat.le_trans (Nat.le_of_eq (show 0 * Q * pw natS V 0 = 0 by lib_nat)) (Nat.zero_le _)
  | n + 1 => by
    have mono : ∀ n, pw natS V n ≤ pw natS W n := fun n => by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => exact Nat.mul_le_mul ih (by rw [h]; exact Nat.le_add_left _ _)
    show (n + 1) * Q * (pw natS V n * V) ≤ V * (pw natS W n * W)
    have i := Nat.mul_le_mul (bern Q V W h n) (Nat.le_refl V)
    have j := Nat.mul_le_mul (Nat.le_refl (Q * V)) (mono n)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.add_le_add i j) (Nat.le_of_eq ?_))
    · generalize pw natS V n = a; lib_nat
    · generalize pw natS W n = b; rw [h]; lib_nat

/-- **Positive entries give the decomposition with q = 1.** -/
theorem pos_gap (h1 : ∀ x y, 1 ≤ T x y) (hW : ∀ x, sum natS (T x) l = W) :
    (∀ x y, T x y = 1 + (T x y - 1)) ∧ ∀ x, l.length + sum natS (fun y => T x y - 1) l = W := by
  have e : ∀ x y, T x y = 1 + (T x y - 1) := fun x y =>
    match T x y, h1 x y with
    | 0, h => absurd h (Nat.not_succ_le_zero 0)
    | k + 1, _ => show k + 1 = 1 + k by lib_nat
  refine ⟨e, fun x => ?_⟩
  rw [← hW x, sum_ext natS (T x) _ (e x) l]
  refine Eq.trans (congrArg (· + _) ?_) (sum_add natS (fun _ => 1) (fun y => T x y - 1) l).symm
  exact (show l.length = l.length * 1 by lib_nat).trans (LibGS.S_const 1 l).symm

/-- **Two-point function of a positive kernel.** -/
theorem pos_two (h1 : ∀ x y, 1 ≤ T x y) (hW : ∀ x, sum natS (T x) l = W) (hVW : l.length + V = W)
    (hp : ∀ y, sum natS (fun x => p x * T x y) l = W * p y) (hf : ∀ x, f x ≤ M) (n : Nat) :
    n * l.length * (sum natS p l * sum natS (fun x => p x * h x * itk natS l T f n x) l)
      ≤ n * l.length * (pw natS W n * (sum natS (fun x => p x * h x) l * sum natS (fun y => p y * f y) l))
        + pw natS W n * (sum natS p l * sum natS (fun x => p x * h x) l * (V * M)) := by
  obtain ⟨e, r⟩ := pos_gap l T W h1 hW
  have hV : ∀ x, sum natS (fun y => T x y - 1) l = V := fun x => LibInt.nadd_right_cancel l.length
    ((show _ = l.length + sum natS (fun y => T x y - 1) l by generalize sum natS (fun y => T x y - 1) l = a; lib_nat).trans
      ((r x).trans (hVW.symm.trans (show l.length + V = V + l.length by lib_nat))))
  have up := Nat.mul_le_mul (Nat.le_refl (n * l.length)) (two_up l T (fun x y => T x y - 1) (fun _ => 1) W V p h f M e hW hV hp hf n)
  have b := Nat.mul_le_mul (bern l.length V W hVW.symm n) (Nat.le_refl (sum natS p l * sum natS (fun x => p x * h x) l * M))
  refine Nat.le_trans up (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.add_le_add (Nat.le_refl (n * l.length * (pw natS W n * (sum natS (fun x => p x * h x) l * sum natS (fun y => p y * f y) l)))) b) (Nat.le_of_eq ?_)))
  · generalize sum natS p l = z; generalize sum natS (fun x => p x * h x) l = a; generalize sum natS (fun y => p y * f y) l = c
    generalize pw natS W n = w; generalize pw natS V n = v; generalize l.length = k; lib_nat
  · generalize sum natS p l = z; generalize sum natS (fun x => p x * h x) l = a; generalize sum natS (fun y => p y * f y) l = c
    generalize pw natS W n = w; generalize l.length = k; lib_nat

/-- **Spot check: rows (3, 1), (1, 3): V = 2, W = 4; with h = f = (1, 0) and p = 1 the sum after three steps is
36, and 2 · 36 = 4^3 + 2^3.** -/
theorem gap_check : 2 * itk natS [true, false] (fun x y => cond (xor x y) 1 3) (fun y => cond y 1 0) 3 true = 4 ^ 3 + 2 ^ 3 := by decide

end LibKernelGap

#print axioms LibKernelGap.row_split
#print axioms LibKernelGap.sum_p
#print axioms LibKernelGap.two_up
#print axioms LibKernelGap.two_lo
#print axioms LibKernelGap.bern
#print axioms LibKernelGap.pos_gap
#print axioms LibKernelGap.pos_two
#print axioms LibKernelGap.gap_check
