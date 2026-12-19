/-
  lib/KernelMix.lean — T46 shared library: exact loss of memory for a finite transition kernel with a rank-one part
  (the kernel form of lib/GaugeMix).
    The kernel on a finite list of states is T(x, y) = q(y) + u(x, y), and every row of T has the sum W.
    ks T f x      Σ_y T(x, y) f(y);   itk n  its n-th iterate
    loss         T^n f (x) + u^n f (x') = T^n f (x') + u^n f (x)        (exact, for every n and f)
    inv_meas     a left invariant weight p with total Z:  Z T^n f (x) + Σ p u^n f = W^n Σ p f + Z u^n f (x)
    two_point    Σ_x p(x) h(x) T^n f (x) compared with its factorised value, exactly
    bnd          weights in Nat, rows of u at most V:  u^n f ≤ V^n M when f ≤ M
    loss_bd      T^n f (x) ≤ T^n f (x') + V^n M
    kmix_check   spot check
  The identities hold in any commutative semiring.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SemiTac
import lib.Sum

namespace LibKernelMix
open LibSum LibSemi

section Semi
variable {R : Type} (K : CSemi R) {X : Type} (l : List X)

/-- The kernel acting on functions. -/
def ks (T : X → X → R) (f : X → R) (x : X) : R := sum K (fun y => K.mul (T x y) (f y)) l

def itk (T : X → X → R) (f : X → R) : Nat → X → R
  | 0 => f
  | n + 1 => ks K l T (itk T f n)

theorem ks_congr (T : X → X → R) (f f' : X → R) (h : ∀ x, f x = f' x) (x : X) : ks K l T f x = ks K l T f' x :=
  sum_ext K _ _ (fun y => by rw [h y]) l

variable (T u : X → X → R) (q : X → R) (W : R) (hT : ∀ x y, T x y = K.add (q y) (u x y))
  (hW : ∀ x, sum K (T x) l = W)

/-- The common constant of T^n and u^n. -/
def cs (f : X → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (K.mul W (cs f n)) (sum K (fun y => K.mul (q y) (itk K l u f n y)) l)

include hT hW in
/-- **T^n f is u^n f plus a constant.** -/
theorem split (f : X → R) : ∀ n x, itk K l T f n x = K.add (cs K l u q W f n) (itk K l u f n x)
  | 0, x => (K.zero_add _).symm
  | n + 1, x => by
    show sum K (fun y => K.mul (T x y) (itk K l T f n y)) l = _
    rw [sum_ext K _ (fun y => K.add (K.mul (T x y) (cs K l u q W f n))
        (K.add (K.mul (q y) (itk K l u f n y)) (K.mul (u x y) (itk K l u f n y)))) (fun y => by
          rw [split f n y, hT x y]; generalize q y = a; generalize u x y = b; generalize cs K l u q W f n = c
          generalize itk K l u f n y = e; lib_semi) l, sum_add, sum_add, ← sum_mul, hW, ← K.add_assoc]
    rfl

include hT hW in
/-- **Exact loss of memory.** -/
theorem loss (f : X → R) (n : Nat) (x x' : X) : K.add (itk K l T f n x) (itk K l u f n x') = K.add (itk K l T f n x') (itk K l u f n x) := by
  rw [split K l T u q W hT hW f n x, split K l T u q W hT hW f n x']
  generalize cs K l u q W f n = c; generalize itk K l u f n x = a; generalize itk K l u f n x' = b
  lib_semi

variable (p : X → R) (hp : ∀ y, sum K (fun x => K.mul (p x) (T x y)) l = K.mul W (p y))

include hp in
/-- **Invariant weights.** -/
theorem inv_it (f : X → R) : ∀ n, sum K (fun x => K.mul (p x) (itk K l T f n x)) l = K.mul (pw K W n) (sum K (fun x => K.mul (p x) (f x)) l)
  | 0 => (K.one_mul _).symm
  | n + 1 => by
    show sum K (fun x => K.mul (p x) (sum K (fun y => K.mul (T x y) (itk K l T f n y)) l)) l = _
    rw [sum_ext K _ (fun x => sum K (fun y => K.mul (K.mul (p x) (T x y)) (itk K l T f n y)) l) (fun x => by
        rw [mul_sum]; exact sum_ext K _ _ (fun y => (K.mul_assoc _ _ _).symm) l) l, sum_swap,
      sum_ext K _ (fun y => K.mul W (K.mul (p y) (itk K l T f n y))) (fun y => by rw [← sum_mul, hp, K.mul_assoc]) l,
      ← mul_sum, inv_it f n, ← K.mul_assoc]
    exact congrArg (fun z => K.mul z _) (K.mul_comm _ _)

include hT hW hp in
/-- **Approach to the invariant weight, exact.** -/
theorem inv_meas (f : X → R) (n : Nat) (x : X) :
    K.add (K.mul (sum K p l) (itk K l T f n x)) (sum K (fun y => K.mul (p y) (itk K l u f n y)) l)
      = K.add (K.mul (pw K W n) (sum K (fun y => K.mul (p y) (f y)) l)) (K.mul (sum K p l) (itk K l u f n x)) := by
  rw [← inv_it K l T W p hp f n, sum_ext K (fun y => K.mul (p y) (itk K l T f n y)) (fun y => K.add (K.mul (p y) (cs K l u q W f n)) (K.mul (p y) (itk K l u f n y))) (fun y => by
      rw [split K l T u q W hT hW f n y, K.distrib]) l, sum_add, ← sum_mul, split K l T u q W hT hW f n x]
  generalize cs K l u q W f n = c; generalize itk K l u f n x = a; generalize sum K p l = z
  generalize sum K (fun y => K.mul (p y) (itk K l u f n y)) l = b
  lib_semi

include hT hW hp in
/-- **Two-point functions: exact factorisation with the correction carried by u^n.** -/
theorem two_point (h f : X → R) (n : Nat) :
    K.add (K.mul (sum K p l) (sum K (fun x => K.mul (K.mul (p x) (h x)) (itk K l T f n x)) l))
        (K.mul (sum K (fun x => K.mul (p x) (h x)) l) (sum K (fun y => K.mul (p y) (itk K l u f n y)) l))
      = K.add (K.mul (pw K W n) (K.mul (sum K (fun x => K.mul (p x) (h x)) l) (sum K (fun y => K.mul (p y) (f y)) l)))
          (K.mul (sum K p l) (sum K (fun x => K.mul (K.mul (p x) (h x)) (itk K l u f n x)) l)) := by
  have e : ∀ x, K.add (K.mul (sum K p l) (K.mul (K.mul (p x) (h x)) (itk K l T f n x)))
        (K.mul (K.mul (p x) (h x)) (sum K (fun y => K.mul (p y) (itk K l u f n y)) l))
      = K.add (K.mul (K.mul (p x) (h x)) (K.mul (pw K W n) (sum K (fun y => K.mul (p y) (f y)) l)))
          (K.mul (sum K p l) (K.mul (K.mul (p x) (h x)) (itk K l u f n x))) := fun x => by
    have i := congrArg (K.mul (K.mul (p x) (h x))) (inv_meas K l T u q W hT hW p hp f n x)
    rw [K.distrib, K.distrib, mul_left_comm' K _ (sum K p l), mul_left_comm' K _ (sum K p l)] at i
    exact i
  have s := sum_ext K _ _ e l
  rw [sum_add, sum_add, ← mul_sum, ← mul_sum, ← sum_mul, ← sum_mul] at s
  rw [s, mul_left_comm' K (pw K W n)]

end Semi

/-! ## Bounds in the natural numbers -/

section Nat
variable {X : Type} (l : List X) (T u : X → X → Nat) (q : X → Nat) (W V : Nat)

theorem sum_le (f h : X → Nat) (e : ∀ x, f x ≤ h x) : ∀ l : List X, sum natS f l ≤ sum natS h l
  | [] => Nat.le_refl _
  | a :: l => Nat.add_le_add (e a) (sum_le f h e l)

theorem bnd (hV : ∀ x, sum natS (u x) l ≤ V) (f : X → Nat) (M : Nat) (hf : ∀ x, f x ≤ M) : ∀ n x, itk natS l u f n x ≤ pw natS V n * M
  | 0, x => Nat.le_trans (hf x) (Nat.le_of_eq (show M = 1 * M by lib_nat))
  | n + 1, x => by
    show sum natS (fun y => u x y * itk natS l u f n y) l ≤ pw natS V n * V * M
    refine Nat.le_trans (sum_le _ (fun y => u x y * (pw natS V n * M)) (fun y => Nat.mul_le_mul (Nat.le_refl _) (bnd hV f M hf n y)) l) ?_
    rw [← show sum natS (u x) l * (pw natS V n * M) = sum natS (fun y => u x y * (pw natS V n * M)) l from sum_mul natS _ _ l]
    refine Nat.le_trans (Nat.mul_le_mul (hV x) (Nat.le_refl _)) (Nat.le_of_eq ?_)
    generalize pw natS V n = a; lib_nat

/-- **Exponential loss of memory.** -/
theorem loss_bd (hT : ∀ x y, T x y = q y + u x y) (hW : ∀ x, sum natS (T x) l = W) (hV : ∀ x, sum natS (u x) l ≤ V)
    (f : X → Nat) (M : Nat) (hf : ∀ x, f x ≤ M) (n : Nat) (x x' : X) : itk natS l T f n x ≤ itk natS l T f n x' + pw natS V n * M :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (loss natS l T u q W hT hW f n x x'))
    (Nat.add_le_add (Nat.le_refl _) (bnd l u V hV f M hf n x)))

end Nat

/-- **Spot check: a two-state kernel with rows (3, 1), (1, 3), so q = (1, 1) and V = 2: the values after three steps on
the function (1, 0) are 36 and 28, and they differ by 2^3.** -/
theorem kmix_check : itk natS [true, false] (fun x y => cond (xor x y) 1 3) (fun y => cond y 1 0) 3 true = 36 ∧
    itk natS [true, false] (fun x y => cond (xor x y) 1 3) (fun y => cond y 1 0) 3 false = 28 := by decide

end LibKernelMix

#print axioms LibKernelMix.ks_congr
#print axioms LibKernelMix.split
#print axioms LibKernelMix.loss
#print axioms LibKernelMix.inv_it
#print axioms LibKernelMix.inv_meas
#print axioms LibKernelMix.two_point
#print axioms LibKernelMix.sum_le
#print axioms LibKernelMix.bnd
#print axioms LibKernelMix.loss_bd
#print axioms LibKernelMix.kmix_check
