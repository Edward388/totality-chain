/-
  lib/KernelPerron.lean — T46 shared library: exact loss of memory for a finite transfer kernel with a given right
  eigenvector (lib/KernelMix is the case v = 1).
    The kernel is T(x, y) = v(x) q(y) + u(x, y) and T v = W v.
    split        T^n f (x) = v(x) c_n + u^n f (x) with c_n independent of x
    loss         v(x') T^n f (x) + v(x) u^n f (x') = v(x) T^n f (x') + v(x') u^n f (x)
    inv_it       a left eigenvector p:  Σ p T^n f = W^n Σ p f
    project      (Σ p v) T^n f (x) + v(x) Σ p u^n f = W^n v(x) Σ p f + (Σ p v) u^n f (x)
    two_point    the two-point sum Σ k T^n f for any weight k, exactly
    u_eig        u v = (W - Σ q v) v, written without subtraction
    bnd_v        in Nat: u v ≤ V v and f ≤ M v  ->  u^n f ≤ V^n M v
    perron_check spot check
  The identities hold in any commutative semiring.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KernelMix

namespace LibKernelPerron
open LibSum LibSemi LibKernelMix

section Semi
variable {R : Type} (K : CSemi R) {X : Type} (l : List X)
  (T u : X → X → R) (v q : X → R) (W : R) (hT : ∀ x y, T x y = K.add (K.mul (v x) (q y)) (u x y))
  (hv : ∀ x, sum K (fun y => K.mul (T x y) (v y)) l = K.mul W (v x))

include hT hv in
/-- **T^n f is u^n f plus a multiple of the eigenvector.** -/
theorem split (f : X → R) : ∀ n x, itk K l T f n x = K.add (K.mul (v x) (cs K l u q W f n)) (itk K l u f n x)
  | 0, x => by show f x = K.add (K.mul (v x) K.zero) (f x); lib_semi
  | n + 1, x => by
    show sum K (fun y => K.mul (T x y) (itk K l T f n y)) l
      = K.add (K.mul (v x) (K.add (K.mul W (cs K l u q W f n)) (sum K (fun y => K.mul (q y) (itk K l u f n y)) l)))
          (sum K (fun y => K.mul (u x y) (itk K l u f n y)) l)
    rw [sum_ext K _ (fun y => K.add (K.mul (K.mul (T x y) (v y)) (cs K l u q W f n))
        (K.add (K.mul (v x) (K.mul (q y) (itk K l u f n y))) (K.mul (u x y) (itk K l u f n y)))) (fun y => by
          have e : K.mul (T x y) (itk K l T f n y) = K.add (K.mul (K.mul (T x y) (v y)) (cs K l u q W f n)) (K.mul (T x y) (itk K l u f n y)) := by
            rw [split f n y]; generalize cs K l u q W f n = c; generalize itk K l u f n y = e; lib_semi
          rw [e]
          refine congrArg (K.add _) ?_
          rw [hT x y]; generalize itk K l u f n y = e; lib_semi) l, sum_add, sum_add, ← sum_mul, ← mul_sum, hv]
    generalize cs K l u q W f n = c
    generalize sum K (fun y => K.mul (q y) (itk K l u f n y)) l = a
    generalize sum K (fun y => K.mul (u x y) (itk K l u f n y)) l = b
    lib_semi

include hT hv in
/-- **Exact loss of memory.** -/
theorem loss (f : X → R) (n : Nat) (x x' : X) : K.add (K.mul (v x') (itk K l T f n x)) (K.mul (v x) (itk K l u f n x'))
    = K.add (K.mul (v x) (itk K l T f n x')) (K.mul (v x') (itk K l u f n x)) := by
  rw [split K l T u v q W hT hv f n x, split K l T u v q W hT hv f n x']
  generalize cs K l u q W f n = c; generalize itk K l u f n x = a; generalize itk K l u f n x' = b
  lib_semi

include hT hv in
/-- **The eigenvalue of u on the same vector.** -/
theorem u_eig (x : X) : K.add (K.mul (sum K (fun y => K.mul (q y) (v y)) l) (v x)) (sum K (fun y => K.mul (u x y) (v y)) l) = K.mul W (v x) := by
  rw [← hv x, sum_ext K (fun y => K.mul (T x y) (v y)) (fun y => K.add (K.mul (v x) (K.mul (q y) (v y))) (K.mul (u x y) (v y))) (fun y => by
      rw [hT x y]; lib_semi) l, sum_add, ← mul_sum, K.mul_comm (v x)]

variable (p : X → R) (hp : ∀ y, sum K (fun x => K.mul (p x) (T x y)) l = K.mul W (p y))

include hT hv hp in
/-- **Projection on the eigenvector, exact.** -/
theorem project (f : X → R) (n : Nat) (x : X) :
    K.add (K.mul (sum K (fun y => K.mul (p y) (v y)) l) (itk K l T f n x)) (K.mul (v x) (sum K (fun y => K.mul (p y) (itk K l u f n y)) l))
      = K.add (K.mul (pw K W n) (K.mul (v x) (sum K (fun y => K.mul (p y) (f y)) l)))
          (K.mul (sum K (fun y => K.mul (p y) (v y)) l) (itk K l u f n x)) := by
  have i : K.mul (pw K W n) (sum K (fun y => K.mul (p y) (f y)) l)
      = K.add (K.mul (sum K (fun y => K.mul (p y) (v y)) l) (cs K l u q W f n)) (sum K (fun y => K.mul (p y) (itk K l u f n y)) l) := by
    rw [← inv_it K l T W p hp f n, sum_mul, ← sum_add]
    exact sum_ext K _ _ (fun y => by
      rw [split K l T u v q W hT hv f n y]; generalize cs K l u q W f n = c; generalize itk K l u f n y = e; lib_semi) l
  rw [mul_left_comm' K (pw K W n), i, split K l T u v q W hT hv f n x]
  generalize cs K l u q W f n = c; generalize itk K l u f n x = a; generalize sum K (fun y => K.mul (p y) (v y)) l = z
  generalize sum K (fun y => K.mul (p y) (itk K l u f n y)) l = b
  lib_semi

include hT hv hp in
/-- **Two-point sums with any weight k.** -/
theorem two_point (k f : X → R) (n : Nat) :
    K.add (K.mul (sum K (fun y => K.mul (p y) (v y)) l) (sum K (fun x => K.mul (k x) (itk K l T f n x)) l))
        (K.mul (sum K (fun x => K.mul (k x) (v x)) l) (sum K (fun y => K.mul (p y) (itk K l u f n y)) l))
      = K.add (K.mul (pw K W n) (K.mul (sum K (fun x => K.mul (k x) (v x)) l) (sum K (fun y => K.mul (p y) (f y)) l)))
          (K.mul (sum K (fun y => K.mul (p y) (v y)) l) (sum K (fun x => K.mul (k x) (itk K l u f n x)) l)) := by
  have s := sum_ext K _ _ (fun x => congrArg (K.mul (k x)) (project K l T u v q W hT hv p hp f n x)) l
  rw [sum_mul K (sum K (fun y => K.mul (p y) (itk K l u f n y)) l) (fun x => K.mul (k x) (v x)) l, mul_sum, ← sum_add,
    sum_mul K (sum K (fun y => K.mul (p y) (f y)) l) (fun x => K.mul (k x) (v x)) l, mul_sum, mul_sum, ← sum_add]
  refine Eq.trans (sum_ext K _ _ (fun x => ?_) l) (s.trans (sum_ext K _ _ (fun x => ?_) l))
  · generalize itk K l T f n x = a; generalize sum K (fun y => K.mul (p y) (itk K l u f n y)) l = b
    generalize sum K (fun y => K.mul (p y) (v y)) l = z; lib_semi
  · generalize itk K l u f n x = a; generalize sum K (fun y => K.mul (p y) (f y)) l = b
    generalize sum K (fun y => K.mul (p y) (v y)) l = z; generalize pw K W n = w; lib_semi

end Semi

/-- **The bound for n steps: if u v ≤ V v and f ≤ M v then u^n f ≤ V^n M v.** -/
theorem bnd_v {X : Type} (l : List X) (u : X → X → Nat) (v : X → Nat) (V M : Nat) (hV : ∀ x, sum natS (fun y => u x y * v y) l ≤ V * v x)
    (f : X → Nat) (hf : ∀ x, f x ≤ M * v x) : ∀ n x, itk natS l u f n x ≤ pw natS V n * M * v x
  | 0, x => Nat.le_trans (hf x) (Nat.le_of_eq (show M * v x = 1 * M * v x by lib_nat))
  | n + 1, x => by
    show sum natS (fun y => u x y * itk natS l u f n y) l ≤ pw natS V n * V * M * v x
    refine Nat.le_trans (LibKernelMix.sum_le _ (fun y => (pw natS V n * M) * (u x y * v y)) (fun y =>
      Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (bnd_v l u v V M hV f hf n y)) (Nat.le_of_eq (by
        generalize pw natS V n = a; generalize u x y = b; lib_nat))) l) ?_
    rw [← show (pw natS V n * M) * sum natS (fun y => u x y * v y) l = sum natS (fun y => (pw natS V n * M) * (u x y * v y)) l from mul_sum natS _ _ l]
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (hV x)) (Nat.le_of_eq ?_)
    generalize pw natS V n = a; lib_nat

/-- **Spot check: rows (2, 2), (2, 5) with eigenvector (1, 2) and eigenvalue 6, left eigenvector (1, 2), total Σ p v = 5:
two steps on (1, 0) give 8 = (36 + 4) / 5 at the first state.** -/
theorem perron_check : (∀ x, sum natS (fun y => cond x (cond y 2 2) (cond y 2 5) * cond y 1 2) [true, false] = 6 * cond x 1 2) ∧
    5 * itk natS [true, false] (fun x y => cond x (cond y 2 2) (cond y 2 5)) (fun y => cond y 1 0) 2 true = 6 ^ 2 + 4 :=
  ⟨fun x => by cases x <;> rfl, by decide⟩

end LibKernelPerron

#print axioms LibKernelPerron.split
#print axioms LibKernelPerron.loss
#print axioms LibKernelPerron.u_eig
#print axioms LibKernelPerron.project
#print axioms LibKernelPerron.two_point
#print axioms LibKernelPerron.bnd_v
#print axioms LibKernelPerron.perron_check
