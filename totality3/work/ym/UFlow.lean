/-
  ym/UFlow — T45, G44e (fundamental-character ratio along bond moving): for any list A,
    c₁(A·A) ≤ 2 c₀(A·A)   (Σ_j A_j(A_{j+1} + A_{j−1}) ≤ 2 Σ_j A_j², Cauchy–Schwarz on adjacent pairs),
  i.e. u(A·A) = c₁/(2c₀) ≤ 1 after every bond move. Lean 4 core only, no axioms.
-/
import ym.HeatPair
import ym.QuatUnit

namespace UFlow

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- adjacent sum Σ A_j A_{j+1} -/
def adjS : List R → R
  | [] => K.zero
  | [_] => K.zero
  | x :: y :: r => K.add (K.mul x y) (adjS (y :: r))

/-- Σ A_j² -/
def sqS : List R → R
  | [] => K.zero
  | x :: r => K.add (K.mul x x) (sqS r)

theorem dot_co_self : ∀ a : List R, dot K 0 a (fun j => co K a j) = sqS K a
  | [] => rfl
  | x :: r => by
    show K.add (K.mul x x) (dot K 1 r (fun j => co K (x :: r) j)) = K.add (K.mul x x) (sqS K r)
    rw [dot_off K _ 1 r, dot_ext K _ (fun j => co K r j) (fun j => by rw [show 1 + j = j + 1 by lib_nat]; rfl) 0 r,
      dot_co_self r]

theorem dot_co_up : ∀ a : List R, dot K 0 a (fun j => co K a (j + 1)) = adjS K a
  | [] => rfl
  | [x] => by show K.add (K.mul x K.zero) K.zero = K.zero; rw [DetChain.mul_zero, K.zero_add]
  | x :: y :: r => by
    show K.add (K.mul x y) (dot K 1 (y :: r) (fun j => co K (x :: y :: r) (j + 1))) = K.add (K.mul x y) (adjS K (y :: r))
    rw [dot_off K _ 1 (y :: r), dot_ext K _ (fun j => co K (y :: r) (j + 1))
      (fun j => by rw [show 1 + j + 1 = j + 1 + 1 by lib_nat]; rfl) 0 (y :: r), dot_co_up (y :: r)]

theorem dot_co_cons : ∀ (x : R) (r : List R), dot K 0 r (fun j => co K (x :: r) j) = adjS K (x :: r)
  | _, [] => rfl
  | x, y :: r => by
    show K.add (K.mul y x) (dot K 1 r (fun j => co K (x :: y :: r) j)) = K.add (K.mul x y) (adjS K (y :: r))
    rw [dot_off K _ 1 r, dot_ext K _ (fun j => co K (y :: r) j) (fun j => by rw [show 1 + j = j + 1 by lib_nat]; rfl) 0 r,
      dot_co_cons y r, K.mul_comm]

theorem dot_co_down : ∀ a : List R, dot K 0 a (fun j => co K (K.zero :: a) j) = adjS K a
  | [] => rfl
  | x :: r => by
    show K.add (K.mul x K.zero) (dot K 1 r (fun j => co K (K.zero :: x :: r) j)) = adjS K (x :: r)
    rw [dot_off K _ 1 r, dot_ext K _ (fun j => co K (x :: r) j) (fun j => by rw [show 1 + j = j + 1 by lib_nat]; rfl) 0 r,
      dot_co_cons, DetChain.mul_zero, K.zero_add]

theorem amgm (x y : R) : O.le (K.add (K.mul x y) (K.mul x y)) (K.add (K.mul x x) (K.mul y y)) := by
  have h := O.add_le_add _ _ _ _ (QuatUnit.sq_nn K O (K.add x (K.neg y))) (O.le_refl (K.add (K.mul x y) (K.mul x y)))
  rw [K.zero_add] at h
  have e : K.add (K.mul (K.add x (K.neg y)) (K.add x (K.neg y))) (K.add (K.mul x y) (K.mul x y))
      = K.add (K.mul x x) (K.mul y y) := by lib_ring
  rw [e] at h; exact h

/-- 2 Σ A_jA_{j+1} + A₀² ≤ 2 Σ A_j² -/
theorem cs_adj : ∀ a : List R, O.le (K.add (K.add (adjS K a) (adjS K a)) (K.mul (co K a 0) (co K a 0)))
    (K.add (sqS K a) (sqS K a))
  | [] => by show O.le (K.add (K.add K.zero K.zero) (K.mul K.zero K.zero)) (K.add K.zero K.zero)
             rw [K.zero_add, DetChain.mul_zero, K.zero_add]; exact O.le_refl _
  | [x] => by
    show O.le (K.add (K.add K.zero K.zero) (K.mul x x)) (K.add (K.add (K.mul x x) K.zero) (K.add (K.mul x x) K.zero))
    rw [K.zero_add, K.zero_add, DetChain.add_zero']
    have := O.add_le_add _ _ _ _ (O.le_refl (K.mul x x)) (QuatUnit.sq_nn K O x)
    rw [DetChain.add_zero'] at this; exact this
  | x :: y :: r => by
    have ih := cs_adj (y :: r)
    have am := amgm K O x y
    show O.le (K.add (K.add (K.add (K.mul x y) (adjS K (y :: r))) (K.add (K.mul x y) (adjS K (y :: r)))) (K.mul x x))
      (K.add (K.add (K.mul x x) (sqS K (y :: r))) (K.add (K.mul x x) (sqS K (y :: r))))
    change O.le (K.add (K.add (adjS K (y :: r)) (adjS K (y :: r))) (K.mul y y)) (K.add (sqS K (y :: r)) (sqS K (y :: r))) at ih
    have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ am ih) (O.le_refl (K.mul x x))
    generalize adjS K (y :: r) = A at s ⊢; generalize sqS K (y :: r) = B at s ⊢
    have e1 : K.add (K.add (K.add (K.mul x y) (K.mul x y)) (K.add (K.add A A) (K.mul y y))) (K.mul x x)
        = K.add (K.add (K.add (K.add (K.mul x y) A) (K.add (K.mul x y) A)) (K.mul x x)) (K.mul y y) := by lib_ring
    have e2 : K.add (K.add (K.add (K.mul x x) (K.mul y y)) (K.add B B)) (K.mul x x)
        = K.add (K.add (K.add (K.mul x x) B) (K.add (K.mul x x) B)) (K.mul y y) := by lib_ring
    rw [e1, e2] at s
    have s2 := O.add_le_add _ _ _ _ s (O.le_refl (K.neg (K.mul y y)))
    have e3 : ∀ z, K.add (K.add z (K.mul y y)) (K.neg (K.mul y y)) = z := fun z => by lib_ring
    rw [e3, e3] at s2; exact s2

/-- **u(A·A) ≤ 1**: c₁(A·A) ≤ 2 c₀(A·A) -/
theorem c1_le_2c0 (a : List R) :
    O.le (MigdalCone.cgc K a a 1) (K.add (MigdalCone.cgc K a a 0) (MigdalCone.cgc K a a 0)) := by
  rw [cgc_one, cgc_zero, dot_fadd, dot_co_up, dot_co_down, dot_co_self]
  have h := cs_adj K O a
  have h2 := O.add_le_add _ _ _ _ (O.le_refl (K.add (adjS K a) (adjS K a))) (QuatUnit.sq_nn K O (co K a 0))
  rw [DetChain.add_zero'] at h2
  exact O.le_trans _ _ _ h2 h

/-- Dirichlet sum: Σ (A_j − A_{j+1})², with the last entry against 0 -/
def diffS : List R → R
  | [] => K.zero
  | [x] => K.mul x x
  | x :: y :: r => K.add (K.mul (K.add x (K.neg y)) (K.add x (K.neg y))) (diffS (y :: r))

/-- **Dirichlet identity**: 2 Σ A_j² = 2 Σ A_jA_{j+1} + A₀² + Σ (A_j − A_{j+1})² -/
theorem dirichlet : ∀ a : List R, K.add (sqS K a) (sqS K a)
    = K.add (K.add (K.add (adjS K a) (adjS K a)) (K.mul (co K a 0) (co K a 0))) (diffS K a)
  | [] => by show K.add K.zero K.zero = K.add (K.add (K.add K.zero K.zero) (K.mul K.zero K.zero)) K.zero; lib_ring
  | [x] => by
    show K.add (K.add (K.mul x x) K.zero) (K.add (K.mul x x) K.zero)
      = K.add (K.add (K.add K.zero K.zero) (K.mul x x)) (K.mul x x)
    lib_ring
  | x :: y :: r => by
    have ih := dirichlet (y :: r)
    change K.add (sqS K (y :: r)) (sqS K (y :: r))
      = K.add (K.add (K.add (adjS K (y :: r)) (adjS K (y :: r))) (K.mul y y)) (diffS K (y :: r)) at ih
    show K.add (K.add (K.mul x x) (sqS K (y :: r))) (K.add (K.mul x x) (sqS K (y :: r)))
      = K.add (K.add (K.add (K.add (K.mul x y) (adjS K (y :: r))) (K.add (K.mul x y) (adjS K (y :: r)))) (K.mul x x))
        (K.add (K.mul (K.add x (K.neg y)) (K.add x (K.neg y))) (diffS K (y :: r)))
    have e : K.add (K.add (K.mul x x) (sqS K (y :: r))) (K.add (K.mul x x) (sqS K (y :: r)))
        = K.add (K.add (K.mul x x) (K.mul x x)) (K.add (sqS K (y :: r)) (sqS K (y :: r))) := by lib_ring
    rw [e, ih]
    generalize adjS K (y :: r) = A; generalize diffS K (y :: r) = D
    lib_ring

/-- **gap of u after bond moving**: 2c₀(A·A) − c₁(A·A) = A₀² + Σ (A_j − A_{j+1})² -/
theorem u_gap (a : List R) :
    K.add (MigdalCone.cgc K a a 0) (MigdalCone.cgc K a a 0)
      = K.add (MigdalCone.cgc K a a 1) (K.add (K.mul (co K a 0) (co K a 0)) (diffS K a)) := by
  rw [cgc_one, cgc_zero, dot_fadd, dot_co_up, dot_co_down, dot_co_self, dirichlet]
  generalize adjS K a = A; generalize diffS K a = D
  lib_ring

end UFlow

#print axioms UFlow.amgm
#print axioms UFlow.cs_adj
#print axioms UFlow.c1_le_2c0
#print axioms UFlow.dirichlet
#print axioms UFlow.u_gap
