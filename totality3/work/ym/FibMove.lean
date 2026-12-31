/-
  ym/FibMove — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47b): the condition on the fibres from three inequalities.
  For two values x, x' of the chosen links: t(x) is the trace of the block at x, h(x,x') the sum of the squares of the block between x and x',
  D(x) = h(x,x).
    three     if D² ≤ κ h h₂ (the move to x' and to the opposite point x₂), h₂² ≤ D D(x₂) (Cauchy and Schwarz), D(x'), D(x₂) ≤ ρ D and
              t² ≤ c₀ D at x and at x' (the loss of the fibre at one value), then **t(x) t(x') ≤ c₀ ρ κ h(x,x')**
    fib       **the condition FibLoss.Fib with a weight β when β c₀ ρ κ ≤ c for every pair**; κ and ρ may grow with the distance
  Limit: with the comparison by second differences κ is expected to be bounded only when the side of the box is at most the scale of the
  weight (an estimate, not proved here).  The three inequalities are not proved here for the kernel of a slice.
  Over every ordered commutative ring with Rt in which 0 is decided.  Lean 4 core only, no axioms.
-/
import ym.FibLoss
import ym.PlaqMove
import ym.B3Box

namespace FibMove

open YMChain QBinom UVRec TwistGap GaussSum CellLoss PathShift FibLoss
open PlaqMove (mul_sq)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **three inequalities at one pair** -/
theorem three (rt : Rt K O) (dec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (D D1 D2 h h2 t t1 κ ρ c0 : R)
    (nD : O.le K.zero D) (nD1 : O.le K.zero D1) (nh : O.le K.zero h) (nh2 : O.le K.zero h2) (nκ : O.le K.zero κ) (nρ : O.le K.zero ρ) (nc : O.le K.zero c0)
    (mv : O.le (K.mul D D) (K.mul κ (K.mul h h2))) (cs : O.le (K.mul h2 h2) (K.mul D D2)) (r1 : O.le D1 (K.mul ρ D)) (r2 : O.le D2 (K.mul ρ D))
    (f : O.le (K.mul t t) (K.mul c0 D)) (f1 : O.le (K.mul t1 t1) (K.mul c0 D1)) :
    O.le (K.mul t t1) (K.mul (K.mul c0 (K.mul ρ κ)) h) := by
  have nr := O.mul_nonneg _ _ (O.mul_nonneg _ _ nc (O.mul_nonneg _ _ nρ nκ)) nh
  refine rt _ _ nr ?_
  have a1 : O.le (K.mul (K.mul t t) (K.mul t1 t1)) (K.mul (K.mul c0 D) (K.mul c0 D1)) := mul_sq K O _ _ _ _ (sq0 K O t) (O.mul_nonneg _ _ nc nD1) f f1
  have e1 : K.mul (K.mul t t1) (K.mul t t1) = K.mul (K.mul t t) (K.mul t1 t1) := by lib_ring
  rw [e1]
  refine O.le_trans _ _ _ a1 ?_
  cases dec D with
  | inl z =>
    have q := sq0 K O (K.mul (K.mul c0 (K.mul ρ κ)) h)
    have e : K.mul (K.mul c0 D) (K.mul c0 D1) = K.zero := by
      rw [z]
      lib_ring
    rw [e]
    exact q
  | inr z =>
    have DD : Pos K O (K.mul D D) := ⟨O.mul_nonneg _ _ nD nD, fun e => z (O.pos_mul_eq_zero D D nD z e)⟩
    have n1 := O.mul_nonneg _ _ nκ (O.mul_nonneg _ _ nh nh2)
    have b1 := mul_sq K O _ _ _ _ (O.mul_nonneg _ _ nD nD) n1 mv mv
    have b2 : O.le (K.mul h2 h2) (K.mul D (K.mul ρ D)) := O.le_trans _ _ _ cs (mul_sq K O _ _ _ _ nD (O.mul_nonneg _ _ nρ nD) (O.le_refl D) r2)
    have b3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (sq0 K O κ) (sq0 K O h)) (to_sub K O _ _ b2)
    have b4 : O.le (K.mul (K.mul D D) (K.mul D D)) (K.mul (K.mul D D) (K.mul ρ (K.mul (K.mul κ κ) (K.mul h h)))) := by
      refine O.le_trans _ _ _ b1 (of_cert K O _ _ _ b3 ?_)
      lib_ring
    have b5 := B3Box.cancelN K O _ _ _ DD b4
    -- D² ≤ ρ κ² h²
    have c1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (sq0 K O c0) nD) (to_sub K O _ _ r1)
    have c2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (sq0 K O c0) nρ) (to_sub K O _ _ b5)
    refine of_cert K O _ _ _ (nn_add K O _ _ c1 c2) ?_
    lib_ring

section
variable {A B : Type} (w' : B → R) (l' : List B) (M : A × B → A × B → R) (β : A → A → R) (c c0 : R)

/-- **the condition on the fibres** -/
theorem fib (rt : Rt K O) (dec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (w0 : ∀ y, O.le K.zero (w' y)) (nc : O.le K.zero c0) (b0 : ∀ x x', O.le K.zero (β x x'))
    (op : A → A → A) (κ ρ : A → A → R) (nκ : ∀ x x', O.le K.zero (κ x x')) (nρ : ∀ x x', O.le K.zero (ρ x x'))
    (mv : ∀ x x', O.le (K.mul (ov K w' l' M x x) (ov K w' l' M x x)) (K.mul (κ x x') (K.mul (ov K w' l' M x x') (ov K w' l' M x (op x x')))))
    (cs : ∀ x x', O.le (K.mul (ov K w' l' M x x') (ov K w' l' M x x')) (K.mul (ov K w' l' M x x) (ov K w' l' M x' x')))
    (r1 : ∀ x x', O.le (ov K w' l' M x' x') (K.mul (ρ x x') (ov K w' l' M x x)))
    (r2 : ∀ x x', O.le (ov K w' l' M (op x x') (op x x')) (K.mul (ρ x x') (ov K w' l' M x x)))
    (f : ∀ x, O.le (K.mul (dg K w' l' M x) (dg K w' l' M x)) (K.mul c0 (ov K w' l' M x x)))
    (hc : ∀ x x', O.le (K.mul (β x x') (K.mul c0 (K.mul (ρ x x') (κ x x')))) c) : Fib K O w' l' M β c := fun x x' => by
  have no : ∀ u v, O.le K.zero (ov K w' l' M u v) := fun u v => CubeMono.I_nn K O w' l' w0 _ (fun y => CubeMono.I_nn K O w' l' w0 _ (fun y' => sq0 K O _))
  have h := three K O rt dec _ _ _ _ _ _ _ _ _ _ (no x x) (no x' x') (no x x') (no x (op x x')) (nκ x x') (nρ x x') nc (mv x x') (cs x (op x x')) (r1 x x') (r2 x x') (f x) (f x')
  have a := O.mul_nonneg _ _ (b0 x x') (to_sub K O _ _ h)
  have b := O.mul_nonneg _ _ (to_sub K O _ _ (hc x x')) (no x x')
  refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
  generalize ov K w' l' M x x' = h'
  generalize dg K w' l' M x = t
  generalize dg K w' l' M x' = t'
  generalize β x x' = b'
  generalize ρ x x' = r'
  generalize κ x x' = k'
  lib_ring
end

end FibMove

#print axioms FibMove.three
#print axioms FibMove.fib
