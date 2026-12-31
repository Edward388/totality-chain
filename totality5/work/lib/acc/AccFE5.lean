/-
  lib/acc/AccFE5.lean — T46 shared library, P vs NP cell 5' (round 882, ladder FE). **Constant second count bit on
  fibers forces 16^n <= 2 6^r 15^n.** If the second count bit b2(|x|) of every assignment x of n inputs is a function
  top of the weighted sum thS n x (zr r) in Z_6^r (any weights, any top function), then on each fiber the numbers of
  ones lie in {0,1} or in {2,3} mod 4, so 2 (A^2 + B^2) >= tot^2 (fiber_sq); with Cauchy-Schwarz over the 6^r fibers
  (cs6: (sum f)^2 <= 6^r sum f^2), sum tot = 2^n (AccFE4.n_total) and 4^n E <= 15^n (AccFE3.e_bound) this gives
  16^n <= 2 6^r 15^n (fe_main, as an Int.NonNeg statement). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFE4
namespace LibAccFE5
set_option autoImplicit false
open LibMod (md)
open LibAccFE1 (s6 sumV sumV_congr sumV_add sumV_smul)
open LibAccFE2 (dg6 le0_of_nn nn_of_le0 sq_nn)
open LibAccFE3 (N A B E e_bound)
open LibAccFE4 (thS cnt tot zr len n_total n_witness N_nonneg)
open LibAccSubXorTop (b2f)

/-- The class of s mod 4 for the second count bit. -/
def cl : Nat → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | 3 => true
  | _ => false

theorem four_pos : 0 < 4 := Nat.succ_pos 3

theorem b2f_md : ∀ m, b2f m = cl (md 4 m)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | m + 4 => by
    show b2f m = cl (md 4 (m + 4))
    rw [b2f_md m, show m + 4 = m + 4 * 1 from rfl, LibMod.md_add_mul four_pos m 1]

/-- Sums over valid digit lists only see valid lists. -/
theorem sumV_nn (r : Nat) : ∀ (f : List Nat → Int), (∀ v, len v = r → dg6 v = true → Int.NonNeg (f v)) → Int.NonNeg (sumV r f) := by
  induction r with
  | zero => intro f h; exact h [] rfl rfl
  | succ r ih =>
    intro f h
    have q : ∀ u, u < 6 → Int.NonNeg (sumV r (fun v => f (u :: v))) := fun u hu => ih _ (fun v hl hd => h (u :: v)
      (by show len v + 1 = r + 1; rw [hl]) (by
        show (Nat.blt u 6 && dg6 v) = true
        rw [hd, show Nat.blt u 6 = true from Nat.ble_eq_true_of_le hu]; rfl))
    show Int.NonNeg (s6 (fun u => sumV r (fun v => f (u :: v))))
    dsimp only [s6]
    have h0 := q 0 (by decide); have h1 := q 1 (by decide); have h2 := q 2 (by decide)
    have h3 := q 3 (by decide); have h4 := q 4 (by decide); have h5 := q 5 (by decide)
    generalize sumV r (fun v => f (0 :: v)) = a0 at h0 ⊢; generalize sumV r (fun v => f (1 :: v)) = a1 at h1 ⊢
    generalize sumV r (fun v => f (2 :: v)) = a2 at h2 ⊢; generalize sumV r (fun v => f (3 :: v)) = a3 at h3 ⊢
    generalize sumV r (fun v => f (4 :: v)) = a4 at h4 ⊢; generalize sumV r (fun v => f (5 :: v)) = a5 at h5 ⊢
    cases h0 with | mk b0 => cases h1 with | mk b1 => cases h2 with | mk b2 => cases h3 with | mk b3 =>
    cases h4 with | mk b4 => cases h5 with | mk b5 => exact Int.NonNeg.mk (b0 + b1 + b2 + b3 + b4 + b5)

/-- Six-term Cauchy-Schwarz as an identity. -/
theorem cs6_six (a0 a1 a2 a3 a4 a5 : Int) : Int.NonNeg (6 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5)
    - (a0 + a1 + a2 + a3 + a4 + a5) * (a0 + a1 + a2 + a3 + a4 + a5)) := by
  have e : 6 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5) - (a0 + a1 + a2 + a3 + a4 + a5) * (a0 + a1 + a2 + a3 + a4 + a5)
      = (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) + (a0 - a4) * (a0 - a4) + (a0 - a5) * (a0 - a5)
      + (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a1 - a4) * (a1 - a4) + (a1 - a5) * (a1 - a5)
      + (a2 - a3) * (a2 - a3) + (a2 - a4) * (a2 - a4) + (a2 - a5) * (a2 - a5)
      + (a3 - a4) * (a3 - a4) + (a3 - a5) * (a3 - a5) + (a4 - a5) * (a4 - a5) := by lib_int
  rw [e]
  have s := fun x : Int => nn_of_le0 (sq_nn x)
  have t01 := s (a0 - a1); have t02 := s (a0 - a2); have t03 := s (a0 - a3); have t04 := s (a0 - a4); have t05 := s (a0 - a5)
  have t12 := s (a1 - a2); have t13 := s (a1 - a3); have t14 := s (a1 - a4); have t15 := s (a1 - a5)
  have t23 := s (a2 - a3); have t24 := s (a2 - a4); have t25 := s (a2 - a5)
  have t34 := s (a3 - a4); have t35 := s (a3 - a5); have t45 := s (a4 - a5)
  generalize (a0 - a1) * (a0 - a1) = c1 at t01 ⊢; generalize (a0 - a2) * (a0 - a2) = c2 at t02 ⊢
  generalize (a0 - a3) * (a0 - a3) = c3 at t03 ⊢; generalize (a0 - a4) * (a0 - a4) = c4 at t04 ⊢
  generalize (a0 - a5) * (a0 - a5) = c5 at t05 ⊢; generalize (a1 - a2) * (a1 - a2) = c6 at t12 ⊢
  generalize (a1 - a3) * (a1 - a3) = c7 at t13 ⊢; generalize (a1 - a4) * (a1 - a4) = c8 at t14 ⊢
  generalize (a1 - a5) * (a1 - a5) = c9 at t15 ⊢; generalize (a2 - a3) * (a2 - a3) = c10 at t23 ⊢
  generalize (a2 - a4) * (a2 - a4) = c11 at t24 ⊢; generalize (a2 - a5) * (a2 - a5) = c12 at t25 ⊢
  generalize (a3 - a4) * (a3 - a4) = c13 at t34 ⊢; generalize (a3 - a5) * (a3 - a5) = c14 at t35 ⊢
  generalize (a4 - a5) * (a4 - a5) = c15 at t45 ⊢
  cases t01 with | mk d1 => cases t02 with | mk d2 => cases t03 with | mk d3 => cases t04 with | mk d4 =>
  cases t05 with | mk d5 => cases t12 with | mk d6 => cases t13 with | mk d7 => cases t14 with | mk d8 =>
  cases t15 with | mk d9 => cases t23 with | mk d10 => cases t24 with | mk d11 => cases t25 with | mk d12 =>
  cases t34 with | mk d13 => cases t35 with | mk d14 => cases t45 with | mk d15 =>
  exact Int.NonNeg.mk (d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9 + d10 + d11 + d12 + d13 + d14 + d15)

/-- **Cauchy-Schwarz over Z_6^r: (sum f)^2 <= 6^r sum f^2.** -/
theorem cs6 : ∀ (r : Nat) (f : List Nat → Int),
    Int.NonNeg (((6 ^ r : Nat) : Int) * sumV r (fun v => f v * f v) - sumV r f * sumV r f)
  | 0, f => by
    show Int.NonNeg (1 * (f [] * f []) - f [] * f [])
    rw [show (1 : Int) * (f [] * f []) - f [] * f [] = 0 by lib_int]; exact Int.NonNeg.mk 0
  | r + 1, f => by
    have q : ∀ u, Int.NonNeg (((6 ^ r : Nat) : Int) * sumV r (fun v => f (u :: v) * f (u :: v))
        - sumV r (fun v => f (u :: v)) * sumV r (fun v => f (u :: v))) := fun u => cs6 r (fun v => f (u :: v))
    have c := cs6_six (sumV r (fun v => f (0 :: v))) (sumV r (fun v => f (1 :: v))) (sumV r (fun v => f (2 :: v)))
      (sumV r (fun v => f (3 :: v))) (sumV r (fun v => f (4 :: v))) (sumV r (fun v => f (5 :: v)))
    show Int.NonNeg (((6 ^ (r + 1) : Nat) : Int) * s6 (fun u => sumV r (fun v => f (u :: v) * f (u :: v)))
      - s6 (fun u => sumV r (fun v => f (u :: v))) * s6 (fun u => sumV r (fun v => f (u :: v))))
    dsimp only [s6]
    rw [show ((6 ^ (r + 1) : Nat) : Int) = ((6 ^ r : Nat) : Int) * 6 by rw [Nat.pow_succ]; rfl]
    have q0 := q 0; have q1 := q 1; have q2 := q 2; have q3 := q 3; have q4 := q 4; have q5 := q 5
    generalize ((6 ^ r : Nat) : Int) = M at q0 q1 q2 q3 q4 q5 ⊢
    generalize sumV r (fun v => f (0 :: v)) = a0 at q0 c ⊢; generalize sumV r (fun v => f (1 :: v)) = a1 at q1 c ⊢
    generalize sumV r (fun v => f (2 :: v)) = a2 at q2 c ⊢; generalize sumV r (fun v => f (3 :: v)) = a3 at q3 c ⊢
    generalize sumV r (fun v => f (4 :: v)) = a4 at q4 c ⊢; generalize sumV r (fun v => f (5 :: v)) = a5 at q5 c ⊢
    generalize sumV r (fun v => f (0 :: v) * f (0 :: v)) = b0 at q0 ⊢; generalize sumV r (fun v => f (1 :: v) * f (1 :: v)) = b1 at q1 ⊢
    generalize sumV r (fun v => f (2 :: v) * f (2 :: v)) = b2 at q2 ⊢; generalize sumV r (fun v => f (3 :: v) * f (3 :: v)) = b3 at q3 ⊢
    generalize sumV r (fun v => f (4 :: v) * f (4 :: v)) = b4 at q4 ⊢; generalize sumV r (fun v => f (5 :: v) * f (5 :: v)) = b5 at q5 ⊢
    have e : M * 6 * (b0 + b1 + b2 + b3 + b4 + b5) - (a0 + a1 + a2 + a3 + a4 + a5) * (a0 + a1 + a2 + a3 + a4 + a5)
        = 6 * (M * b0 - a0 * a0) + 6 * (M * b1 - a1 * a1) + 6 * (M * b2 - a2 * a2) + 6 * (M * b3 - a3 * a3)
          + 6 * (M * b4 - a4 * a4) + 6 * (M * b5 - a5 * a5)
          + (6 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5) - (a0 + a1 + a2 + a3 + a4 + a5) * (a0 + a1 + a2 + a3 + a4 + a5)) := by
      lib_int
    rw [e]
    generalize M * b0 - a0 * a0 = z0 at q0 ⊢; generalize M * b1 - a1 * a1 = z1 at q1 ⊢; generalize M * b2 - a2 * a2 = z2 at q2 ⊢
    generalize M * b3 - a3 * a3 = z3 at q3 ⊢; generalize M * b4 - a4 * a4 = z4 at q4 ⊢; generalize M * b5 - a5 * a5 = z5 at q5 ⊢
    generalize 6 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5) - (a0 + a1 + a2 + a3 + a4 + a5) * (a0 + a1 + a2 + a3 + a4 + a5) = zc at c ⊢
    cases q0 with | mk d0 => cases q1 with | mk d1 => cases q2 with | mk d2 => cases q3 with | mk d3 =>
    cases q4 with | mk d4 => cases q5 with | mk d5 => cases c with | mk dc =>
    exact Int.NonNeg.mk (6 * d0 + 6 * d1 + 6 * d2 + 6 * d3 + 6 * d4 + 6 * d5 + dc)

section
variable (W : Nat → List Nat) (r n : Nat) (top : List Nat → Bool)
  (hC : ∀ x : Nat → Bool, b2f (cnt n x) = top (thS W n x (zr r)))

include hC in
theorem incompat (v : List Nat) (hl : len v = r) (hd : dg6 v = true) (s s' : Nat) (hs : s < 4) (hs' : s' < 4)
    (hcl : cl s ≠ cl s') (h1 : N W n v s ≠ 0) (h2 : N W n v s' ≠ 0) : False := by
  obtain ⟨x, hx, hcx⟩ := n_witness W r n v s hl hd hs h1
  obtain ⟨y, hy, hcy⟩ := n_witness W r n v s' hl hd hs' h2
  have e1 := hC x; have e2 := hC y
  rw [hx, b2f_md, hcx] at e1
  rw [hy, b2f_md, hcy] at e2
  exact hcl (e1.trans e2.symm)

theorem nnN (k : Nat) (v : List Nat) (s : Nat) : Int.NonNeg (N W k v s) := N_nonneg W k v s

include hC in
/-- **On each fiber 2 |Phi|^2 >= (fiber size)^2.** -/
theorem fiber_sq (v : List Nat) (hl : len v = r) (hd : dg6 v = true) :
    Int.NonNeg (2 * (A W n v * A W n v + B W n v * B W n v) - tot W n v * tot W n v) := by
  have ic := incompat W r n top hC v hl hd
  show Int.NonNeg (2 * ((N W n v 0 - N W n v 2) * (N W n v 0 - N W n v 2) + (N W n v 1 - N W n v 3) * (N W n v 1 - N W n v 3))
    - (N W n v 0 + N W n v 1 + N W n v 2 + N W n v 3) * (N W n v 0 + N W n v 1 + N W n v 2 + N W n v 3))
  cases e2 : decEq (N W n v 2) 0 with
  | isTrue h2 =>
    cases e3 : decEq (N W n v 3) 0 with
    | isTrue h3 =>
      rw [h2, h3]
      rw [show 2 * ((N W n v 0 - 0) * (N W n v 0 - 0) + (N W n v 1 - 0) * (N W n v 1 - 0))
        - (N W n v 0 + N W n v 1 + 0 + 0) * (N W n v 0 + N W n v 1 + 0 + 0)
        = (N W n v 0 - N W n v 1) * (N W n v 0 - N W n v 1) by lib_int]
      exact nn_of_le0 (sq_nn _)
    | isFalse h3 =>
      have h0 : N W n v 0 = 0 := by
        cases e0 : decEq (N W n v 0) 0 with
        | isTrue h => exact h
        | isFalse h => exact absurd (ic 0 3 (by decide) (by decide) (fun h' => Bool.noConfusion h') h h3) id
      have h1 : N W n v 1 = 0 := by
        cases e1 : decEq (N W n v 1) 0 with
        | isTrue h => exact h
        | isFalse h => exact absurd (ic 1 3 (by decide) (by decide) (fun h' => Bool.noConfusion h') h h3) id
      rw [h0, h1, h2]
      rw [show 2 * ((0 - 0) * (0 - 0) + (0 - N W n v 3) * (0 - N W n v 3)) - (0 + 0 + 0 + N W n v 3) * (0 + 0 + 0 + N W n v 3)
        = N W n v 3 * N W n v 3 by lib_int]
      exact nn_of_le0 (sq_nn _)
  | isFalse h2 =>
    have h0 : N W n v 0 = 0 := by
      cases e0 : decEq (N W n v 0) 0 with
      | isTrue h => exact h
      | isFalse h => exact absurd (ic 0 2 (by decide) (by decide) (fun h' => Bool.noConfusion h') h h2) id
    have h1 : N W n v 1 = 0 := by
      cases e1 : decEq (N W n v 1) 0 with
      | isTrue h => exact h
      | isFalse h => exact absurd (ic 1 2 (by decide) (by decide) (fun h' => Bool.noConfusion h') h h2) id
    rw [h0, h1]
    rw [show 2 * ((0 - N W n v 2) * (0 - N W n v 2) + (0 - N W n v 3) * (0 - N W n v 3))
      - (0 + 0 + N W n v 2 + N W n v 3) * (0 + 0 + N W n v 2 + N W n v 3)
      = (N W n v 2 - N W n v 3) * (N W n v 2 - N W n v 3) by lib_int]
    exact nn_of_le0 (sq_nn _)
end

theorem pow22 : ∀ n : Nat, 2 ^ n * 2 ^ n = 4 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, ← pow22 n]
    generalize 2 ^ n = a; lib_nat

theorem pow44 : ∀ n : Nat, 4 ^ n * 4 ^ n = 16 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, ← pow44 n]
    generalize 4 ^ n = a; lib_nat

/-- **16^n <= 2 6^r 15^n for any MOD_6 weights and any top function computing the second count bit.** -/
theorem fe_main (W : Nat → List Nat) (r n : Nat) (top : List Nat → Bool)
    (hC : ∀ x : Nat → Bool, b2f (cnt n x) = top (thS W n x (zr r))) :
    Int.NonNeg (((2 * 6 ^ r * 15 ^ n : Nat) : Int) - ((16 ^ n : Nat) : Int)) := by
  have X1 := cs6 r (tot W n)
  have X3 : Int.NonNeg (((15 ^ n : Nat) : Int) - ((4 ^ n : Nat) : Int) * E W r n) := e_bound W r n
  have X2 : Int.NonNeg (2 * E W r n - sumV r (fun v => tot W n v * tot W n v)) := by
    have e : 2 * E W r n - sumV r (fun v => tot W n v * tot W n v) =
        sumV r (fun v => 2 * (A W n v * A W n v + B W n v * B W n v) - tot W n v * tot W n v) := by
      have l := LibAccFE2.lin3 r 2 (-1) 0 (fun v => A W n v * A W n v + B W n v * B W n v) (fun v => tot W n v * tot W n v) (fun _ => 0)
      have l2 : sumV r (fun v => 2 * (A W n v * A W n v + B W n v * B W n v) - tot W n v * tot W n v)
          = sumV r (fun v => 2 * (A W n v * A W n v + B W n v * B W n v) + (-1) * (tot W n v * tot W n v) + 0 * 0) :=
        sumV_congr _ _ _ (fun v => by lib_int)
      rw [l2, l]
      show 2 * LibAccFE2.En r (A W n) (B W n) - _ = _
      unfold LibAccFE2.En; lib_int
    rw [e]
    exact sumV_nn r _ (fun v hl hd => fiber_sq W r n top hC v hl hd)
  rw [n_total W r n] at X1
  have e : ((2 * 6 ^ r * 15 ^ n : Nat) : Int) - ((16 ^ n : Nat) : Int) =
      ((2 * 6 ^ r : Nat) : Int) * (((15 ^ n : Nat) : Int) - ((4 ^ n : Nat) : Int) * E W r n)
      + ((4 ^ n * 6 ^ r : Nat) : Int) * (2 * E W r n - sumV r (fun v => tot W n v * tot W n v))
      + ((4 ^ n : Nat) : Int) * (((6 ^ r : Nat) : Int) * sumV r (fun v => tot W n v * tot W n v) - ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) := by
    rw [← pow44 n, ← pow22 n]
    show ((2 * 6 ^ r * 15 ^ n : Nat) : Int) - ((2 ^ n * 2 ^ n * (2 ^ n * 2 ^ n) : Nat) : Int) = _
    generalize 6 ^ r = a; generalize 15 ^ n = b; generalize 2 ^ n = c
    show ((2 : Int) * (a : Int) * (b : Int)) - (c : Int) * (c : Int) * ((c : Int) * (c : Int)) = (2 * (a : Int)) * ((b : Int) - (c : Int) * (c : Int) * E W r n)
      + ((c : Int) * (c : Int) * (a : Int)) * (2 * E W r n - sumV r (fun v => tot W n v * tot W n v))
      + ((c : Int) * (c : Int)) * ((a : Int) * sumV r (fun v => tot W n v * tot W n v) - (c : Int) * (c : Int))
    lib_int
  rw [e]
  generalize ((15 ^ n : Nat) : Int) - ((4 ^ n : Nat) : Int) * E W r n = p at X3 ⊢
  generalize 2 * E W r n - sumV r (fun v => tot W n v * tot W n v) = q at X2 ⊢
  generalize ((6 ^ r : Nat) : Int) * sumV r (fun v => tot W n v * tot W n v) - ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) = t at X1 ⊢
  cases X3 with | mk a => cases X2 with | mk b => cases X1 with | mk c =>
  exact Int.NonNeg.mk (2 * 6 ^ r * a + 4 ^ n * 6 ^ r * b + 4 ^ n * c)

end LibAccFE5

#print axioms LibAccFE5.cl
#print axioms LibAccFE5.four_pos
#print axioms LibAccFE5.b2f_md
#print axioms LibAccFE5.sumV_nn
#print axioms LibAccFE5.cs6_six
#print axioms LibAccFE5.cs6
#print axioms LibAccFE5.incompat
#print axioms LibAccFE5.nnN
#print axioms LibAccFE5.fiber_sq
#print axioms LibAccFE5.pow22
#print axioms LibAccFE5.pow44
#print axioms LibAccFE5.fe_main
