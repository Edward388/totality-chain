/-
  lib/LocalReal.lean — T46 shared library (G2137, for agent2 G289f-4h-8): the real place in the local insolubility of
  4-coverings — definite forms have no nonzero real (hence integer) zero.
    add_zero_l, add_zero_r   a + b = 0 in Nat ⇒ a = 0, b = 0
    mul_pos_zero             0 < a, a·n = 0 ⇒ n = 0
    diag3, diag4             Σ aᵢ Xᵢ² = 0 with all aᵢ > 0 (Nat coefficients)  ⇒  all Xᵢ = 0
    def_binary               4AC − B² = D > 0, A > 0:  4A·(A s² + B s r + C r²) = (2As + Br)² + D r²
    real_tern                e = −E < 0, A > 0, 4AC − B² > 0:  −E W² = A s² + B s r + C r² has no point with us + vr = 1
    real_pair                λQ₁ + μQ₂ = Σ aᵢ xᵢ² (aᵢ > 0)  ⇒  Q₁ = Q₂ = 0 has no primitive point
  Lean 4 core only (natAbs, LibNormPiA.sq_natAbs), proofs by hand, no axioms.
-/
import lib.LocalPair

namespace LibLocalReal
open LibGcd LibNormPiA LibLocalTern LibLocalPair

theorem add_zero_l : ∀ {a b : Nat}, a + b = 0 → a = 0
  | 0, _, _ => rfl
  | a + 1, b, h => absurd (show (a + b) + 1 = 0 by rw [← h]; lib_nat) (Nat.succ_ne_zero' _)
where
  Nat.succ_ne_zero' (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

theorem add_zero_r {a b : Nat} (h : a + b = 0) : b = 0 := add_zero_l (show b + a = 0 by rw [← h]; lib_nat)

theorem mul_pos_zero {a n : Nat} (ha : 0 < a) (h : a * n = 0) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    cases a with
    | zero => exact absurd ha (Nat.lt_irrefl 0)
    | succ a => exact absurd (show (a * n + a + n) + 1 = 0 by rw [← h]; lib_nat) (fun h => Nat.noConfusion h)

theorem natAbs_zero : ∀ {x : Int}, x.natAbs = 0 → x = 0
  | Int.ofNat n, h => by
    have h' : n = 0 := h
    rw [h']; rfl
  | Int.negSucc _, h => Nat.noConfusion h

theorem cast_sq (a : Nat) (x : Int) : (a : Int) * (x * x) = ((a * (x.natAbs * x.natAbs) : Nat) : Int) := by
  rw [sq_natAbs x]; rfl

theorem sq_zero {a : Nat} {x : Int} (ha : 0 < a) (h : a * (x.natAbs * x.natAbs) = 0) : x = 0 := by
  have hnn := mul_pos_zero ha h
  cases hx : x.natAbs with
  | zero => exact natAbs_zero hx
  | succ n =>
    rw [hx] at hnn
    exact absurd (mul_pos_zero (Nat.succ_pos n) hnn) (fun h => Nat.noConfusion h)

theorem zero_ne_one_int (h : (0 : Int) = 1) : False := Nat.noConfusion (Int.ofNat.inj h)

/-- **A positive diagonal ternary form has only the zero zero.** -/
theorem diag3 {a1 a2 a3 : Nat} (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) {X Y Z : Int}
    (e : (a1 : Int) * (X * X) + (a2 : Int) * (Y * Y) + (a3 : Int) * (Z * Z) = 0) : X = 0 ∧ Y = 0 ∧ Z = 0 := by
  rw [cast_sq, cast_sq, cast_sq] at e
  have e' : a1 * (X.natAbs * X.natAbs) + a2 * (Y.natAbs * Y.natAbs) + a3 * (Z.natAbs * Z.natAbs) = 0 :=
    Int.ofNat.inj e
  exact ⟨sq_zero h1 (add_zero_l (add_zero_l e')), sq_zero h2 (add_zero_r (add_zero_l e')), sq_zero h3 (add_zero_r e')⟩

/-- **A positive diagonal quaternary form has only the zero zero.** -/
theorem diag4 {a1 a2 a3 a4 : Nat} (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) (h4 : 0 < a4) {X1 X2 X3 X4 : Int}
    (e : (a1 : Int) * (X1 * X1) + (a2 : Int) * (X2 * X2) + (a3 : Int) * (X3 * X3) + (a4 : Int) * (X4 * X4) = 0) :
    X1 = 0 ∧ X2 = 0 ∧ X3 = 0 ∧ X4 = 0 := by
  rw [cast_sq, cast_sq, cast_sq, cast_sq] at e
  have e' : a1 * (X1.natAbs * X1.natAbs) + a2 * (X2.natAbs * X2.natAbs) + a3 * (X3.natAbs * X3.natAbs)
      + a4 * (X4.natAbs * X4.natAbs) = 0 := Int.ofNat.inj e
  have e3 := add_zero_l e'
  have e2 := add_zero_l e3
  exact ⟨sq_zero h1 (add_zero_l e2), sq_zero h2 (add_zero_r e2), sq_zero h3 (add_zero_r e3), sq_zero h4 (add_zero_r e')⟩

/-- completing the square for a binary quadratic form -/
theorem def_binary (A B C D s r : Int) (hD : 4 * A * C - B * B = D) :
    4 * A * (A * (s * s) + B * (s * r) + C * (r * r)) = (2 * A * s + B * r) * (2 * A * s + B * r) + D * (r * r) := by
  rw [← hD]; lib_int

/-- **Real obstruction: −E·W² = (positive definite form) has no primitive point.** -/
theorem real_tern {A D E : Nat} (hA : 0 < A) (hDp : 0 < D) (hE : 0 < E) {B C s r W u v : Int}
    (hD : 4 * (A : Int) * C - B * B = D) (huv : u * s + v * r = 1)
    (e : -(E : Int) * (W * W) = (A : Int) * (s * s) + B * (s * r) + C * (r * r)) : False := by
  have k := def_binary A B C D s r hD
  rw [← e] at k
  have e2 : ((1 : Nat) : Int) * ((2 * (A : Int) * s + B * r) * (2 * (A : Int) * s + B * r)) + (D : Int) * (r * r)
      + ((4 * A * E : Nat) : Int) * (W * W) = 0 := by
    show (1 : Int) * _ + _ + 4 * (A : Int) * (E : Int) * (W * W) = 0
    have : 4 * (A : Int) * (-(E : Int) * (W * W)) + 4 * (A : Int) * (E : Int) * (W * W) = 0 := by lib_int
    rw [← this, k]; lib_int
  have h4 : 0 < 4 * A * E := Nat.mul_pos (Nat.mul_pos (by decide) hA) hE
  obtain ⟨z1, hr, _⟩ := diag3 (Nat.succ_pos 0) hDp h4 e2
  have hs : (2 * (A : Int)) * s = 0 := by rw [show 2 * (A : Int) * s = 2 * (A : Int) * s + B * r - B * r by lib_int, z1, hr]; lib_int
  have hs' := congrArg Int.natAbs hs
  rw [natAbs_mul] at hs'
  have hs0 : s = 0 := natAbs_zero (mul_pos_zero (show 0 < (2 * (A : Int)).natAbs from by
    show 0 < 2 * A; exact Nat.mul_pos (by decide) hA) hs')
  rw [hs0, hr] at huv
  exact zero_ne_one_int (by rw [← huv]; lib_int)

/-- **Real obstruction for an intersection of two quadrics:** a positive definite combination λQ₁ + μQ₂. -/
theorem real_pair {a1 a2 a3 a4 : Nat} (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) (h4 : 0 < a4) {c1 c2 : QF Int}
    {la mu : Int}
    (hcomb : ∀ x1 x2 x3 x4 : Int, la * evZ c1 x1 x2 x3 x4 + mu * evZ c2 x1 x2 x3 x4
      = (a1 : Int) * (x1 * x1) + (a2 : Int) * (x2 * x2) + (a3 : Int) * (x3 * x3) + (a4 : Int) * (x4 * x4))
    {X1 X2 X3 X4 u1 u2 u3 u4 : Int} (hu : u1 * X1 + u2 * X2 + u3 * X3 + u4 * X4 = 1)
    (e1 : evZ c1 X1 X2 X3 X4 = 0) (e2 : evZ c2 X1 X2 X3 X4 = 0) : False := by
  have k := hcomb X1 X2 X3 X4
  rw [e1, e2] at k
  obtain ⟨z1, z2, z3, z4⟩ := diag4 h1 h2 h3 h4 (by rw [← k]; lib_int)
  rw [z1, z2, z3, z4] at hu
  exact zero_ne_one_int (by rw [← hu]; lib_int)

end LibLocalReal

#print axioms LibLocalReal.add_zero_l
#print axioms LibLocalReal.mul_pos_zero
#print axioms LibLocalReal.diag3
#print axioms LibLocalReal.diag4
#print axioms LibLocalReal.def_binary
#print axioms LibLocalReal.real_tern
#print axioms LibLocalReal.real_pair

#print axioms LibLocalReal.add_zero_r
#print axioms LibLocalReal.natAbs_zero
#print axioms LibLocalReal.cast_sq
#print axioms LibLocalReal.sq_zero
#print axioms LibLocalReal.zero_ne_one_int
