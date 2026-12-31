/-
  lib/Disj23Gen.lean — T46 shared library (G2302, for agent1 T49): the general form of lib/Disj23.  A prime p ≥ 5 is
  never represented both by f₀ = x² + xy + 6y² and by f₁ = 2x² + xy + 3y² (the two classes of discriminant −23 split
  the split primes).
    comp_A, comp_B    f₀(a,b)·f₁(c,d) = f₁(X_A, Y_A) = f₁(X_B, Y_B)   (two Gauss compositions)
    cross             Y_A·X_B = f₀(a,b)·cd − f₁(c,d)·ab
    f1_ne_one         f₁(x, y) ≠ 1   (8f₁ = (4x + y)² + 23y²)
    disj              p prime, p ≥ 5, f₀(a,b) = p, f₁(c,d) = p ⇒ False
  Proof: p ∣ Y_A X_B, Euclid; p ∣ Y_A forces p ∣ X_A (from f₁(X_A, Y_A) = p², p ∤ 2), p ∣ X_B forces p ∣ Y_B (p ∤ 3);
  then f₁(X/p, Y/p) = 1.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormPiA
import lib.Comp23

namespace LibDisj23Gen
open LibInt LibGcd LibNormPiA LibComp23

def XA (a b c d : Int) : Int := -(a * c) - b * c - 3 * (b * d)
def YA (a b c d : Int) : Int := -(a * d) + 2 * (b * c)
def XB (a b c d : Int) : Int := -(a * c) + 3 * (b * d)
def YB (a b c d : Int) : Int := -(a * d) - 2 * (b * c) - b * d

theorem comp_A (a b c d : Int) : f0 a b * f1 c d = f1 (XA a b c d) (YA a b c d) := by
  unfold f0 f1 XA YA; lib_int

theorem comp_B (a b c d : Int) : f0 a b * f1 c d = f1 (XB a b c d) (YB a b c d) := by
  unfold f0 f1 XB YB; lib_int

theorem cross (a b c d : Int) : YA a b c d * XB a b c d = f0 a b * (c * d) - f1 c d * (a * b) := by
  unfold f0 f1 XB YA; lib_int

theorem nine_le (k : Nat) : 9 ≤ (k + 3) * (k + 3) :=
  Nat.mul_le_mul (Nat.le_add_left 3 k) (Nat.le_add_left 3 k)

theorem nat_eq8 : ∀ (A B : Nat), A * A + 23 * (B * B) = 8 → False
  | 0, 0, h => Nat.noConfusion h
  | 1, 0, h => Nat.noConfusion (Nat.succ.inj h)
  | 2, 0, h => absurd h (by decide)
  | k + 3, 0, h => absurd (Nat.le_trans (nine_le k) (Nat.le_of_eq h)) (by decide)
  | A, j + 1, h =>
    have h1 : 23 ≤ 23 * ((j + 1) * (j + 1)) := Nat.mul_le_mul (Nat.le_refl 23) (Nat.mul_le_mul (Nat.le_add_left 1 j) (Nat.le_add_left 1 j))
    absurd (Nat.le_trans (Nat.le_trans h1 (Nat.le_add_left _ (A * A))) (Nat.le_of_eq h)) (by decide)

theorem f1_ne_one (x y : Int) (h : f1 x y = 1) : False := by
  have e : (4 * x + y) * (4 * x + y) + 23 * (y * y) = 8 * f1 x y := by unfold f1; lib_int
  rw [h, sq_natAbs (4 * x + y), sq_natAbs y] at e
  exact nat_eq8 _ _ (Int.ofNat.inj e)

/-- p ≥ 5 and p ∣ m with m ≤ 4 is impossible. -/
theorem not_dvd_small {p m : Nat} (hp : 5 ≤ p) (hm : m ≤ 4) (hm0 : 0 < m) (h : p ∣ m) : False := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => rw [hk] at hm0; exact Nat.lt_irrefl 0 hm0
  | succ k =>
    have : p ≤ m := by rw [hk]; exact Nat.le_add_left p (p * k)
    exact absurd (Nat.le_trans hp (Nat.le_trans this hm)) (by decide)

theorem dvd_of_sq {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) {z : Int} (h : IDv (p : Int) (z * z)) : IDv (p : Int) z :=
  (euclid_int hP h).elim id id

/-- p ∣ X, p ∣ Y and f₁(X, Y) = p·p ⇒ False. -/
theorem final {p : Nat} (hp : 5 ≤ p) {X Y : Int} (hX : IDv (p : Int) X) (hY : IDv (p : Int) Y)
    (h : f1 X Y = (p : Int) * (p : Int)) : False := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  have hp0 : (p : Int) ≠ 0 := natCast_ne (Nat.lt_of_lt_of_le (by decide) hp)
  have e : (p : Int) * ((p : Int) * f1 x y) = (p : Int) * ((p : Int) * 1) := by
    have e1 : (p : Int) * ((p : Int) * f1 x y) = f1 ((p : Int) * x) ((p : Int) * y) := by unfold f1; lib_int
    rw [e1, ← hx, ← hy, h]; lib_int
  exact f1_ne_one x y (cancel_int hp0 (cancel_int hp0 e))

/-- **No prime p ≥ 5 is represented by both classes of discriminant −23.** -/
theorem disj {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : 5 ≤ p) {a b c d : Int}
    (h0 : f0 a b = (p : Int)) (h1 : f1 c d = (p : Int)) : False := by
  have hpp : f0 a b * f1 c d = (p : Int) * (p : Int) := by rw [h0, h1]
  have hdiv : IDv (p : Int) (YA a b c d * XB a b c d) :=
    ⟨c * d - a * b, by rw [cross, h0, h1]; lib_int⟩
  cases euclid_int hP hdiv with
  | inl hy =>
    obtain ⟨y, hy'⟩ := hy
    have hfa : f1 (XA a b c d) (YA a b c d) = (p : Int) * (p : Int) := (comp_A a b c d).symm.trans hpp
    have h2 : IDv (p : Int) (2 * (XA a b c d * XA a b c d)) := by
      refine ⟨(p : Int) - XA a b c d * y - 3 * ((p : Int) * (y * y)), ?_⟩
      have e : 2 * (XA a b c d * XA a b c d) = f1 (XA a b c d) ((p : Int) * y) - (p : Int) * (XA a b c d * y + 3 * ((p : Int) * (y * y))) := by
        unfold f1; lib_int
      rw [e, ← hy', hfa]; lib_int
    have hx : IDv (p : Int) (XA a b c d) := by
      cases euclid_int hP h2 with
      | inl h22 => exact absurd (not_dvd_small hp (by decide) (by decide) (idv_natAbs h22)) id
      | inr hxx => exact dvd_of_sq hP hxx
    exact final hp hx ⟨y, hy'⟩ hfa
  | inr hx =>
    obtain ⟨x, hx'⟩ := hx
    have hfb : f1 (XB a b c d) (YB a b c d) = (p : Int) * (p : Int) := (comp_B a b c d).symm.trans hpp
    have h3 : IDv (p : Int) (3 * (YB a b c d * YB a b c d)) := by
      refine ⟨(p : Int) - 2 * ((p : Int) * (x * x)) - x * YB a b c d, ?_⟩
      have e : 3 * (YB a b c d * YB a b c d) = f1 ((p : Int) * x) (YB a b c d) - (p : Int) * (2 * ((p : Int) * (x * x)) + x * YB a b c d) := by
        unfold f1; lib_int
      rw [e, ← hx', hfb]; lib_int
    have hy : IDv (p : Int) (YB a b c d) := by
      cases euclid_int hP h3 with
      | inl h33 => exact absurd (not_dvd_small hp (by decide) (by decide) (idv_natAbs h33)) id
      | inr hyy => exact dvd_of_sq hP hyy
    exact final hp ⟨x, hx'⟩ hy hfb

end LibDisj23Gen

#print axioms LibDisj23Gen.comp_A
#print axioms LibDisj23Gen.cross
#print axioms LibDisj23Gen.f1_ne_one
#print axioms LibDisj23Gen.disj

#print axioms LibDisj23Gen.comp_B
#print axioms LibDisj23Gen.nine_le
#print axioms LibDisj23Gen.nat_eq8
#print axioms LibDisj23Gen.not_dvd_small
#print axioms LibDisj23Gen.dvd_of_sq
#print axioms LibDisj23Gen.final
