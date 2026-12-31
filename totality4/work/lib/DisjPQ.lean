/-
  lib/DisjPQ.lean — T46 shared library (G2303, for agent1 T49): lib/Disj23Gen for every pair of forms
      F₀ = x² + xy + PQ·y²,   F₁ = Px² + xy + Qy²       (discriminant 1 − 4PQ)
  with explicit compositions, uniform in P, Q:
    compA, compB    F₀(a,b)·F₁(c,d) = F₁(−ac − bc − Qbd, −ad + Pbc) = F₁(−ac + Qbd, −ad − Pbc − bd)
    cross           (−ad + Pbc)(−ac + Qbd) = F₀(a,b)·cd − F₁(c,d)·ab
    disjPQ          p prime, p ∤ P, p ∤ Q, F₁ never 1  ⇒  ¬(F₀(a,b) = p ∧ F₁(c,d) = p)
  Instances: (P, Q) = (2, 3), (2, 4), (3, 5) — discriminants −23, −31, −59 — for primes p ≥ 7:
    disj23, disj31, disj59   (with F₁ ≠ 1 from 8F₁ = (4x+y)² + 23y², 8F₁ = (4x+y)² + 31y², 12F₁ = (6x+y)² + 59y²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Disj23Gen

namespace LibDisjPQ
open LibInt LibGcd LibNormPiA LibDisj23Gen

def F0 (P Q : Int) (x y : Int) : Int := x * x + x * y + P * Q * (y * y)
def F1 (P Q : Int) (x y : Int) : Int := P * (x * x) + x * y + Q * (y * y)

theorem compA (P Q a b c d : Int) :
    F0 P Q a b * F1 P Q c d = F1 P Q (-(a * c) - b * c - Q * (b * d)) (-(a * d) + P * (b * c)) := by
  unfold F0 F1; lib_int

theorem compB (P Q a b c d : Int) :
    F0 P Q a b * F1 P Q c d = F1 P Q (-(a * c) + Q * (b * d)) (-(a * d) - P * (b * c) - b * d) := by
  unfold F0 F1; lib_int

theorem cross (P Q a b c d : Int) :
    (-(a * d) + P * (b * c)) * (-(a * c) + Q * (b * d)) = F0 P Q a b * (c * d) - F1 P Q c d * (a * b) := by
  unfold F0 F1; lib_int

theorem finalPQ {P Q : Int} (hne : ∀ x y, F1 P Q x y ≠ 1) {p : Nat} (hp0 : (p : Int) ≠ 0) {X Y : Int}
    (hX : IDv (p : Int) X) (hY : IDv (p : Int) Y) (h : F1 P Q X Y = (p : Int) * (p : Int)) : False := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  have e : (p : Int) * ((p : Int) * F1 P Q x y) = (p : Int) * ((p : Int) * 1) := by
    have e1 : (p : Int) * ((p : Int) * F1 P Q x y) = F1 P Q ((p : Int) * x) ((p : Int) * y) := by unfold F1; lib_int
    rw [e1, ← hx, ← hy, h]; lib_int
  exact hne x y (cancel_int hp0 (cancel_int hp0 e))

/-- **No prime p ∤ PQ is represented by both F₀ and F₁** (when F₁ never takes the value 1). -/
theorem disjPQ {P Q : Int} (hne : ∀ x y, F1 P Q x y ≠ 1) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hp0 : (p : Int) ≠ 0) (hpP : ¬ IDv (p : Int) P) (hpQ : ¬ IDv (p : Int) Q) {a b c d : Int}
    (h0 : F0 P Q a b = (p : Int)) (h1 : F1 P Q c d = (p : Int)) : False := by
  have hpp : F0 P Q a b * F1 P Q c d = (p : Int) * (p : Int) := by rw [h0, h1]
  have hdiv : IDv (p : Int) ((-(a * d) + P * (b * c)) * (-(a * c) + Q * (b * d))) :=
    ⟨c * d - a * b, by rw [cross, h0, h1]; lib_int⟩
  cases euclid_int hP hdiv with
  | inl hy =>
    obtain ⟨y, hy'⟩ := hy
    have hfa := (compA P Q a b c d).symm.trans hpp
    have h2 : IDv (p : Int) (P * ((-(a * c) - b * c - Q * (b * d)) * (-(a * c) - b * c - Q * (b * d)))) := by
      refine ⟨(p : Int) - (-(a * c) - b * c - Q * (b * d)) * y - Q * ((p : Int) * (y * y)), ?_⟩
      have e : P * ((-(a * c) - b * c - Q * (b * d)) * (-(a * c) - b * c - Q * (b * d)))
          = F1 P Q (-(a * c) - b * c - Q * (b * d)) ((p : Int) * y)
            - (p : Int) * ((-(a * c) - b * c - Q * (b * d)) * y + Q * ((p : Int) * (y * y))) := by
        unfold F1; lib_int
      rw [e, ← hy', hfa]; lib_int
    have hx : IDv (p : Int) (-(a * c) - b * c - Q * (b * d)) := by
      cases euclid_int hP h2 with
      | inl h22 => exact absurd h22 hpP
      | inr hxx => exact dvd_of_sq hP hxx
    exact finalPQ hne hp0 hx ⟨y, hy'⟩ hfa
  | inr hx =>
    obtain ⟨x, hx'⟩ := hx
    have hfb := (compB P Q a b c d).symm.trans hpp
    have h3 : IDv (p : Int) (Q * ((-(a * d) - P * (b * c) - b * d) * (-(a * d) - P * (b * c) - b * d))) := by
      refine ⟨(p : Int) - P * ((p : Int) * (x * x)) - x * (-(a * d) - P * (b * c) - b * d), ?_⟩
      have e : Q * ((-(a * d) - P * (b * c) - b * d) * (-(a * d) - P * (b * c) - b * d))
          = F1 P Q ((p : Int) * x) (-(a * d) - P * (b * c) - b * d)
            - (p : Int) * (P * ((p : Int) * (x * x)) + x * (-(a * d) - P * (b * c) - b * d)) := by
        unfold F1; lib_int
      rw [e, ← hx', hfb]; lib_int
    have hy : IDv (p : Int) (-(a * d) - P * (b * c) - b * d) := by
      cases euclid_int hP h3 with
      | inl h33 => exact absurd h33 hpQ
      | inr hyy => exact dvd_of_sq hP hyy
    exact finalPQ hne hp0 ⟨x, hx'⟩ hy hfb

/-! ### F₁ ≠ 1 for the three instances -/

theorem nat_eq31 : ∀ (A B : Nat), A * A + 31 * (B * B) = 8 → False
  | 0, 0, h => Nat.noConfusion h
  | 1, 0, h => Nat.noConfusion (Nat.succ.inj h)
  | 2, 0, h => absurd h (by decide)
  | k + 3, 0, h => absurd (Nat.le_trans (nine_le k) (Nat.le_of_eq h)) (by decide)
  | A, j + 1, h =>
    have h1 : 31 ≤ 31 * ((j + 1) * (j + 1)) :=
      Nat.mul_le_mul (Nat.le_refl 31) (Nat.mul_le_mul (Nat.le_add_left 1 j) (Nat.le_add_left 1 j))
    absurd (Nat.le_trans (Nat.le_trans h1 (Nat.le_add_left _ (A * A))) (Nat.le_of_eq h)) (by decide)

theorem sixteen_le (k : Nat) : 16 ≤ (k + 4) * (k + 4) :=
  Nat.mul_le_mul (Nat.le_add_left 4 k) (Nat.le_add_left 4 k)

theorem nat_eq59 : ∀ (A B : Nat), A * A + 59 * (B * B) = 12 → False
  | 0, 0, h => absurd h (by decide)
  | 1, 0, h => absurd h (by decide)
  | 2, 0, h => absurd h (by decide)
  | 3, 0, h => absurd h (by decide)
  | k + 4, 0, h => absurd (Nat.le_trans (sixteen_le k) (Nat.le_of_eq h)) (by decide)
  | A, j + 1, h =>
    have h1 : 59 ≤ 59 * ((j + 1) * (j + 1)) :=
      Nat.mul_le_mul (Nat.le_refl 59) (Nat.mul_le_mul (Nat.le_add_left 1 j) (Nat.le_add_left 1 j))
    absurd (Nat.le_trans (Nat.le_trans h1 (Nat.le_add_left _ (A * A))) (Nat.le_of_eq h)) (by decide)

theorem ne23 (x y : Int) : F1 2 3 x y ≠ 1 := fun h => by
  have e : (4 * x + y) * (4 * x + y) + 23 * (y * y) = 8 * F1 2 3 x y := by unfold F1; lib_int
  rw [h, sq_natAbs (4 * x + y), sq_natAbs y] at e
  exact nat_eq8 _ _ (Int.ofNat.inj e)

theorem ne31 (x y : Int) : F1 2 4 x y ≠ 1 := fun h => by
  have e : (4 * x + y) * (4 * x + y) + 31 * (y * y) = 8 * F1 2 4 x y := by unfold F1; lib_int
  rw [h, sq_natAbs (4 * x + y), sq_natAbs y] at e
  exact nat_eq31 _ _ (Int.ofNat.inj e)

theorem ne59 (x y : Int) : F1 3 5 x y ≠ 1 := fun h => by
  have e : (6 * x + y) * (6 * x + y) + 59 * (y * y) = 12 * F1 3 5 x y := by unfold F1; lib_int
  rw [h, sq_natAbs (6 * x + y), sq_natAbs y] at e
  exact nat_eq59 _ _ (Int.ofNat.inj e)

/-- p ≥ 7 does not divide m ∈ {2, 3, 4, 5} (as integers). -/
theorem ndv {p : Nat} (hp : 7 ≤ p) (m : Nat) (hm : m ≤ 5) (hm0 : 0 < m) : ¬ IDv (p : Int) (m : Int) := fun h => by
  have h' : p ∣ m := idv_natAbs h
  obtain ⟨k, hk⟩ := h'
  cases k with
  | zero => rw [hk] at hm0; exact Nat.lt_irrefl 0 hm0
  | succ k =>
    have : p ≤ m := by rw [hk]; exact Nat.le_add_left p (p * k)
    exact absurd (Nat.le_trans hp (Nat.le_trans this hm)) (by decide)

theorem p0 {p : Nat} (hp : 7 ≤ p) : (p : Int) ≠ 0 := natCast_ne (Nat.lt_of_lt_of_le (by decide) hp)

/-- **disc −23**: x² + xy + 6y² and 2x² + xy + 3y² represent disjoint sets of primes p ≥ 7. -/
theorem disj23 {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : 7 ≤ p) {a b c d : Int}
    (h0 : F0 2 3 a b = (p : Int)) (h1 : F1 2 3 c d = (p : Int)) : False :=
  disjPQ ne23 hP (p0 hp) (ndv hp 2 (by decide) (by decide)) (ndv hp 3 (by decide) (by decide)) h0 h1

/-- **disc −31**: x² + xy + 8y² and 2x² + xy + 4y². -/
theorem disj31 {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : 7 ≤ p) {a b c d : Int}
    (h0 : F0 2 4 a b = (p : Int)) (h1 : F1 2 4 c d = (p : Int)) : False :=
  disjPQ ne31 hP (p0 hp) (ndv hp 2 (by decide) (by decide)) (ndv hp 4 (by decide) (by decide)) h0 h1

/-- **disc −59**: x² + xy + 15y² and 3x² + xy + 5y². -/
theorem disj59 {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : 7 ≤ p) {a b c d : Int}
    (h0 : F0 3 5 a b = (p : Int)) (h1 : F1 3 5 c d = (p : Int)) : False :=
  disjPQ ne59 hP (p0 hp) (ndv hp 3 (by decide) (by decide)) (ndv hp 5 (by decide) (by decide)) h0 h1

end LibDisjPQ

#print axioms LibDisjPQ.cross
#print axioms LibDisjPQ.disjPQ
#print axioms LibDisjPQ.disj23
#print axioms LibDisjPQ.disj31
#print axioms LibDisjPQ.disj59

#print axioms LibDisjPQ.compA
#print axioms LibDisjPQ.compB
#print axioms LibDisjPQ.finalPQ
#print axioms LibDisjPQ.nat_eq31
#print axioms LibDisjPQ.sixteen_le
#print axioms LibDisjPQ.nat_eq59
#print axioms LibDisjPQ.ne23
#print axioms LibDisjPQ.ne31
#print axioms LibDisjPQ.ne59
#print axioms LibDisjPQ.ndv
#print axioms LibDisjPQ.p0
