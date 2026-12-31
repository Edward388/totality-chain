/-
  lib/SqrtOfRep.lean — T46 shared library (G2344, for agent1 T48 and agent2): the converse of
  lib/RootFromSqrt.rep_of_sqrt, and the resulting equivalence for class number one.
    inv_mod        p prime, p ∤ y  ⇒  ∃ w, p ∣ 1 − y w                       (Bézout, lib/Gcd)
    not_dvd_y      p prime, p = x² + xy + Ky²  ⇒  p ∤ y                       (else p² ∣ p)
    sqrt_of_rep    p prime, p = x² + xy + Ky²  ⇒  ∃ s, p ∣ s² + (4K − 1)      (s = (2x + y) w, any K)
    rep_iff_sqrt   class number one, p odd prime:  p = x² + xy + Ky²  ↔  −(4K − 1) is a square mod p
    euler163_iff   p odd prime:  p = x² + xy + 41y²  ↔  ∃ s, p ∣ s² + 163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RootFromSqrt

namespace LibSqrtOfRep
open LibInt LibGcd LibNormPiA LibRepRed LibRepClassOne LibRootFromSqrt

theorem idv_mul_r {p : Int} {a : Int} (h : IDv p a) (b : Int) : IDv p (a * b) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c * b, by rw [hc]; lib_int⟩

theorem idv_sub {p a b : Int} (ha : IDv p a) (hb : IDv p b) : IDv p (a - b) := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨e, he⟩ := hb
  exact ⟨c - e, by rw [hc, he]; lib_int⟩

/-- Integer-cast form of the natural absolute value: y = |y| or y = −|y|. -/
theorem natAbs_cases : ∀ y : Int, (y.natAbs : Int) = y ∨ (y.natAbs : Int) = -y
  | Int.ofNat _ => Or.inl rfl
  | Int.negSucc m => Or.inr (by show ((m + 1 : Nat) : Int) = -(Int.negSucc m); rfl)

/-- **Inverse modulo a prime.** -/
theorem inv_mod {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) {y : Int} (hy : ¬ IDv (p : Int) y) :
    ∃ w : Int, IDv (p : Int) (1 - y * w) := by
  have hc : ∀ d, d ∣ p → d ∣ y.natAbs → d = 1 := fun d d1 d2 => by
    cases hP d d1 with
    | inl h => exact h
    | inr h => rw [h] at d2; exact absurd (natAbs_idv d2) hy
  obtain ⟨a, b, hab⟩ := coprime_bezout hc
  have hab' : a * (p : Int) + b * (y.natAbs : Int) = 1 := hab
  cases natAbs_cases y with
  | inl e =>
    rw [e] at hab'
    exact ⟨b, ⟨a, by rw [← hab']; lib_int⟩⟩
  | inr e =>
    rw [e] at hab'
    exact ⟨-b, ⟨a, by rw [← hab']; lib_int⟩⟩

theorem not_idv_one {p : Nat} (h1 : 1 < p) : ¬ IDv (p : Int) 1 := fun h => by
  have h' : p ∣ 1 := idv_natAbs h
  rw [dvd_one' h'] at h1
  exact absurd h1 (by decide)

/-- p · (p · m) ≠ p for p > 1. -/
theorem no_sq_dvd {p : Nat} (h1 : 1 < p) : ∀ m : Nat, p * (p * m) ≠ p
  | 0, h => by
    have h0 : p * (p * 0) = 0 := rfl
    rw [h0] at h; rw [← h] at h1; exact absurd h1 (by decide)
  | m + 1, h => by
    have hpm : p ≤ p * (m + 1) := by
      show p ≤ p * m + p; exact Nat.le_add_left p (p * m)
    have h2 : p * 2 ≤ p * (p * (m + 1)) := Nat.mul_le_mul_left p (Nat.le_trans h1 hpm)
    rw [h] at h2
    have h3 : p * 2 = p + p := by lib_nat
    rw [h3] at h2
    have h4 : p + 1 ≤ p + p := Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 1) h1) p
    exact Nat.lt_irrefl p (Nat.le_trans h4 h2)

/-- If a prime p = x² + xy + Ky² then p ∤ y. -/
theorem not_dvd_y {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K x y : Int)
    (h : x * x + x * y + K * (y * y) = (p : Int)) : ¬ IDv (p : Int) y := fun hy => by
  obtain ⟨b, hb⟩ := hy
  have hxx : IDv (p : Int) (x * x) := ⟨1 - x * b - K * (b * y), by
    have e : x * x = (x * x + x * y + K * (y * y)) - x * y - K * (y * y) := by lib_int
    rw [e, h, hb]; lib_int⟩
  have hx : IDv (p : Int) x := (euclid_int hP hxx).elim id id
  obtain ⟨a, ha⟩ := hx
  have e : (p : Int) * ((p : Int) * (a * a + a * b + K * (b * b))) = (p : Int) := by
    have e1 : (p : Int) * ((p : Int) * (a * a + a * b + K * (b * b))) = x * x + x * y + K * (y * y) := by
      rw [ha, hb]; lib_int
    rw [e1, h]
  have en := congrArg Int.natAbs e
  rw [natAbs_mul, natAbs_mul] at en
  exact no_sq_dvd h1 _ en

/-- **A prime value of x² + xy + Ky² gives a square root of −(4K − 1) mod p** (any K). -/
theorem sqrt_of_rep {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K x y : Int)
    (h : x * x + x * y + K * (y * y) = (p : Int)) : ∃ s : Int, IDv (p : Int) (s * s + (4 * K - 1)) := by
  obtain ⟨w, c, hc⟩ := inv_mod hP (not_dvd_y hP h1 K x y h)
  refine ⟨(2 * x + y) * w, 4 * (w * w) + (4 * K - 1) * (c * (1 + y * w)), ?_⟩
  have e : (2 * x + y) * w * ((2 * x + y) * w) + (4 * K - 1)
      = 4 * (x * x + x * y + K * (y * y)) * (w * w) + (4 * K - 1) * ((1 - y * w) * (1 + y * w)) := by lib_int
  rw [e, h, hc]; lib_int

/-- the form f 1 1 (k + 1) of lib/RepRed is x² + xy + Ky². -/
theorem f_eq (k : Nat) (x y : Int) :
    f 1 1 (k + 1) x y = x * x + x * y + ((k + 1 : Nat) : Int) * (y * y) := by
  show (1 : Int) * x * x + 1 * x * y + ((k + 1 : Nat) : Int) * y * y = _; lib_int

/-- **Class number one: p = x² + xy + Ky² ↔ −(4K − 1) is a square mod p** (p odd prime). -/
theorem rep_iff_sqrt {k : Nat} (hOne : One k) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (h2 : p ≠ 2) :
    Rep 1 1 (k + 1) (p : Int) ↔ ∃ s : Int, IDv (p : Int) (s * s + (4 * ((k + 1 : Nat) : Int) - 1)) :=
  ⟨fun ⟨x, y, hxy⟩ => sqrt_of_rep hP h1 _ x y ((f_eq k x y).symm.trans hxy),
   fun ⟨s, hs⟩ => rep_of_sqrt hOne hP h1 h2 s hs⟩

/-- **Euler 163, both directions.** -/
theorem euler163_iff {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (h2 : p ≠ 2) :
    Rep 1 1 (40 + 1) (p : Int) ↔ ∃ s : Int, IDv (p : Int) (s * s + (4 * ((40 + 1 : Nat) : Int) - 1)) :=
  rep_iff_sqrt rep163 hP h1 h2

end LibSqrtOfRep

#print axioms LibSqrtOfRep.natAbs_cases
#print axioms LibSqrtOfRep.inv_mod
#print axioms LibSqrtOfRep.no_sq_dvd
#print axioms LibSqrtOfRep.not_dvd_y
#print axioms LibSqrtOfRep.sqrt_of_rep
#print axioms LibSqrtOfRep.f_eq
#print axioms LibSqrtOfRep.rep_iff_sqrt
#print axioms LibSqrtOfRep.euler163_iff

#print axioms LibSqrtOfRep.idv_mul_r
#print axioms LibSqrtOfRep.idv_sub
#print axioms LibSqrtOfRep.not_idv_one
