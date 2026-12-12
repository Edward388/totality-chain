/-
  lib/InertDvd.lean — T46 shared library (G2357–G2359, for agent1 T48 and agent2): how a prime p divides
  N(x, y) = x² + xy + Ky² according to −(4K − 1) mod p (split / inert / ramified).
    idv_dec        IDv p y ∨ ¬ IDv p y   (by remainder, lib/PrimePow.dvd_dec)
    sqrt_of_dvd    p prime, p ∣ N(x, y), p ∤ y ⇒ ∃ s, p ∣ s² + (4K − 1)
    inert_dvd      −(4K − 1) not a square mod p, p ∣ N(x, y) ⇒ p ∣ x ∧ p ∣ y
    inert_even     inert p, N(x, y) = p·m ⇒ p ∣ m          (so p² ∣ N(x, y))
    ram_dvd        p prime, p ∣ 4K − 1, p ∣ N(x, y) ⇒ p ∣ 2x + y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqrtOfRep
import lib.PrimeRepUnique

namespace LibInertDvd
open LibInt LibGcd LibNormPiA LibNormCS LibSqrtOfRep

theorem idv_dec {p : Nat} (h1 : 1 < p) (y : Int) : IDv (p : Int) y ∨ ¬ IDv (p : Int) y :=
  (LibPrimePow.dvd_dec p y.natAbs (Nat.lt_trans (Nat.lt_succ_self 0) h1)).elim
    (fun h => Or.inl (natAbs_idv h)) (fun h => Or.inr (fun h' => h (idv_natAbs h')))

/-- **p ∣ N(x, y), p ∤ y ⇒ −(4K − 1) is a square mod p.** -/
theorem sqrt_of_dvd {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (K x y : Int)
    (hN : IDv (p : Int) (N K x y)) (hy : ¬ IDv (p : Int) y) : ∃ s : Int, IDv (p : Int) (s * s + (4 * K - 1)) := by
  obtain ⟨w, c, hc⟩ := inv_mod hP hy
  obtain ⟨n, hn⟩ := hN
  refine ⟨(2 * x + y) * w, 4 * n * (w * w) + (4 * K - 1) * (c * (1 + y * w)), ?_⟩
  have e : (2 * x + y) * w * ((2 * x + y) * w) + (4 * K - 1)
      = 4 * N K x y * (w * w) + (4 * K - 1) * ((1 - y * w) * (1 + y * w)) := by unfold N; lib_int
  rw [e, hn, hc]; lib_int

/-- **Inert primes**: if −(4K − 1) is not a square mod p and p ∣ N(x, y), then p ∣ x and p ∣ y. -/
theorem inert_dvd {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K x y : Int)
    (hno : ¬ ∃ s : Int, IDv (p : Int) (s * s + (4 * K - 1))) (hN : IDv (p : Int) (N K x y)) :
    IDv (p : Int) x ∧ IDv (p : Int) y := by
  cases idv_dec h1 y with
  | inr hy => exact absurd (sqrt_of_dvd hP K x y hN hy) hno
  | inl hy =>
    obtain ⟨b, hb⟩ := hy
    obtain ⟨n, hn⟩ := hN
    have hxx : IDv (p : Int) (x * x) := ⟨n - x * b - K * (b * y), by
      have e : x * x = N K x y - x * y - K * (y * y) := by unfold N; lib_int
      rw [e, hn, hb]; lib_int⟩
    exact ⟨(euclid_int hP hxx).elim id id, ⟨b, hb⟩⟩

/-- **Inert primes divide norms to even order**: N(x, y) = p·m ⇒ p ∣ m. -/
theorem inert_even {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K x y m : Int)
    (hno : ¬ ∃ s : Int, IDv (p : Int) (s * s + (4 * K - 1))) (hN : N K x y = (p : Int) * m) : IDv (p : Int) m := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_dvd hP h1 K x y hno ⟨m, hN⟩
  have hp0 : (p : Int) ≠ 0 := fun h0 => by
    have : p = 0 := Int.ofNat.inj h0
    rw [this] at h1; exact absurd h1 (by decide)
  refine ⟨N K a b, ?_⟩
  have e : (p : Int) * m = (p : Int) * ((p : Int) * N K a b) := by
    rw [← hN, ha, hb]; unfold N; lib_int
  -- cancel p via natAbs on the difference
  have e2 : (p : Int) * (m - (p : Int) * N K a b) = 0 := by
    have : (p : Int) * (m - (p : Int) * N K a b) = (p : Int) * m - (p : Int) * ((p : Int) * N K a b) := by lib_int
    rw [this, e]; lib_int
  cases LibPrimeRepUnique.int_mul_zero e2 with
  | inl h => exact absurd h hp0
  | inr h =>
    calc m = (m - (p : Int) * N K a b) + (p : Int) * N K a b := by lib_int
      _ = 0 + (p : Int) * N K a b := by rw [h]
      _ = (p : Int) * N K a b := by lib_int

/-- **Ramified primes**: p prime, p ∣ 4K − 1, p ∣ N(x, y) ⇒ p ∣ 2x + y. -/
theorem ram_dvd {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (K x y : Int)
    (hd : IDv (p : Int) (4 * K - 1)) (hN : IDv (p : Int) (N K x y)) : IDv (p : Int) (2 * x + y) := by
  obtain ⟨c, hc⟩ := hd
  obtain ⟨n, hn⟩ := hN
  have hsq : IDv (p : Int) ((2 * x + y) * (2 * x + y)) := ⟨4 * n - c * (y * y), by
    have e : (2 * x + y) * (2 * x + y) = 4 * N K x y - (4 * K - 1) * (y * y) := by unfold N; lib_int
    rw [e, hn, hc]; lib_int⟩
  exact (euclid_int hP hsq).elim id id

end LibInertDvd

#print axioms LibInertDvd.idv_dec
#print axioms LibInertDvd.sqrt_of_dvd
#print axioms LibInertDvd.inert_dvd
#print axioms LibInertDvd.inert_even
#print axioms LibInertDvd.ram_dvd
