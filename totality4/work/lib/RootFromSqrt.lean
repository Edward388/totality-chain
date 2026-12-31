/-
  lib/RootFromSqrt.lean — T46 shared library (G2342, G2343, for agent1 T48 and agent2): from a square root of
  −(4K − 1) modulo an odd prime p to a root of t² + t + K, and then (lib/RepClassOne) to a representation.
    root_from_sqrt   p prime, p ≠ 2, p ∣ s² + (4K − 1)  ⇒  ∃ t, p ∣ t² + t + K
                     (t = (s − 1)/2 if s is odd, t = (s + p − 1)/2 if s is even; then 4(t² + t + K) = (2t + 1)² + 4K − 1)
    cof_nat          the cofactor of t² + t + K by n ≥ 1 is a natural number
    rep_of_sqrt      with lib/RepClassOne.One k: p odd prime, p ∣ s² + (4K − 1) ⇒ p = x² + xy + Ky²
    euler163         p prime, p ≠ 2, p ∣ s² + 163  ⇒  p = x² + xy + 41y²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RepClassOne
import lib.DescPrime

namespace LibRootFromSqrt
open LibInt LibGcd LibNormPiA LibRepRed LibRepClassOne

/-- an integer is 2t + 1 or 2t -/
theorem half_odd : ∀ z : Int, (∃ t, z = 2 * t + 1) ∨ (∃ t, z = 2 * t) := fun z => by
  obtain ⟨r, q, hr, hz⟩ := LibRepRed.divZ 1 z
  have e2 : ((1 + 1 : Nat) : Int) = 2 := rfl
  rw [e2] at hz
  cases r with
  | zero => exact Or.inr ⟨q, by rw [hz]; show (0 : Int) + 2 * q = 2 * q; lib_int⟩
  | succ r =>
    cases r with
    | zero => exact Or.inl ⟨q, by rw [hz]; show (1 : Int) + 2 * q = 2 * q + 1; lib_int⟩
    | succ r => exact absurd (Nat.le_of_succ_le_succ hr) (Nat.not_succ_le_zero r)

/-- an odd prime is 2m + 1 -/
theorem odd_prime {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h2 : p ≠ 2) : ∃ m : Nat, p = 2 * m + 1 := by
  have hs := LibMod.spec 2 p
  have hl := LibMod.md_lt (by decide : 0 < 2) p
  generalize LibMod.md 2 p = r at hs hl
  generalize LibMod.dv 2 p = d at hs
  cases r with
  | zero =>
    cases hP 2 ⟨d, by rw [hs]; rfl⟩ with
    | inl h => exact absurd h (by decide)
    | inr h => exact absurd h.symm h2
  | succ r =>
    cases r with
    | zero => exact ⟨d, hs⟩
    | succ r => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hl)) (Nat.not_succ_le_zero r)

theorem not_dvd_four {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (h2 : p ≠ 2) : ¬ IDv (p : Int) 4 := fun h => by
  have h' : IDv (p : Int) (2 * 2) := h
  have h2' : IDv (p : Int) 2 := (euclid_int hP h').elim id id
  have hd : p ∣ 2 := idv_natAbs h2'
  obtain ⟨k, hk⟩ := hd
  cases k with
  | zero => exact Nat.noConfusion hk
  | succ k =>
    cases k with
    | zero => exact h2 (hk.trans (by lib_nat)).symm
    | succ k =>
      have h3 : 2 * p ≤ p * (k + 1 + 1) := by lib_nat_le
      have hp2 : 2 * 2 ≤ 2 * p := Nat.mul_le_mul_left 2 h1
      exact absurd (Nat.le_trans hp2 (Nat.le_trans h3 (Nat.le_of_eq hk.symm))) (by decide)

/-- **√−(4K−1) mod p gives a root of t² + t + K.** -/
theorem root_from_sqrt {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (h2 : p ≠ 2) (K s : Int)
    (h : IDv (p : Int) (s * s + (4 * K - 1))) : ∃ t : Int, IDv (p : Int) (t * t + t + K) := by
  have key : ∀ z t : Int, z = 2 * t + 1 → IDv (p : Int) (z * z + (4 * K - 1)) → IDv (p : Int) (t * t + t + K) :=
    fun z t hz hd => by
      have e : z * z + (4 * K - 1) = 4 * (t * t + t + K) := by rw [hz]; lib_int
      rw [e] at hd
      exact (euclid_int hP hd).elim (fun h4 => absurd h4 (not_dvd_four hP h1 h2)) id
  cases half_odd s with
  | inl ho =>
    obtain ⟨t, ht⟩ := ho
    exact ⟨t, key s t ht h⟩
  | inr he =>
    obtain ⟨u, hu⟩ := he
    -- s + p is odd
    obtain ⟨m, hm⟩ := odd_prime hP h2
    have hmI : (p : Int) = 2 * (m : Int) + 1 := by rw [hm]; rfl
    refine ⟨u + (m : Int), key (s + (p : Int)) (u + (m : Int)) (by rw [hu, hmI]; lib_int) ?_⟩
    obtain ⟨c, hc⟩ := h
    exact ⟨c + 2 * s + (p : Int), by
      have : (s + (p : Int)) * (s + (p : Int)) + (4 * K - 1) = (s * s + (4 * K - 1)) + (p : Int) * (2 * s + (p : Int)) := by lib_int
      rw [this, hc]; lib_int⟩

/-- the cofactor of a value of t² + t + K (K ≥ 1) by a positive n is a natural number. -/
theorem cof_nat (a0 k : Nat) (t c : Int) (h : t * t + t + ((k + 1 : Nat) : Int) = ((a0 + 1 : Nat) : Int) * c) :
    ∃ c' : Nat, c = (c' : Int) := by
  cases c with
  | ofNat c' => exact ⟨c', rfl⟩
  | negSucc m =>
    have e : 4 * (t * t + t + ((k + 1 : Nat) : Int)) = (2 * t + 1) * (2 * t + 1) + ((4 * k + 3 : Nat) : Int) := by
      show _ = _ + (4 * ((k : Nat) : Int) + 3); show 4 * (t * t + t + (((k : Nat) : Int) + 1)) = _; lib_int
    rw [h, sq_natAbs (2 * t + 1)] at e
    have e2 : ((4 * a0 + 3 + 1 : Nat) : Int) * Int.negSucc m = 4 * (((a0 + 1 : Nat) : Int) * Int.negSucc m) := by
      show (((4 * a0 + 3 : Nat) : Int) + 1) * _ = 4 * ((((a0 : Nat) : Int) + 1) * _)
      show (4 * ((a0 : Nat) : Int) + 3 + 1) * _ = _; lib_int
    rw [← e2] at e
    exact absurd e (LibRepRed.neg_ne (4 * a0 + 3) m _)

/-- **Euler / Gauss for class number one**: an odd prime p with −(4K − 1) a square mod p is x² + xy + Ky². -/
theorem rep_of_sqrt {k : Nat} (hOne : One k) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (h2 : p ≠ 2)
    (s : Int) (h : IDv (p : Int) (s * s + (4 * ((k + 1 : Nat) : Int) - 1))) : Rep 1 1 (k + 1) (p : Int) := by
  obtain ⟨t, ht⟩ := root_from_sqrt hP h1 h2 _ s h
  obtain ⟨c, hc⟩ := ht
  obtain ⟨a0, ha0⟩ : ∃ a0, p = a0 + 1 := ⟨p - 1, by
    cases p with
    | zero => exact absurd h1 (by decide)
    | succ p => rfl⟩
  subst ha0
  obtain ⟨c', hc'⟩ := cof_nat a0 k t c hc
  subst hc'
  exact hOne a0 c' t hc.symm

/-- **Euler**: an odd prime p dividing s² + 163 is x² + xy + 41y². -/
theorem euler163 {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (h2 : p ≠ 2) (s : Int)
    (h : IDv (p : Int) (s * s + (4 * ((40 + 1 : Nat) : Int) - 1))) : Rep 1 1 (40 + 1) (p : Int) :=
  rep_of_sqrt rep163 hP h1 h2 s h

end LibRootFromSqrt

#print axioms LibRootFromSqrt.half_odd
#print axioms LibRootFromSqrt.odd_prime
#print axioms LibRootFromSqrt.root_from_sqrt
#print axioms LibRootFromSqrt.cof_nat
#print axioms LibRootFromSqrt.rep_of_sqrt
#print axioms LibRootFromSqrt.euler163

#print axioms LibRootFromSqrt.not_dvd_four
