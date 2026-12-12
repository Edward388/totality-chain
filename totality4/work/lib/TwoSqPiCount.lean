/-
  lib/TwoSqPiCount.lean — T46 shared library (G1515d3, Jacobi's two-square formula): divisibility by π = u + vi and π' = v + ui.

  p = u² + v² prime, u, v ≥ 1, p ∤ 2.  inA u v p a b says π ∣ a + bi; inA v u p a b says π' ∣ a + bi (π' = i·π̄).
    lt_p, ndvd_u       u < p and p ∤ u
    cover              a² + b² = p·n  ⇒  p ∣ au + bv  ∨  p ∣ av + bu
    inA_of_first       p ∣ au + bv, p ∤ u  ⇒  inA u v p a b
    inA_or             a² + b² = p·n  ⇒  inA u v p a b ∨ inA v u p a b
    both_dvd           inA u v p a b ∧ inA v u p a b  ⇒  p ∣ a ∧ p ∣ b
    inA_of_dvd         p ∣ a ∧ p ∣ b  ⇒  inA u v p a b
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TwoSqPi
import lib.Gcd
import lib.FermatExp
import lib.TwoSqUniq

namespace LibTwoSqPiCount
open LibMod LibTwoSqP2 LibTwoSqPi

theorem lt_p {u v p : Nat} (hp : u * u + v * v = p) (hv : 1 ≤ v) : u < p := by
  rw [← hp]
  exact Nat.lt_of_le_of_lt (le_sq u) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.mul_le_mul hv hv) _))

theorem ndvd_u {u v p : Nat} (hp : u * u + v * v = p) (hu : 1 ≤ u) (hv : 1 ≤ v) : ¬ p ∣ u := fun h => by
  have hl := lt_p hp hv
  have := LibTwoSqUniq.eq_of_dvd_le h hu (Nat.le_of_lt hl)
  rw [this] at hl; exact Nat.lt_irrefl p hl

theorem cover {u v p a b n : Nat} (hp : u * u + v * v = p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hab : a * a + b * b = p * n) : p ∣ a * u + b * v ∨ p ∣ a * v + b * u := by
  apply LibGcd.euclid_prime hP
  refine ⟨u * v * n + a * b, ?_⟩
  have e : (a * u + b * v) * (a * v + b * u) = u * v * (a * a + b * b) + a * b * (u * u + v * v) := by lib_nat
  rw [e, hab, hp]; lib_nat

theorem inA_of_first {u v p a b : Nat} (hp : u * u + v * v = p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hp0 : 0 < p) (hdu : ¬ p ∣ u) (h1 : p ∣ a * u + b * v) : inA u v p a b := by
  have hbp : p ∣ b * (u * u + v * v) := ⟨b, by rw [hp]; lib_nat⟩
  have hX : p ∣ v * (a * u + b * v) := by rw [Nat.mul_comm]; exact LibGcd.dvd_mul_right' h1 v
  refine ⟨h1, ?_⟩
  cases Nat.lt_or_ge (b * u) (a * v) with
  | inr hle =>
    obtain ⟨e, he⟩ := LibHeckeRel.ex_add hle
    have H : b * u = a * v + e := by rw [he]; lib_nat
    have id : u * e + v * (a * u + b * v) = b * (u * u + v * v) := by
      rw [show b * (u * u + v * v) = (b * u) * u + b * v * v by lib_nat, H]; lib_nat
    have hue : p ∣ u * e := LibFermatExp.dvd_of_add p _ _ hp0 (by rw [id]; exact hbp) hX
    have he' : p ∣ e := (LibGcd.euclid_prime hP hue).resolve_left hdu
    rw [H, sub_left, sub_zero_le]
    exact ⟨he', LibGcd.dvd_zero' p⟩
  | inl hlt =>
    obtain ⟨e, he⟩ := LibHeckeRel.ex_add (Nat.le_of_lt hlt)
    have H : a * v = b * u + e := by rw [he]; lib_nat
    have id : u * e + b * (u * u + v * v) = v * (a * u + b * v) := by
      rw [show v * (a * u + b * v) = (a * v) * u + b * v * v by lib_nat, H]; lib_nat
    have hue : p ∣ u * e := LibFermatExp.dvd_of_add p _ _ hp0 (by rw [id]; exact hX) hbp
    have he' : p ∣ e := (LibGcd.euclid_prime hP hue).resolve_left hdu
    rw [H, sub_left, sub_zero_le]
    exact ⟨LibGcd.dvd_zero' p, he'⟩

theorem inA_or {u v p a b n : Nat} (hp : u * u + v * v = p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hab : a * a + b * b = p * n) : inA u v p a b ∨ inA v u p a b := by
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le u) (lt_p hp hv)
  have hp' : v * v + u * u = p := by rw [← hp]; lib_nat
  cases cover hp hP hab with
  | inl h => exact Or.inl (inA_of_first hp hP hp0 (ndvd_u hp hu hv) h)
  | inr h => exact Or.inr (inA_of_first hp' hP hp0 (ndvd_u hp' hv hu) h)

theorem both_aux {p x y : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp0 : 0 < p) (h2 : ¬ p ∣ 2)
    (h1 : p ∣ x + y) (he : ∀ e, x = y + e → p ∣ e) (hle : y ≤ x) : p ∣ x ∧ p ∣ y := by
  obtain ⟨e, hex⟩ := LibHeckeRel.ex_add hle
  have H : x = y + e := by rw [hex]; lib_nat
  have hpe := he e H
  have hyy : p ∣ 2 * y := LibFermatExp.dvd_of_add p _ e hp0 (by rw [show 2 * y + e = x + y by rw [H]; lib_nat]; exact h1) hpe
  have hy : p ∣ y := (LibGcd.euclid_prime hP hyy).resolve_left h2
  exact ⟨by rw [H]; exact LibGcd.dvd_add' hy hpe, hy⟩

theorem both_dvd {u v p a b : Nat} (hp : u * u + v * v = p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h2 : ¬ p ∣ 2)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hA : inA u v p a b) (hB : inA v u p a b) : p ∣ a ∧ p ∣ b := by
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le u) (lt_p hp hv)
  have hp' : v * v + u * u = p := by rw [← hp]; lib_nat
  obtain ⟨h1, _, _⟩ := hA
  obtain ⟨_, hB2, hB3⟩ := hB
  -- hB2 : p ∣ b * v - a * u,  hB3 : p ∣ a * u - b * v
  have xy : p ∣ a * u ∧ p ∣ b * v := by
    cases Nat.lt_or_ge (a * u) (b * v) with
    | inr hle => exact both_aux hP hp0 h2 h1 (fun e H => by rw [H, sub_left] at hB3; exact hB3) hle
    | inl hlt =>
      have r := both_aux hP hp0 h2 (x := b * v) (y := a * u) (by rw [show b * v + a * u = a * u + b * v by lib_nat]; exact h1)
        (fun e H => by rw [H, sub_left] at hB2; exact hB2) (Nat.le_of_lt hlt)
      exact ⟨r.2, r.1⟩
  exact ⟨(LibGcd.euclid_prime hP xy.1).resolve_right (ndvd_u hp hu hv),
    (LibGcd.euclid_prime hP xy.2).resolve_right (ndvd_u hp' hv hu)⟩

theorem dvd_sub_mul (p x y : Nat) : p ∣ p * x - p * y := by
  cases Nat.lt_or_ge x y with
  | inl hlt =>
    obtain ⟨k, hk⟩ := LibHeckeRel.ex_add (Nat.le_of_lt hlt)
    rw [show p * y = p * x + p * k by rw [hk]; lib_nat, sub_zero_le]; exact LibGcd.dvd_zero' p
  | inr hle =>
    obtain ⟨k, hk⟩ := LibHeckeRel.ex_add hle
    rw [show p * x = p * y + p * k by rw [hk]; lib_nat, sub_left]; exact ⟨k, rfl⟩

theorem inA_of_dvd {u v p a b : Nat} (ha : p ∣ a) (hb : p ∣ b) : inA u v p a b := by
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  subst ha'; subst hb'
  refine ⟨⟨a' * u + b' * v, by lib_nat⟩, ?_, ?_⟩
  · rw [show p * b' * u = p * (b' * u) by lib_nat, show p * a' * v = p * (a' * v) by lib_nat]; exact dvd_sub_mul p _ _
  · rw [show p * a' * v = p * (a' * v) by lib_nat, show p * b' * u = p * (b' * u) by lib_nat]; exact dvd_sub_mul p _ _

end LibTwoSqPiCount

#print axioms LibTwoSqPiCount.lt_p
#print axioms LibTwoSqPiCount.ndvd_u
#print axioms LibTwoSqPiCount.cover
#print axioms LibTwoSqPiCount.inA_of_first
#print axioms LibTwoSqPiCount.inA_or
#print axioms LibTwoSqPiCount.both_aux
#print axioms LibTwoSqPiCount.both_dvd
#print axioms LibTwoSqPiCount.dvd_sub_mul
#print axioms LibTwoSqPiCount.inA_of_dvd
