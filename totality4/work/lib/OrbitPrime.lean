/-
  lib/OrbitPrime.lean — T46 shared library, cycle 615 (G369): prime order admits no proper-divisor period (hypothesis hprim of OrbitP).

  τ^p y = y, p prime (∀ d ∣ p, d = 1 ∨ d = p), 0 < d < p, τ^d y = y ⇒ τ y = y.
    per_euclid   two periods give a period at a common divisor (subtractive Euclid)
    prime_noper  the statement above
    orbit_prime  OrbitP.orbit_p under the prime-order hypothesis
  Lean 4 core only, no axioms.
-/
import lib.OrbitP

namespace LibOrbitPrime
open DetChain LibRing LibSum LibSemi LibLegSum LibOrbitP

variable {A : Type} (τ : A → A) (y : A)

theorem per_euclid : ∀ (s a b : Nat), a + b ≤ s → it τ a y = y → it τ b y = y →
    ∃ g, it τ g y = y ∧ g ∣ a ∧ g ∣ b ∧ (0 < a + b → 0 < g)
  | 0, a, b, h, ha, _ => by
    have ha0 : a = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_right a b) h) (Nat.zero_le a)
    have hb0 : b = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left b a) h) (Nat.zero_le b)
    subst ha0; subst hb0
    exact ⟨0, rfl, LibGcd.dvd_zero' 0, LibGcd.dvd_zero' 0, fun h' => absurd h' (Nat.lt_irrefl 0)⟩
  | s + 1, a, b, h, ha, hb => by
    cases a with
    | zero => exact ⟨b, hb, LibGcd.dvd_zero' b, LibGcd.dvd_refl' b, fun h' => by rw [Nat.zero_add] at h'; exact h'⟩
    | succ a' =>
      cases b with
      | zero => exact ⟨a' + 1, ha, LibGcd.dvd_refl' _, LibGcd.dvd_zero' _, fun _ => Nat.succ_pos a'⟩
      | succ b' =>
        cases Nat.lt_or_ge (a' + 1) (b' + 1) with
        | inl hl =>
          obtain ⟨c, hc⟩ := LibNatSub.le_ex (Nat.le_of_lt hl)
          have hpc : it τ c y = y := by
            have e : it τ (c + (a' + 1)) y = it τ c (it τ (a' + 1) y) := it_add τ c (a' + 1) y
            rw [ha, Nat.add_comm, ← hc, hb] at e; exact e.symm
          have hs : (a' + 1) + c ≤ s := by
            have : (a' + 1) + c < (a' + 1) + (b' + 1) := by
              rw [← hc]; exact Nat.lt_add_of_pos_left (Nat.succ_pos a')
            exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le this h)
          obtain ⟨g, hg, h1, h2, _⟩ := per_euclid s (a' + 1) c hs ha hpc
          exact ⟨g, hg, h1, by rw [hc]; exact LibGcd.dvd_add' h1 h2,
            fun _ => Nat.pos_of_ne_zero (fun e => by
              rw [e] at h1; obtain ⟨k, hk⟩ := h1
              exact Nat.noConfusion (hk.trans (Nat.zero_mul k)))⟩
        | inr hg =>
          obtain ⟨c, hc⟩ := LibNatSub.le_ex hg
          have hpc : it τ c y = y := by
            have e : it τ (c + (b' + 1)) y = it τ c (it τ (b' + 1) y) := it_add τ c (b' + 1) y
            rw [hb, Nat.add_comm, ← hc, ha] at e; exact e.symm
          have hs : c + (b' + 1) ≤ s := by
            have : c + (b' + 1) < (a' + 1) + (b' + 1) := by
              rw [Nat.add_comm c, ← hc]; exact Nat.lt_add_of_pos_right (Nat.succ_pos b')
            exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le this h)
          obtain ⟨g, hg', h1, h2, _⟩ := per_euclid s c (b' + 1) hs hpc hb
          exact ⟨g, hg', by rw [hc, Nat.add_comm]; exact LibGcd.dvd_add' h1 h2, h2,
            fun _ => Nat.pos_of_ne_zero (fun e => by
              rw [e] at h2; obtain ⟨k, hk⟩ := h2
              exact Nat.noConfusion (hk.trans (Nat.zero_mul k)))⟩

theorem le_of_dvd' {p d : Nat} (hd : 0 < d) (h : p ∣ d) : p ≤ d := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => rw [hk] at hd; exact absurd hd (Nat.lt_irrefl 0)
  | succ k' => rw [hk]; exact Nat.le_add_left p (p * k')

/-- **Prime order: 0 < d < p, τ^d y = y ⇒ τ y = y.** -/
theorem prime_noper (p : Nat) (hpr : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : it τ p y = y)
    (d : Nat) (hd0 : 0 < d) (hdp : d < p) (hd : it τ d y = y) : τ y = y := by
  obtain ⟨g, hg, h1, h2, hpos⟩ := per_euclid τ y (d + p) d p (Nat.le_refl _) hd hp
  cases hpr g h2 with
  | inl e => rw [e] at hg; exact hg
  | inr e =>
    rw [e] at h1
    exact absurd (Nat.lt_of_le_of_lt (le_of_dvd' hd0 h1) hdp) (Nat.lt_irrefl _)

/-- **Prime version of OrbitP.** -/
theorem orbit_prime {R : Type} (K : CRing R) (code : A → Nat) (q : Nat) (els : List A)
    (hpr : ∀ d, d ∣ q + 1 → d = 1 ∨ d = q + 1)
    (hinj : ∀ u v, code u = code v → u = v) (hper : ∀ x, it τ (q + 1) x = x)
    (hperm : ∀ f : A → R, sum (toSemi K) f els = sum (toSemi K) (fun x => f (τ x)) els)
    (H : A → R) (hH : ∀ x, H (τ x) = H x) (hfix : ∀ x, τ x = x → H x = K.zero) (hdec : DecidableEq A) :
    sum (toSemi K) H els
      = sum (toSemi K) (fun _ => sum (toSemi K) (fun x => K.mul (H x) (Ls K τ code q x)) els) (rng (q + 1)) :=
  orbit_p K τ code q els hinj hper (fun y d hd0 hdq hd => prime_noper τ y (q + 1) hpr (hper y) d hd0 hdq hd) hperm H hH hfix hdec

end LibOrbitPrime

#print axioms LibOrbitPrime.prime_noper
#print axioms LibOrbitPrime.orbit_prime

#print axioms LibOrbitPrime.per_euclid
#print axioms LibOrbitPrime.le_of_dvd'
