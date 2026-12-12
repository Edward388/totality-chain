/-
  lang/HeckeUniq — T51 (tool for G4 (b2)), cycle 799: **normalized Hecke eigen-sequences are determined by their prime coefficients**.
  Two sequences a, b : ℕ → ℤ with a(1) = b(1) = 1, both multiplicative on p^(k+1)·m (p prime, p ∤ m), both satisfying the
  Euler recursion c(p^(k+2)) = c(p) c(p^(k+1)) − w(p) c(p^k) with the same weight w (w(p) = p at good primes, 0 at bad ones),
  and a(p) = b(p) at every prime p, agree at every n ≥ 1:
    pp_eq      a(p^k) = b(p^k) for all k
    uniq       a(n) = b(n) for all n ≥ 1                     (strong induction by fuel, G4b1.factor)
  So a q-series identity Σ a(n)qⁿ = Σ b(n)qⁿ reduces to the Hecke structure of both sides and the equality of a(p).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.G4b1

namespace HeckeUniq

open FTAChain Frobenius

theorem pp_eq (a b w : Nat → Int) (P : Nat) (ha1 : a 1 = 1) (hb1 : b 1 = 1) (h1 : P ^ 1 = P) (hab : a P = b P)
    (hrA : ∀ k, a (P ^ (k + 2)) = a P * a (P ^ (k + 1)) - w P * a (P ^ k))
    (hrB : ∀ k, b (P ^ (k + 2)) = b P * b (P ^ (k + 1)) - w P * b (P ^ k)) :
    ∀ k, a (P ^ k) = b (P ^ k) ∧ a (P ^ (k + 1)) = b (P ^ (k + 1))
  | 0 => ⟨by show a 1 = b 1; rw [ha1, hb1], by rw [h1]; exact hab⟩
  | k + 1 => by
    match pp_eq a b w P ha1 hb1 h1 hab hrA hrB k with
    | ⟨e0, e1⟩ => exact ⟨e1, by rw [hrA k, hrB k, e0, e1, hab]⟩

/-- **Uniqueness**: equal prime coefficients ⇒ equal sequences. -/
theorem uniq (a b w : Nat → Int) (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (hmA : ∀ l k m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      a ((l + 2) ^ (k + 1) * (m + 1)) = a ((l + 2) ^ (k + 1)) * a (m + 1))
    (hmB : ∀ l k m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      b ((l + 2) ^ (k + 1) * (m + 1)) = b ((l + 2) ^ (k + 1)) * b (m + 1))
    (hrA : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) →
      a ((l + 2) ^ (k + 2)) = a (l + 2) * a ((l + 2) ^ (k + 1)) - w (l + 2) * a ((l + 2) ^ k))
    (hrB : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) →
      b ((l + 2) ^ (k + 2)) = b (l + 2) * b ((l + 2) ^ (k + 1)) - w (l + 2) * b ((l + 2) ^ k))
    (hab : ∀ l, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → a (l + 2) = b (l + 2)) :
    ∀ i, a (i + 1) = b (i + 1) := by
  have hpp : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → a ((l + 2) ^ (k + 1)) = b ((l + 2) ^ (k + 1)) := fun l k hp => by
    have h1 : (l + 2) ^ 1 = l + 2 := by show 1 * (l + 2) = l + 2; exact (nmul_comm 1 (l + 2)).trans (nmul_one _)
    exact (pp_eq a b w (l + 2) ha1 hb1 h1 (hab l hp) (hrA l · hp) (hrB l · hp) k).2
  have main : ∀ fuel i, Le i fuel → a (i + 1) = b (i + 1) := by
    intro fuel
    induction fuel with
    | zero =>
      intro i hle
      match hle with
      | ⟨c, hc⟩ => rw [G4b1.az i c hc, ha1, hb1]
    | succ f ih =>
      intro i hle
      cases i with
      | zero => rw [ha1, hb1]
      | succ i' =>
        match G4b1.factor i' with
        | ⟨l, k, m, hp, hn, hnd, ⟨c', hc'⟩⟩ =>
          match hle with
          | ⟨c, hc⟩ =>
            have e2 := ih m ⟨c' + c, Nat.succ.inj (show m + (c' + c) + 1 = f + 1 by rw [← hc, ← hc']; lib_nat)⟩
            show a (i' + 2) = b (i' + 2)
            rw [hn, hmA l k m hp hnd, hmB l k m hp hnd, hpp l k hp, e2]
  exact fun i => main i i ⟨0, rfl⟩

end HeckeUniq

#print axioms HeckeUniq.pp_eq
#print axioms HeckeUniq.uniq
