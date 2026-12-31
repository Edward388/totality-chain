/-
  lib/PhiFact.lean — T46 shared library, cycle 218: fast φ via factorization — φ(Π p^(e+1)) = Π p^e (p − 1).

    nF L, phiF L       for L = [(p, e), …]: Π p^(e+1),  Π p^e (p − 1)
    prime_dvd_pow      p, q prime, p ∣ q^n ⇒ p = q
    phi_pp             φ(p^(e+1)) = p^e (p − 1)
    phi_fact           if the primes are distinct, φ(nF L) = phiF L
    test: φ(1000000) = 400000  (without O(n) counting)
  Lean 4 core only, no axioms.
-/
import lib.PhiMul
import lib.PhiPrimePow
import lib.PrimeTest
import lib.Pratt

namespace LibPhiFact
open LibPrimePow LibGcd LibFastGcd LibPhi LibPhiMul LibPhiPP LibPoly

def nF : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: L => p ^ (e + 1) * nF L

def phiF : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: L => p ^ e * (p - 1) * phiF L

theorem prime_dvd_pow {p q : Nat} (hp : Prime p) (hq : Prime q) : ∀ n, p ∣ q ^ n → p = q
  | 0, h => absurd (dvd_one' h) (fun e => by rw [e] at hp; exact Nat.lt_irrefl 1 hp.1)
  | n + 1, h => by
    cases euclid_prime hp.2 (show p ∣ q ^ n * q from h) with
    | inl h' => exact prime_dvd_pow hp hq n h'
    | inr h' =>
      cases hq.2 p h' with
      | inl e => rw [e] at hp; exact absurd hp.1 (Nat.lt_irrefl 1)
      | inr e => exact e

theorem nF_pos : ∀ L : List (Nat × Nat), (∀ x, x ∈ L → Prime x.1) → 0 < nF L
  | [], _ => Nat.lt_succ_self 0
  | (p, e) :: L, h => Nat.mul_le_mul (pow_pos (Nat.lt_trans (Nat.lt_succ_self 0) (h (p, e) (List.Mem.head _)).1) (e + 1))
      (nF_pos L (fun x hx => h x (List.Mem.tail _ hx)))

theorem not_dvd_nF {p : Nat} (hp : Prime p) : ∀ L : List (Nat × Nat), (∀ x, x ∈ L → Prime x.1) →
    (∀ x, x ∈ L → x.1 ≠ p) → ¬ p ∣ nF L
  | [], _, _, h => by
    have := dvd_one' h; rw [this] at hp; exact Nat.lt_irrefl 1 hp.1
  | (q, f) :: L, hP, hne, h => by
    cases euclid_prime hp.2 (show p ∣ q ^ (f + 1) * nF L from h) with
    | inl h' => exact hne (q, f) (List.Mem.head _) (prime_dvd_pow hp (hP (q, f) (List.Mem.head _)) _ h').symm
    | inr h' => exact not_dvd_nF hp L (fun x hx => hP x (List.Mem.tail _ hx)) (fun x hx => hne x (List.Mem.tail _ hx)) h'

theorem add_cancel (x y : Nat) : ∀ a, x + a = y + a → x = y
  | 0, h => h
  | a + 1, h => add_cancel x y a (Nat.succ.inj h)

theorem phi_pp {p : Nat} (hp : Prime p) (e : Nat) : phi (p ^ (e + 1)) = p ^ e * (p - 1) := by
  have h := phi_prime_pow hp e
  have hp1 : p = (p - 1) + 1 := (LibNatSub.sub_add (Nat.le_of_lt hp.1)).symm
  have h2 : p ^ e * (p - 1) + p ^ e = p ^ (e + 1) := by
    show p ^ e * (p - 1) + p ^ e = p ^ e * p
    have e3 : p ^ e * p = p ^ e * ((p - 1) + 1) := by rw [← hp1]
    rw [e3]
    generalize p - 1 = r; generalize p ^ e = A; lib_nat
  exact add_cancel _ _ _ (h.trans h2.symm)

theorem mem_map_fst {x : Nat × Nat} : ∀ {L : List (Nat × Nat)}, x ∈ L → x.1 ∈ L.map Prod.fst
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | a :: _, List.Mem.tail _ h => List.Mem.tail a.1 (mem_map_fst h)

/-- **φ(Π p^(e+1)) = Π p^e (p − 1).** -/
theorem phi_fact : ∀ L : List (Nat × Nat), (∀ x, x ∈ L → Prime x.1) → Dist (L.map Prod.fst) → phi (nF L) = phiF L
  | [], _, _ => by decide
  | (p, e) :: L, hP, ⟨hd1, hd2⟩ => by
    have hp := hP (p, e) (List.Mem.head _)
    have hP' : ∀ x, x ∈ L → Prime x.1 := fun x hx => hP x (List.Mem.tail _ hx)
    have hnd := not_dvd_nF hp L hP' (fun x hx => hd1 x.1 (mem_map_fst hx))
    have hc : fgcd (p ^ (e + 1)) (nF L) = 1 :=
      cop_pow hp hnd (e + 1) _ (fgcd_dvd_left _ _) (fgcd_dvd_right _ _)
    show phi (p ^ (e + 1) * nF L) = p ^ e * (p - 1) * phiF L
    rw [phi_mul (pow_pos (Nat.lt_trans (Nat.lt_succ_self 0) hp.1) (e + 1)) (nF_pos L hP') hc, phi_pp hp e,
      phi_fact L hP' hd2]

theorem prime_of_isPrimeB {p : Nat} (h : LibPrimeTest.isPrimeB p = true) : Prime p :=
  ⟨LibPrattC.two_le_of_isPrimeB h, LibPrimeTest.isPrimeB_sound h⟩

example : phi 1000000 = 400000 := by
  have := phi_fact [(2, 5), (5, 5)]
    (fun x hx => by
      cases hx with
      | head => exact prime_of_isPrimeB (by decide)
      | tail _ h => cases h with
        | head => exact prime_of_isPrimeB (by decide)
        | tail _ h' => exact (nomatch h'))
    (show Dist [2, 5] by
      show (∀ b, b ∈ [5] → b ≠ 2) ∧ ((∀ b, b ∈ ([] : List Nat) → b ≠ 5) ∧ True)
      exact ⟨fun b hb => (by cases hb with | head => decide | tail _ h => exact (nomatch h)),
        fun _ h => (nomatch h), trivial⟩)
  exact this

end LibPhiFact

#print axioms LibPhiFact.phi_pp
#print axioms LibPhiFact.phi_fact

#print axioms LibPhiFact.prime_dvd_pow
#print axioms LibPhiFact.nF_pos
#print axioms LibPhiFact.not_dvd_nF
#print axioms LibPhiFact.add_cancel
#print axioms LibPhiFact.mem_map_fst
#print axioms LibPhiFact.prime_of_isPrimeB
