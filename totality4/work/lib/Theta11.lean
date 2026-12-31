/-
  lib/Theta11.lean — T46 shared library (G1520e): the theta series of x² + xy + 3y² is an Eisenstein series.

    chi11_cases    χ₋₁₁(n) ∈ {1, −1, 0}, and χ₋₁₁(n) = 0 ⇒ 11 ∣ n
    odd_prime_k    p prime, ¬ p ∣ 2 ⇒ p = k m + 1 for some m      (p = 2(m+1) + 1)
    prime_data     every prime is split (χ = 1, p = N(π)), inert (χ = −1) or ramified (p = 11 = N(−1, 2))
    RH_one         RH 2 1 = 1
    theta11_half   n > 0 ⇒ RH(n) = Σ_{d ∣ n} χ₋₁₁(d)
    theta11        n > 0 ⇒ #{(x, y) ∈ ℤ² : x² + xy + 3y² = n} = 2 Σ_{d ∣ n} χ₋₁₁(d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QR11
import lib.NormPiF

namespace LibTheta11
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiB LibNormPiF LibChi11

def chkCases : Bool := allB 11 (fun r => ieq (F11 r) 1 || ieq (F11 r) (-1) || (ieq (F11 r) 0 && Nat.beq r 0))

theorem chkCases_true : chkCases = true := by decide

theorem ieq_eq {a b : Int} (h : ieq a b = true) : a = b := by
  cases e : Int.decEq a b with
  | isTrue h' => exact h'
  | isFalse h' => rw [ieq_false h'] at h; exact Bool.noConfusion h

theorem or3 {a b c : Bool} (h : (a || b || c) = true) : a = true ∨ b = true ∨ c = true := by
  cases a <;> cases b <;> cases c <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Bool.noConfusion h

theorem chi11_cases (n : Nat) : chi11 n = 1 ∨ chi11 n = -1 ∨ (chi11 n = 0 ∧ 11 ∣ n) := by
  have hr : md 11 n < 11 := md_lt (by decide) n
  have t := allB_spec 11 _ chkCases_true (md 11 n) hr
  rcases or3 t with h | h | h
  · exact Or.inl (ieq_eq h)
  · exact Or.inr (Or.inl (ieq_eq h))
  · obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split h
    exact Or.inr (Or.inr ⟨ieq_eq h1, dvd_of_md_zero (Nat.eq_of_beq_eq_true h2)⟩)

theorem odd_prime_k {p : Nat} (hP : LibPrimePow.Prime p) (h2 : ¬ p ∣ 2) : ∃ m, p = LibEulerCrit.k m + 1 := by
  have s := spec 2 p
  have hr := md_lt (n := 2) (by decide) p
  generalize dv 2 p = q at s
  generalize md 2 p = r at s hr
  match r, hr with
  | 0, _ =>
    have hd : 2 ∣ p := ⟨q, by rw [s]; lib_nat⟩
    have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
    cases p2.2 p (by
      cases hP.2 2 hd with
      | inl e => exact absurd e (by decide)
      | inr e => rw [← e]; exact ⟨1, rfl⟩) with
    | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
    | inr e => exact absurd ⟨1, by rw [e]⟩ h2
  | 1, _ =>
    match q, s with
    | 0, s => exact absurd (s ▸ hP.1 : 1 < 2 * 0 + 1) (Nat.lt_irrefl 1)
    | m + 1, s => exact ⟨m, s⟩
  | r + 2, hr => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)) (Nat.not_lt_zero r)

theorem p11_eq {p : Nat} (hP : LibPrimePow.Prime p) (h : 11 ∣ p) : p = 11 := by
  have p11 : LibPrimePow.Prime 11 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases hP.2 11 h with
  | inl e => exact absurd e (by decide)
  | inr e => exact e.symm

theorem ndvd11 {p : Nat} (hP : LibPrimePow.Prime p) (hne : p ≠ 11) : ¬ p ∣ 11 := fun hd => by
  have p11 : LibPrimePow.Prime 11 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases p11.2 p hd with
  | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
  | inr e => exact hne e

theorem n11_2 : ¬ 11 ∣ 2 := fun hd => by
  have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases p2.2 11 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)

theorem prime_data (p : Nat) (hP : LibPrimePow.Prime p) :
    (chi11 p = 1 ∧ (∃ u v : Int, Nf (2 + 1) u v = (p : Int)) ∧ ¬ p ∣ 4 * 2 + 3)
      ∨ (chi11 p = -1 ∧ ∀ x y : Int, IDv (p : Int) (Nf (2 + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
      ∨ (chi11 p = 0 ∧ (∃ u v : Int, Nf (2 + 1) u v = (p : Int)) ∧ ¬ p ∣ 2 ∧ p ∣ 4 * 2 + 3) := by
  rcases chi11_cases p with hc | hc | ⟨hc, hd⟩
  · have hne : p ≠ 11 := fun e => by rw [e] at hc; exact absurd hc (by decide)
    have h2 : ¬ p ∣ 2 := fun hd2 => by
      have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
      cases p2.2 p hd2 with
      | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
      | inr e => rw [e] at hc; exact absurd hc (by decide)
    obtain ⟨m, hm⟩ := odd_prime_k hP h2
    have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
    obtain ⟨t, ht⟩ := LibQR11.root11 m hp1 (hm ▸ hne) (hm ▸ hc)
    rw [← hm] at ht
    exact Or.inl ⟨hc, LibSplit11.pi_of_root11 hP h2 t ht, ndvd11 hP hne⟩
  · exact Or.inr (Or.inl ⟨hc, inert11 hP hc⟩)
  · have e := p11_eq hP hd
    subst e
    exact Or.inr (Or.inr ⟨hc, ⟨-1, 2, rfl⟩, n11_2, ⟨1, rfl⟩⟩)

set_option maxRecDepth 100000 in
theorem RH_one : RH 2 1 = 1 := by decide

theorem theta11_half {n : Nat} (hn : 0 < n) :
    (RH 2 n : Int) = LibEisGen.e LibInt.intR chi11 (LibDivFun.one1 LibInt.intR) n :=
  theta_eis 2 chi11 chi11_cmult prime_data RH_one hn

theorem theta11 {n : Nat} (hn : 0 < n) :
    (RZ 2 n : Int) = 2 * LibEisGen.e LibInt.intR chi11 (LibDivFun.one1 LibInt.intR) n := by
  rw [RZ_eq_RH 2 hn, LibTwoSqJacobi.cast_add, theta11_half hn]; lib_int

end LibTheta11

#print axioms LibTheta11.chi11_cases
#print axioms LibTheta11.odd_prime_k
#print axioms LibTheta11.n11_2
#print axioms LibTheta11.ndvd11
#print axioms LibTheta11.p11_eq
#print axioms LibTheta11.prime_data
#print axioms LibTheta11.RH_one
#print axioms LibTheta11.theta11_half
#print axioms LibTheta11.theta11

#print axioms LibTheta11.chkCases_true
#print axioms LibTheta11.ieq_eq
#print axioms LibTheta11.or3
