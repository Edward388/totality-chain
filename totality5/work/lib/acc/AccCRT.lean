/-
  lib/acc/AccCRT.lean — T46 shared library, ACC0 groundwork (P vs NP step 3): for coprime moduli a, b the MOD a·b
  gate is the OR of the MOD a and MOD b gates, so a MOD m gate is an OR of MOD p^e gates over the prime powers of m.
    mul_dvd_cop      a, b coprime, a ∣ c, b ∣ c  ⇒  a·b ∣ c      (via the inverse of a modulo b, lib/CRT inv_mod)
    modB_cop         a, b coprime, 0 < a, 0 < b  ⇒  modB (a·b) c = (modB a c || modB b c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CRT
import lib.acc.AccFermatInd

namespace LibAccCRT
open LibMod LibAccFermatInd

/-- **Coprime divisors multiply.** -/
theorem mul_dvd_cop {a b c : Nat} (hb : 0 < b) (hc : ∀ d, d ∣ a → d ∣ b → d = 1) (ha : a ∣ c) (hbc : b ∣ c) :
    a * b ∣ c := by
  match ha, LibCRT.inv_mod hb hc with
  | ⟨u, hu⟩, ⟨s, hs⟩ =>
    have h1 : md b (a * s * u) = md b u := by
      rw [← md_mul_l hb, hs, md_mul_l hb, Nat.one_mul]
    have e : a * s * u = s * c := by rw [hu]; generalize s = x; lib_nat
    have h2 : md b (a * s * u) = 0 := by
      rw [e, ← md_mul_r hb, md_zero_of_dvd hb hbc]; exact md_of_lt hb hb
    match dvd_of_md_zero (h1.symm.trans h2) with
    | ⟨v, hv⟩ => exact ⟨v, by rw [hu, hv]; generalize v = y; lib_nat⟩

theorem modB_false {m c : Nat} (h : md m c = 0) : modB m c = false := by unfold modB; rw [h]

theorem modB_zero {m c : Nat} (h : modB m c = false) : md m c = 0 := by
  unfold modB at h
  match e : md m c with
  | 0 => rfl
  | _ + 1 => rw [e] at h; exact Bool.noConfusion h

/-- **MOD a·b = MOD a OR MOD b for coprime a, b.** -/
theorem modB_cop {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hc : ∀ d, d ∣ a → d ∣ b → d = 1) (c : Nat) :
    modB (a * b) c = (modB a c || modB b c) := by
  cases ea : modB a c with
  | true => exact modB_of_mul ha ea
  | false =>
    cases eb : modB b c with
    | true => rw [Nat.mul_comm]; exact modB_of_mul hb eb
    | false =>
      have hab : 0 < a * b := Nat.mul_pos ha hb
      exact modB_false (md_zero_of_dvd hab (mul_dvd_cop hb hc (dvd_of_md_zero (modB_zero ea))
        (dvd_of_md_zero (modB_zero eb))))

end LibAccCRT

#print axioms LibAccCRT.mul_dvd_cop
#print axioms LibAccCRT.modB_false
#print axioms LibAccCRT.modB_zero
#print axioms LibAccCRT.modB_cop
