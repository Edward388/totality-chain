/-
  bsd/GaussIrrDiv.lean — T39 goal BB-1q-4c (toward the primary factorization in Z[i]): every Gaussian integer a of norm
  n > 1 has an irreducible divisor p of norm > 1 (irr_div). By descent on n: the divisors of a lie in a finite box
  (bsd/GaussBox.mem_box_div) and divisibility is decided (bsd/GaussDvdDec.gdvd_dec), so either some divisor d of a has
  1 < N(d) < n, and an irreducible divisor of d divides a, or none has, and then a itself is irreducible: a divisor
  of norm 1 is a unit (bsd/GaussNorm.unit_of_norm1), and a divisor d of norm n has a = d c with N(c) = 1, so
  d = a conj(c).
    zero_mul', one_of_mul      0 C = 0; n = n C with n > 1 gives C = 1
    dvd_trans, dvd_self        divisibility
    irr_div_fuel, irr_div      the statement
  Lean 4 core plus bsd/GaussIrr, bsd/GaussDvdDec, bsd/GaussBox, lib/PhiFact. Proofs by hand.
-/
import bsd.GaussIrr
import bsd.GaussDvdDec
import bsd.GaussBox
import lib.PhiFact

namespace GaussIrrDiv
open LibInt EulerMatch GaussEuclid GaussNorm GaussPrime GaussBox

theorem zero_mul' : ∀ C : Nat, 0 * C = 0
  | 0 => rfl
  | C + 1 => zero_mul' C

theorem zero_add' : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add' n)

/-- **n = n C with n > 1 gives C = 1.** -/
theorem one_of_mul (n C : Nat) (hn : 1 < n) (h : n = n * C) : C = 1 := by
  cases C with
  | zero => exact absurd (h.trans rfl : n = 0) (fun e => by rw [e] at hn; exact Nat.not_succ_le_zero 1 hn)
  | succ C' =>
    have e1 : 0 + n = n * C' + n := (zero_add' n).trans h
    have e2 : 0 = n * C' := LibPhiFact.add_cancel 0 (n * C') n e1
    cases C' with
    | zero => rfl
    | succ C'' =>
      have e3 : n * C'' + n = 0 := e2.symm
      have hle : n ≤ n * C'' + n := LibMod.le_add_l n (n * C'')
      rw [e3] at hle
      exact absurd (Nat.lt_of_lt_of_le hn hle) (Nat.not_lt_zero 1)

theorem dvd_trans (p d a : Int × Int) (h1 : GDvd p d) (h2 : GDvd d a) : GDvd p a := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨c, hc⟩ := h2
  exact ⟨gmul e c, by rw [hc, he, id4]⟩

theorem dvd_self (a : Int × Int) : GDvd a a := ⟨(1, 0), (GaussIrr.g_mul_one a).symm⟩

/-- The descent, by fuel on the norm. -/
theorem irr_div_fuel : ∀ (F n : Nat) (a : Int × Int), n < F → 1 < n → gnormI a = Int.ofNat n →
    ∃ p, GIrr p ∧ GDvd p a ∧ 1 < normN p
  | 0, n, _, hF, _, _ => absurd hF (Nat.not_lt_zero n)
  | F + 1, n, a, hF, hn, ha => by
    have hn0 : 0 < n := Nat.lt_trans (Nat.zero_lt_succ 0) hn
    cases list_dec (fun d => GDvd d a ∧ 1 < normN d ∧ normN d < n) (boxL (intsL n) (intsL n)) (fun d _ => by
      cases Nat.lt_or_ge 1 (normN d) with
      | inr g => exact Or.inr (fun h => Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le h.2.1 g))
      | inl h1 =>
        cases Nat.lt_or_ge (normN d) n with
        | inr g => exact Or.inr (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h.2.2 g))
        | inl h2 =>
          cases GaussDvdDec.gdvd_dec d a (normN d) (Nat.lt_trans (Nat.zero_lt_succ 0) h1) (norm_eq d) with
          | inl h3 => exact Or.inl ⟨h3, h1, h2⟩
          | inr h3 => exact Or.inr (fun h => h3 h.1)) with
    | inl ex =>
      obtain ⟨d, _, hd, h1, h2⟩ := ex
      have hF' : normN d < F := Nat.lt_of_lt_of_le h2 (Nat.le_of_lt_succ hF)
      obtain ⟨p, hp, hpd, hp1⟩ := irr_div_fuel F (normN d) d hF' h1 (norm_eq d)
      exact ⟨p, hp, dvd_trans p d a hpd hd, hp1⟩
    | inr none =>
      have hna : normN a = n := Int.ofNat.inj ((norm_eq a).symm.trans ha)
      refine ⟨a, ?_, dvd_self a, by rw [hna]; exact hn⟩
      intro d hd
      have mem := mem_box_div d a hd n hn0 ha
      obtain ⟨C, hC, e⟩ := div_norm d a hd n hn0 ha
      have hD : normN d ≤ n := by rw [e]; exact le_mul_pos _ _ hC
      cases Nat.lt_or_ge 1 (normN d) with
      | inl h1 =>
        cases Nat.lt_or_ge (normN d) n with
        | inl h2 => exact absurd ⟨hd, h1, h2⟩ (none d mem)
        | inr g =>
          have eD : normN d = n := Nat.le_antisymm hD g
          obtain ⟨c, hc⟩ := hd
          have nc : gnormI a = gnormI d * gnormI c := by rw [hc]; exact norm_mul d c
          rw [ha, norm_eq d, norm_eq c, eD] at nc
          have c1 : normN c = 1 := one_of_mul n (normN c) hn (Int.ofNat.inj nc)
          have u : gmul c (conj c) = (1, 0) := unit_of_norm1 c (by rw [norm_eq c, c1]; rfl)
          refine Or.inr ⟨conj c, ?_⟩
          rw [hc, id4, u, GaussIrr.g_mul_one]
      | inr g =>
        cases Nat.lt_or_ge 0 (normN d) with
        | inl h0 =>
          have e1 : normN d = 1 := Nat.le_antisymm g h0
          exact Or.inl ⟨conj d, unit_of_norm1 d (by rw [norm_eq d, e1]; rfl)⟩
        | inr g0 =>
          have e0 : normN d = 0 := Nat.le_antisymm g0 (Nat.zero_le _)
          rw [e0, zero_mul'] at e
          rw [e] at hn
          exact absurd hn (Nat.not_lt_zero 1)

/-- **Every Gaussian integer of norm n > 1 has an irreducible divisor of norm > 1.** -/
theorem irr_div (a : Int × Int) (n : Nat) (hn : 1 < n) (ha : gnormI a = Int.ofNat n) :
    ∃ p, GIrr p ∧ GDvd p a ∧ 1 < normN p :=
  irr_div_fuel (n + 1) n a (Nat.lt_succ_self n) hn ha

end GaussIrrDiv

#print axioms GaussIrrDiv.zero_mul'
#print axioms GaussIrrDiv.zero_add'
#print axioms GaussIrrDiv.one_of_mul
#print axioms GaussIrrDiv.dvd_trans
#print axioms GaussIrrDiv.dvd_self
#print axioms GaussIrrDiv.irr_div_fuel
#print axioms GaussIrrDiv.irr_div
