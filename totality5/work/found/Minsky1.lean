/-
  Line register machines → two-counter machines (Minsky), part 1.
  found/Minsky1 — the arithmetic of the encoding: the moduli are Sylvester's
  numbers m_n = P_n + 1 with P_0 = 1, P_{n+1} = P_n · m_n (pairwise coprime:
  m_k divides P_n for k < n, and a common divisor of P_n and P_n + 1 is 1);
  a store s on registers below K is encoded as E s K = ∏_{r<K} m_r^{s r}.
  Increment of r multiplies by m_r, a non-zero register can be decremented by
  dividing by m_r, and m_r divides E s K exactly when s r ≠ 0 (Gauss's lemma
  from lib/Gcd).  Division with remainder and its uniqueness.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import lib.Gcd
import found.RegComp1

namespace Found

namespace Mk

open LibGcd RC

theorem le_cases {n m : Nat} (h : n ≤ m) : n = m ∨ n < m := by
  induction h with
  | refl => exact Or.inl rfl
  | step h _ => exact Or.inr (Nat.lt_succ_of_le h)

theorem add_cancel' : (k : Nat) → {i j : Nat} → k + i = k + j → i = j
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, _, _, h => add_cancel' k (Nat.succ.inj (by rw [Nat.succ_add, Nat.succ_add] at h; exact h))

/-! ## Sylvester's moduli -/

def P : Nat → Nat
  | 0 => 1
  | n + 1 => P n * (P n + 1)

def mo (n : Nat) : Nat := P n + 1

theorem P_pos : (n : Nat) → ∃ k, P n = k + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => match P_pos n with
    | ⟨k, hk⟩ => ⟨k * (k + 2) + k + 1, by show P n * (P n + 1) = _; rw [hk]; lib_nat⟩

theorem mo_two (n : Nat) : ∃ k, mo n = k + 2 :=
  match P_pos n with
  | ⟨k, hk⟩ => ⟨k, by show P n + 1 = k + 2; rw [hk]⟩

theorem mo_ne_one (n : Nat) : mo n ≠ 1 := fun e =>
  match mo_two n with
  | ⟨_, hk⟩ => Nat.noConfusion (Nat.succ.inj (hk.symm.trans e))

theorem dvd_P : (n k : Nat) → k < n → mo k ∣ P n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, h => (le_cases (Nat.le_of_lt_succ h)).elim
      (fun e => by
        subst e
        exact ⟨P k, by show P k * (P k + 1) = (P k + 1) * P k; lib_nat⟩)
      (fun hl => by
        show mo k ∣ P n * (P n + 1)
        exact dvd_mul_right' (dvd_P n k hl) _)

theorem dvd_succ_one {d a : Nat} (h1 : d ∣ a) (h2 : d ∣ a + 1) : d = 1 := by
  obtain ⟨c1, e1⟩ := h1
  obtain ⟨c2, e2⟩ := h2
  apply dvd_one'
  apply idv_nat
  refine ⟨Int.ofNat c2 - Int.ofNat c1, ?_⟩
  have i1 : Int.ofNat a = Int.ofNat d * Int.ofNat c1 := by rw [e1]; rfl
  have i2 : Int.ofNat a + 1 = Int.ofNat d * Int.ofNat c2 := by
    show Int.ofNat (a + 1) = _
    rw [e2]; rfl
  calc Int.ofNat 1 = (Int.ofNat a + 1) - Int.ofNat a := by
        show (1 : Int) = _
        lib_int
    _ = Int.ofNat d * (Int.ofNat c2 - Int.ofNat c1) := by rw [i2, i1]; lib_int

/-- coprimality -/
def Cop (a b : Nat) : Prop := ∀ d, d ∣ a → d ∣ b → d = 1

theorem mo_cop {i j : Nat} (h : i ≠ j) : Cop (mo i) (mo j) := fun _ hi hj =>
  (Nat.lt_or_ge i j).elim
    (fun hl => dvd_succ_one (dvd_trans' hi (dvd_P j i hl)) hj)
    (fun hg => (le_cases hg).elim (fun e => absurd e.symm h)
      (fun hl => dvd_succ_one (dvd_trans' hj (dvd_P i j hl)) hi))

theorem cop_mul {a b c : Nat} (hb : Cop a b) (hc : Cop a c) : Cop a (b * c) := fun d ha hbc =>
  have hdb : Cop d b := fun e he1 he2 => hb e (dvd_trans' he1 ha) he2
  hc d ha (gauss hdb (by obtain ⟨k, hk⟩ := hbc; exact ⟨k, by rw [← hk]; lib_nat⟩))

def pw (b : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => pw b e * b

theorem cop_pw {a b : Nat} (h : Cop a b) : (e : Nat) → Cop a (pw b e)
  | 0 => fun _ _ h1 => dvd_one' h1
  | e + 1 => cop_mul (cop_pw h e) h

/-! ## the encoding of a store -/

def E (s : Nat → Nat) : Nat → Nat
  | 0 => 1
  | K + 1 => E s K * pw (mo K) (s K)

theorem E_congr (s t : Nat → Nat) : (K : Nat) → (∀ j, j < K → s j = t j) → E s K = E t K
  | 0, _ => rfl
  | K + 1, h => by
    show E s K * pw (mo K) (s K) = E t K * pw (mo K) (t K)
    rw [E_congr s t K (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self K))), h K (Nat.lt_succ_self K)]

theorem E_inc (s : Nat → Nat) (r : Nat) : (K : Nat) → r < K → E (upd s r (s r + 1)) K = mo r * E s K
  | 0, h => absurd h (Nat.not_lt_zero _)
  | K + 1, h => by
    show E (upd s r (s r + 1)) K * pw (mo K) (upd s r (s r + 1) K) = mo r * (E s K * pw (mo K) (s K))
    cases le_cases (Nat.le_of_lt_succ h) with
    | inl e =>
      subst e
      rw [E_congr _ s r (fun j hj => upd_ne s r _ j (fun z => Nat.lt_irrefl _ (z ▸ hj))), upd_eq]
      show E s r * (pw (mo r) (s r) * mo r) = _
      lib_nat
    | inr hl =>
      rw [E_inc s r K hl, upd_ne s r _ K (fun z => Nat.lt_irrefl _ (z ▸ hl))]
      lib_nat

theorem E_dec (s : Nat → Nat) (r v K : Nat) (hv : s r = v + 1) (h : r < K) :
    E s K = mo r * E (upd s r v) K := by
  rw [← E_inc (upd s r v) r K h]
  apply E_congr
  intro j _
  match Nat.decEq j r with
  | isTrue e => rw [e, upd_eq, upd_eq, hv]
  | isFalse ne => rw [upd_ne _ _ _ _ ne, upd_ne _ _ _ _ ne]

theorem E_ndvd (s : Nat → Nat) (r : Nat) (hz : s r = 0) : (K : Nat) → ¬ mo r ∣ E s K
  | 0, h => mo_ne_one r (dvd_one' h)
  | K + 1, h => by
    match Nat.decEq K r with
    | isTrue e =>
      subst e
      have h' : mo K ∣ E s K * pw (mo K) (s K) := h
      rw [hz] at h'
      exact E_ndvd s K hz K (by obtain ⟨c, hc⟩ := h'; exact ⟨c, by rw [← hc]; show E s K = E s K * 1; lib_nat⟩)
    | isFalse ne =>
      exact E_ndvd s r hz K (gauss (cop_pw (mo_cop (fun z => ne z.symm)) (s K)) h)

theorem E_dvd (s : Nat → Nat) (r v K : Nat) (hv : s r = v + 1) (h : r < K) : mo r ∣ E s K :=
  ⟨E (upd s r v) K, E_dec s r v K hv h⟩

/-! ## division with remainder -/

theorem div_ex (m' : Nat) : (x : Nat) → ∃ q j, x = (m' + 1) * q + j ∧ j < m' + 1
  | 0 => ⟨0, 0, rfl, Nat.succ_pos m'⟩
  | x + 1 => match div_ex m' x with
    | ⟨q, j, hx, hj⟩ => (le_cases (Nat.succ_le_of_lt hj)).elim
        (fun e => ⟨q + 1, 0, by rw [hx, Nat.add_assoc, show j + 1 = m' + 1 from e]; lib_nat, Nat.succ_pos m'⟩)
        (fun hl => ⟨q, j + 1, by rw [hx, Nat.add_assoc], hl⟩)

theorem uniq {m q q' j : Nat} (h : m * q + j = m * q') (hj : j < m) : j = 0 ∧ q = q' := by
  cases Nat.lt_or_ge q q' with
  | inl hlt =>
    obtain ⟨d, hd⟩ := le_dest hlt
    have e : m * q + j = m * q + (m * d + m) := h.trans (by rw [hd]; lib_nat)
    have e2 := add_cancel' _ e
    rw [e2] at hj
    exact absurd hj (Nat.not_lt_of_le (Nat.le_add_left m _))
  | inr hge =>
    obtain ⟨d, hd⟩ := le_dest hge
    have e : m * q' + (m * d + j) = m * q' + 0 := ((by rw [hd]; lib_nat : m * q' + (m * d + j) = m * q + j).trans h)
    have e2 := add_cancel' _ e
    cases j with
    | succ j => exact Nat.noConfusion e2
    | zero =>
      refine ⟨rfl, ?_⟩
      cases m with
      | zero => exact absurd hj (Nat.lt_irrefl 0)
      | succ m' =>
        cases d with
        | zero => rw [hd]; rfl
        | succ d => exact Nat.noConfusion (show (m' + 1) * d + m' + 1 = 0 by rw [← e2]; lib_nat)

end Mk

end Found

#print axioms Found.Mk.P_pos
#print axioms Found.Mk.dvd_P
#print axioms Found.Mk.dvd_succ_one
#print axioms Found.Mk.mo_cop
#print axioms Found.Mk.cop_pw
#print axioms Found.Mk.E_inc
#print axioms Found.Mk.E_dec
#print axioms Found.Mk.E_ndvd
#print axioms Found.Mk.E_dvd
#print axioms Found.Mk.div_ex
#print axioms Found.Mk.uniq
#print axioms Found.Mk.le_cases
#print axioms Found.Mk.add_cancel'
#print axioms Found.Mk.mo_two
#print axioms Found.Mk.mo_ne_one
#print axioms Found.Mk.cop_mul
#print axioms Found.Mk.E_congr
