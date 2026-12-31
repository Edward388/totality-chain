/-
  lib/PockMulti.lean — T46 shared library, cycle 687 (G531): Pocklington test (several primes).

    Fp l          Π q^{e+1}  (l = [(q, e, R), …])
    Fresh, Dist   the q's are distinct (recursive Prop)
    AllOk N' a l  for each (q, e, R): q prime, N' = q^{e+1}R, a^{q^eR} − 1 invertible (ℤ/(N'+1))
    pock_multi    a^{N'} = 1, AllOk, Dist, Fp² > N' + 1 ⇒ the only divisors of N' + 1 are 1 and itself
  Lean 4 core only, no axioms.
-/
import lib.PockTest

namespace LibPockMulti
open DetChain LibRing LibMod LibLLMod LibProth

def Fp : List (Nat × Nat × Nat) → Nat
  | [] => 1
  | t :: l => t.1 ^ (t.2.1 + 1) * Fp l

def Fresh (q : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | t :: l => t.1 ≠ q ∧ Fresh q l

def Dist : List (Nat × Nat × Nat) → Prop
  | [] => True
  | t :: l => Fresh t.1 l ∧ Dist l

def AllOk (N' a : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | t :: l => LibPrimePow.Prime t.1 ∧ N' = t.1 ^ (t.2.1 + 1) * t.2.2 ∧
      (∃ v, (znR N').mul (sub (znR N') (pw (znR N') (mk N' a) (t.1 ^ t.2.1 * t.2.2)) (znR N').one) v = (znR N').one) ∧ AllOk N' a l

/-- If a prime q divides x^k then it divides x. -/
theorem dvd_of_dvd_pow {q x : Nat} (hq : LibPrimePow.Prime q) : ∀ k, q ∣ x ^ k → q ∣ x
  | 0, h => by
    exfalso; obtain ⟨c, hc⟩ := h
    have := LibLLMain.le_of_wit hc Nat.zero_lt_one
    exact Nat.not_succ_le_self 1 (Nat.le_trans hq.1 this)
  | k + 1, h => by
    cases LibVal.euclid hq h with
    | inl h' => exact dvd_of_dvd_pow hq k h'
    | inr h' => exact h'

theorem dvd_tr {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  exact ⟨x * y, by rw [hy, hx]; lib_nat⟩

/-- Coprime to the product of the other primes. -/
theorem not_dvd_Fp (q : Nat) (hq : LibPrimePow.Prime q) : ∀ l, Fresh q l → (∀ t, t ∈ l → LibPrimePow.Prime t.1) → ¬ q ∣ Fp l
  | [], _, _, h => by
    obtain ⟨c, hc⟩ := h
    have := LibLLMain.le_of_wit hc Nat.zero_lt_one
    exact Nat.not_succ_le_self 1 (Nat.le_trans hq.1 this)
  | t :: l, ⟨hne, hf⟩, hp, h => by
    cases LibVal.euclid hq h with
    | inl h' =>
      have h2 := dvd_of_dvd_pow hq _ h'
      cases (hp t (List.Mem.head _)).2 q h2 with
      | inl e1 => rw [e1] at hq; exact Nat.lt_irrefl 1 hq.1
      | inr e2 => exact hne e2.symm
    | inr h' => exact not_dvd_Fp q hq l hf (fun s hs => hp s (List.Mem.tail _ hs)) h'

theorem cop_Fp (q e : Nat) (hq : LibPrimePow.Prime q) (l : List (Nat × Nat × Nat)) (hf : Fresh q l)
    (hp : ∀ t, t ∈ l → LibPrimePow.Prime t.1) : ∀ d, d ∣ q ^ (e + 1) → d ∣ Fp l → d = 1 := by
  intro d h1 h2
  obtain ⟨j, _, hj⟩ := LibMobiusPow.dvd_prime_pow hq (e + 1) d h1
  cases j with
  | zero => exact hj
  | succ j =>
    exfalso
    apply not_dvd_Fp q hq l hf hp
    exact dvd_tr ⟨q ^ j, by rw [hj]; show q ^ j * q = q * q ^ j; exact Nat.mul_comm _ _⟩ h2

theorem all_prime (N' a : Nat) : ∀ l, AllOk N' a l → ∀ t, t ∈ l → LibPrimePow.Prime t.1
  | [], _, _, h => nomatch h
  | _ :: l, ⟨hp, _, _, ho⟩, t, h => by
    cases h with
    | head => exact hp
    | tail _ h' => exact all_prime N' a l ho t h'

/-- If each prime power divides p − 1, so does their product. -/
theorem Fp_dvd (P : Nat) (N' a : Nat) : ∀ l, AllOk N' a l → Dist l →
    (∀ t, t ∈ l → t.1 ^ (t.2.1 + 1) ∣ P) → Fp l ∣ P
  | [], _, _, _ => ⟨P, (Nat.one_mul P).symm⟩
  | t :: l, ho, ⟨hf, hd⟩, hall => by
    show t.1 ^ (t.2.1 + 1) * Fp l ∣ P
    exact LibGcd.coprime_mul_dvd (cop_Fp t.1 t.2.1 ho.1 l hf (all_prime N' a l ho.2.2.2))
      (hall t (List.Mem.head _)) (Fp_dvd P N' a l ho.2.2.2 hd (fun s hs => hall s (List.Mem.tail _ hs)))

/-- **Pocklington (several primes).** -/
theorem pock_multi (N' a : Nat) (l : List (Nat × Nat × Nat)) (ho : AllOk N' a l) (hd : Dist l)
    (hF : N' + 1 < Fp l * Fp l) (h1 : pw (znR N') (mk N' a) N' = (znR N').one) :
    ∀ d, d ∣ N' + 1 → d = 1 ∨ d = N' + 1 := by
  intro d ⟨e', he⟩
  cases Nat.decEq d 1 with
  | isTrue h => exact Or.inl h
  | isFalse hd1 =>
  cases Nat.decEq d (N' + 1) with
  | isTrue h => exact Or.inr h
  | isFalse hdN =>
  exfalso
  obtain ⟨p, f, ⟨hp1, hpp⟩, hpf, hpp2⟩ := LibLLMain.small_factor (N' + 1) d e' he hd1 hdN (Nat.succ_pos N')
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by cases p with | zero => exact absurd hp1 (by decide) | succ p => rfl⟩
  have hp' : 1 ≤ p' := Nat.le_of_succ_le_succ hp1
  have hd' : ∃ c, N' + 1 = (p' + 1) * c := ⟨f, hpf⟩
  let y := phi N' p' (mk N' a)
  have hy1 : pw (znR p') y N' = (znR p').one := by
    show pw (znR p') (phi N' p' (mk N' a)) N' = _
    rw [← phi_pw N' p' hd', h1, phi_one N' p' hd']
  -- for each (q, e, R), q^{e+1} ∣ p'
  have step : ∀ t, t ∈ l → t.1 ^ (t.2.1 + 1) ∣ p' := by
    intro t ht
    have hot : ∀ l, AllOk N' a l → t ∈ l → LibPrimePow.Prime t.1 ∧ N' = t.1 ^ (t.2.1 + 1) * t.2.2 ∧
        (∃ v, (znR N').mul (sub (znR N') (pw (znR N') (mk N' a) (t.1 ^ t.2.1 * t.2.2)) (znR N').one) v = (znR N').one) := by
      intro l; induction l with
      | nil => intro _ h; exact nomatch h
      | cons s l ih =>
        intro ho' h
        cases h with
        | head => exact ⟨ho'.1, ho'.2.1, ho'.2.2.1⟩
        | tail _ h' => exact ih ho'.2.2.2 h'
    obtain ⟨hq, hN, v, hv⟩ := hot l ho ht
    have hyv : (znR p').mul (sub (znR p') (pw (znR p') y (t.1 ^ t.2.1 * t.2.2)) (znR p').one) (phi N' p' v) = (znR p').one := by
      show (znR p').mul ((znR p').add (pw (znR p') (phi N' p' (mk N' a)) (t.1 ^ t.2.1 * t.2.2)) ((znR p').neg (znR p').one)) (phi N' p' v) = _
      rw [← phi_pw N' p' hd', ← phi_one N' p' hd', ← phi_neg N' p' hd', ← phi_add N' p' hd', ← phi_mul N' p' hd']
      show phi N' p' ((znR N').mul (sub (znR N') (pw (znR N') (mk N' a) (t.1 ^ t.2.1 * t.2.2)) (znR N').one) v) = _
      rw [hv, phi_one N' p' hd']
    have hy2 : pw (znR p') y (t.1 ^ t.2.1 * t.2.2) ≠ (znR p').one := by
      intro h
      rw [h] at hyv
      apply LibPockTest.one_ne_zero p' hp'
      rw [← hyv]; generalize phi N' p' v = w; lib_ring
    have hN0 : 0 < N' := by
      cases Nat.lt_or_ge 0 N' with
      | inl h => exact h
      | inr h =>
        exfalso; apply hy2
        have hz : N' = 0 := Nat.le_antisymm h (Nat.zero_le _)
        have hR : t.2.2 = 0 := by
          cases hr : t.2.2 with
          | zero => rfl
          | succ r =>
            exfalso
            rw [hz, hr] at hN
            have hqpos : 0 < t.1 ^ (t.2.1 + 1) := by
              have : ∀ n, 0 < t.1 ^ n := fun n => by
                induction n with
                | zero => exact Nat.succ_pos 0
                | succ n ih => exact Nat.lt_of_lt_of_le ih (by show t.1 ^ n ≤ t.1 ^ n * t.1; exact Nat.le_mul_of_pos_right _ (Nat.lt_trans Nat.zero_lt_one hq.1))
              exact this _
            have := Nat.lt_of_lt_of_le hqpos (Nat.le_mul_of_pos_right (t.1 ^ (t.2.1 + 1)) (Nat.succ_pos r))
            rw [← hN] at this; exact Nat.lt_irrefl 0 this
        rw [hR, Nat.mul_zero]; rfl
    have hy0 : y ≠ (znR p').zero := by
      intro h0
      obtain ⟨s, hs⟩ := LibNatSub.le_ex hN0
      rw [h0, hs, Nat.add_comm] at hy1
      apply LibPockTest.one_ne_zero p' hp'
      rw [← hy1]; show (znR p').mul (pw (znR p') (znR p').zero s) (znR p').zero = (znR p').zero; lib_ring
    have hfer := LibFermat.fermat_unit p' hpp y hy0
    have h1' : pw (znR p') y (t.1 ^ (t.2.1 + 1) * t.2.2) = (znR p').one := by rw [← hN]; exact hy1
    obtain ⟨c, hc⟩ := LibPockCore.pock_core (znR p') t.1 t.2.1 t.2.2 p' hq y h1' hy2 hfer hp'
    exact ⟨c, hc⟩
  have hF' : Fp l ∣ p' := Fp_dvd p' N' a l ho hd step
  obtain ⟨c, hc⟩ := hF'
  have hFp : Fp l ≤ p' := LibLLMain.le_of_wit hc hp'
  have hle : Fp l * Fp l ≤ (p' + 1) * (p' + 1) :=
    Nat.mul_le_mul (Nat.le_trans hFp (Nat.le_succ p')) (Nat.le_trans hFp (Nat.le_succ p'))
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hpp2 hF) hle)

end LibPockMulti

#print axioms LibPockMulti.Fp_dvd
#print axioms LibPockMulti.pock_multi

#print axioms LibPockMulti.dvd_of_dvd_pow
#print axioms LibPockMulti.dvd_tr
#print axioms LibPockMulti.not_dvd_Fp
#print axioms LibPockMulti.cop_Fp
#print axioms LibPockMulti.all_prime
