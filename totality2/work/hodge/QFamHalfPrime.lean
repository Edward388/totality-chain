/-
  hodge/QFamHalfPrime.lean — T41 cycle 1015 (goal G667): the half-twisted orbit characters are indecomposable for
  prime k > 2q + 1. For even q = 2r, m = q k = h + h (h = r k), 0 < a < k with q a < h, the balanced character
  (QFamHalf.qfam_half)
    c = [a + i k (i < q)] ⊔ [V₁, V₂],   V₁ = h + q a,   V₂ = m − 2 q a
  has no split into two balanced parts (qfamhalf_indec). Same t = 1 padding argument as QFamPrime, with
  d = k − a: pads d (orbit), q d (V₁: V₁ + q d = (r + q) k), 2 q a (V₂: V₂ + 2 q a = q k). For a balanced part A with
  e₁ = #V₁, e₂ = #V₂, s = #orbit entries:
    e₂ = 0:  k ∣ 2 (s + e₁ q) d   ⇒ s + e₁ q = 0 (0 < s + e₁q ≤ 2q < k otherwise) ⇒ A = ∅;
    e₂ = 1:  k ∣ 2 w d with w = 2q − s − e₁ q ⇒ w = 0 ⇒ s = q, e₁ = 1 ⇒ B = ∅.
  The three values are distinct because k ∤ q − 1, k ∤ 2q + 1, k ∤ 3q. Computed first: q = 2, 4, 6, prime k < 40.

  Lean 4 core plus hodge/QFamPrime (gs, splits_gs, dvd_of_add, tsum_one, beq lemmas), hodge/QFamHalf.
-/
import hodge.QFamPrime
import hodge.QFamHalf

namespace QFamHalfPrime
open Indecomp Q4Conv PermSum LibGcd QFamPrime

section Fam
variable (r k a : Nat)

def V1 : Nat := r * k + (r + r) * a
def V2 : Nat := (r * k + r * k) - ((r + r) * a + (r + r) * a)
def ch : List Nat := gl (fun i => a + i * k) (r + r) ++ [V1 r k a, V2 r k a]

def is1 (x : Nat) : Nat := cond (Nat.beq x (V1 r k a)) 1 0
def is2 (x : Nat) : Nat := cond (Nat.beq x (V1 r k a)) 0 (cond (Nat.beq x (V2 r k a)) 1 0)
def isO (x : Nat) : Nat := cond (Nat.beq x (V1 r k a)) 0 (cond (Nat.beq x (V2 r k a)) 0 1)
def padH (x : Nat) : Nat :=
  cond (Nat.beq x (V1 r k a)) ((r + r) * (k - a)) (cond (Nat.beq x (V2 r k a)) (2 * ((r + r) * a)) (k - a))

theorem V2_add (hqa : (r + r) * a + (r + r) * a ≤ r * k + r * k) :
    V2 r k a + 2 * ((r + r) * a) = (r + r) * k := by
  show (r * k + r * k) - ((r + r) * a + (r + r) * a) + 2 * ((r + r) * a) = (r + r) * k
  have ⟨d, hd⟩ := LibGcd.le_dest hqa
  rw [hd, Nat.add_comm ((r + r) * a + (r + r) * a) d, ModHand.add_sub' d]
  have : d + 2 * ((r + r) * a) = (r + r) * a + (r + r) * a + d := by lib_nat
  rw [this, ← hd]; lib_nat

variable (hp : ∀ d, d ∣ k → d = 1 ∨ d = k) (hk : 2 * (r + r) + 1 < k) (hr : 1 ≤ r) (ha : 0 < a) (hak : a < k)
  (hqa : (r + r) * a < r * k)

theorem hqa_le (hqa : (r + r) * a < r * k) : (r + r) * a + (r + r) * a ≤ r * k + r * k :=
  Nat.add_le_add (Nat.le_of_lt hqa) (Nat.le_of_lt hqa)

theorem kd (hak : a < k) : ∃ d, k = a + d ∧ k - a = d ∧ 0 < d := by
  have ⟨d, hd⟩ := LibGcd.le_dest (Nat.le_of_lt hak)
  refine ⟨d, hd, by rw [hd, Nat.add_comm a d, ModHand.add_sub' d a], ?_⟩
  cases d with
  | zero => rw [Nat.add_zero] at hd; rw [hd] at hak; exact absurd hak (Nat.lt_irrefl a)
  | succ d => exact Nat.succ_pos d

theorem small_ndvd (x : Nat) (hx : 0 < x) (hxk : x < k) : ¬ k ∣ x := fun h => not_dvd_small hx hxk h

include hp hk hr ha hak in
theorem ne1 (i : Nat) (hi : i < r + r) : a + i * k ≠ V1 r k a := by
  intro e
  have e' : a + i * k = r * k + (r + r) * a := e
  -- q − 1 = r + r1 with r = r1 + 1
  cases r with
  | zero => exact absurd hr (Nat.lt_irrefl 0)
  | succ r1 =>
    cases Nat.lt_or_ge i (r1 + 1) with
    | inl hlt =>
      -- i k < (r1+1) k ≤ rhs − a
      have h1 : i * k < (r1 + 1) * k := Nat.mul_lt_mul_of_pos_right hlt (Nat.lt_trans ha hak)
      have h2 : a + i * k < a + (r1 + 1) * k := Nat.add_lt_add_left h1 a
      have h3 : a + (r1 + 1) * k ≤ (r1 + 1) * k + (r1 + 1 + (r1 + 1)) * a := by
        rw [Nat.add_comm a]
        exact Nat.add_le_add_left (by
          rw [show (r1 + 1 + (r1 + 1)) * a = a + (r1 + r1 + 1) * a by lib_nat]; exact Nat.le_add_right a _) _
      rw [e'] at h2; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h3)
    | inr hge =>
      have ⟨j, hj⟩ := LibGcd.le_dest hge
      rw [hj] at e'
      -- a + (r1+1+j) k = (r1+1) k + (2r1+2) a  ⇒  j k = (2 r1 + 1) a
      have e2 : (r1 + 1) * k + a + j * k = (r1 + 1) * k + a + (r1 + r1 + 1) * a := by
        calc (r1 + 1) * k + a + j * k = a + (r1 + 1 + j) * k := by lib_nat
          _ = (r1 + 1) * k + (r1 + 1 + (r1 + 1)) * a := e'
          _ = _ := by lib_nat
      have e3 := BalAppend.add_cancel _ _ _ e2
      have hd : k ∣ (r1 + r1 + 1) * a := ⟨j, by rw [← e3, Nat.mul_comm]⟩
      cases euclid_prime hp hd with
      | inl h =>
        have lt1 : r1 + r1 + 1 < 2 * (r1 + 1 + (r1 + 1)) + 1 := by
          rw [show 2 * (r1 + 1 + (r1 + 1)) + 1 = (r1 + r1 + 1) + ((r1 + r1 + 3) + 1) by lib_nat]
          exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
        exact small_ndvd k _ (Nat.succ_pos _) (Nat.lt_trans lt1 hk) h
      | inr h => exact small_ndvd k a ha hak h

include hp hk ha hak hqa in
theorem ne2 (i : Nat) (hi : i < r + r) : a + i * k ≠ V2 r k a := by
  intro e
  have h1 := V2_add r k a (hqa_le r k a hqa)
  rw [← e] at h1
  have ⟨j, hj⟩ := LibGcd.le_dest (Nat.succ_le_of_lt hi)
  have e2 : i * k + (2 * (r + r) + 1) * a = i * k + (1 + j) * k := by
    calc i * k + (2 * (r + r) + 1) * a = a + i * k + 2 * ((r + r) * a) := by lib_nat
      _ = (r + r) * k := h1
      _ = (i + 1 + j) * k := by rw [← hj]
      _ = _ := by lib_nat
  have e3 := BalAppend.add_cancel _ _ _ e2
  have hd : k ∣ (2 * (r + r) + 1) * a := ⟨1 + j, by rw [e3, Nat.mul_comm]⟩
  cases euclid_prime hp hd with
  | inl h => exact small_ndvd k _ (Nat.succ_pos _) hk h
  | inr h => exact small_ndvd k a ha hak h

include hp hk hr ha hak hqa in
theorem ne12 : V1 r k a ≠ V2 r k a := by
  intro e
  have h1 := V2_add r k a (hqa_le r k a hqa)
  rw [← e] at h1
  have e2 : r * k + 3 * ((r + r) * a) = r * k + r * k := by
    calc r * k + 3 * ((r + r) * a) = V1 r k a + 2 * ((r + r) * a) := by show _ = r * k + (r + r) * a + _; lib_nat
      _ = (r + r) * k := h1
      _ = _ := by lib_nat
  have e3 := BalAppend.add_cancel _ _ _ e2
  have hd : k ∣ 3 * ((r + r) * a) := ⟨r, by rw [e3, Nat.mul_comm]⟩
  have hq0 : 0 < r + r := Nat.lt_of_lt_of_le hr (Nat.le_add_right r r)
  have hqk : r + r < k := Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (show r + r + 1 ≤ 2 * (r + r) + 1 by rw [show 2 * (r + r) + 1 = (r + r + 1) + (r + r) by lib_nat]; exact Nat.le_add_right _ _)) hk
  cases euclid_prime hp hd with
  | inl h =>
    have h3le : 3 ≤ 2 * (r + r) + 1 := by
      have ⟨t, ht⟩ := LibGcd.le_dest hr
      rw [ht, show 2 * (1 + t + (1 + t)) + 1 = 3 + (4 * t + 2) by lib_nat]
      exact Nat.le_add_right _ _
    have h3 : 3 < k := Nat.lt_of_le_of_lt h3le hk
    exact small_ndvd k 3 (Nat.succ_pos 2) h3 h
  | inr h => cases euclid_prime hp h with
    | inl h' => exact small_ndvd k _ hq0 hqk h'
    | inr h' => exact small_ndvd k a ha hak h'

theorem mem_ch (x : Nat) (hx : x ∈ ch r k a) : (∃ i, i < r + r ∧ a + i * k = x) ∨ x = V1 r k a ∨ x = V2 r k a := by
  cases mem_app_inv x _ _ hx with
  | inl h => exact Or.inl (gl_mem _ (r + r) x h)
  | inr h => cases h with
    | head => exact Or.inr (Or.inl rfl)
    | tail _ h' => cases h' with
      | head => exact Or.inr (Or.inr rfl)
      | tail _ h'' => exact nomatch h''

include hp hk hr ha hak hqa in
theorem padH_dvd (x : Nat) (hx : x ∈ ch r k a) : k ∣ x + padH r k a x := by
  have ⟨d, hd, hkd, _⟩ := kd k a hak
  cases mem_ch r k a x hx with
  | inl h =>
    have ⟨i, hi, e⟩ := h
    have n1 : x ≠ V1 r k a := by rw [← e]; exact ne1 r k a hp hk hr ha hak i hi
    have n2 : x ≠ V2 r k a := by rw [← e]; exact ne2 r k a hp hk ha hak hqa i hi
    show k ∣ x + cond (Nat.beq x (V1 r k a)) _ (cond (Nat.beq x (V2 r k a)) _ (k - a))
    rw [beq_false n1, beq_false n2]
    show k ∣ x + (k - a)
    rw [hkd, ← e]
    exact ⟨i + 1, by rw [hd]; lib_nat⟩
  | inr h => cases h with
    | inl h1 =>
      show k ∣ x + cond (Nat.beq x (V1 r k a)) ((r + r) * (k - a)) _
      rw [h1, beq_self, hkd]
      exact ⟨r + (r + r), by show r * k + (r + r) * a + (r + r) * d = _; rw [hd]; lib_nat⟩
    | inr h2 =>
      show k ∣ x + cond (Nat.beq x (V1 r k a)) _ (cond (Nat.beq x (V2 r k a)) (2 * ((r + r) * a)) _)
      rw [h2, beq_false (fun e => ne12 r k a hp hk hr ha hak hqa e.symm), beq_self]
      show k ∣ V2 r k a + 2 * ((r + r) * a)
      rw [V2_add r k a (hqa_le r k a hqa)]
      exact ⟨r + r, Nat.mul_comm _ _⟩

include hp hk hr ha hak hqa in
theorem sum_padH_dvd : ∀ (A : List Nat), (∀ x, x ∈ A → x ∈ ch r k a) → k ∣ gs (fun x => x) A + gs (padH r k a) A
  | [], _ => ⟨0, rfl⟩
  | x :: A, h => by
    have h1 := padH_dvd r k a hp hk hr ha hak hqa x (h x (List.Mem.head _))
    have h2 := sum_padH_dvd A (fun y hy => h y (List.Mem.tail _ hy))
    have e : gs (fun x => x) (x :: A) + gs (padH r k a) (x :: A)
        = (x + padH r k a x) + (gs (fun x => x) A + gs (padH r k a) A) := by
      show x + gs (fun x => x) A + (padH r k a x + gs (padH r k a) A) = _; lib_nat
    rw [e]; exact dvd_add' h1 h2

theorem padH_split : ∀ (A : List Nat),
    gs (padH r k a) A = gs (is1 r k a) A * ((r + r) * (k - a)) + gs (is2 r k a) A * (2 * ((r + r) * a))
      + gs (isO r k a) A * (k - a)
  | [] => by show 0 = 0 * _ + 0 * _ + 0 * _; lib_nat
  | x :: A => by
    show padH r k a x + gs (padH r k a) A = (is1 r k a x + gs (is1 r k a) A) * ((r + r) * (k - a))
      + (is2 r k a x + gs (is2 r k a) A) * (2 * ((r + r) * a)) + (isO r k a x + gs (isO r k a) A) * (k - a)
    rw [padH_split A]
    show cond (Nat.beq x (V1 r k a)) _ (cond (Nat.beq x (V2 r k a)) _ _) + _
      = (cond (Nat.beq x (V1 r k a)) 1 0 + _) * _ + (cond (Nat.beq x (V1 r k a)) 0 (cond (Nat.beq x (V2 r k a)) 1 0) + _) * _
        + (cond (Nat.beq x (V1 r k a)) 0 (cond (Nat.beq x (V2 r k a)) 0 1) + _) * _
    cases Nat.beq x (V1 r k a) with
    | true => show (r + r) * (k - a) + _ = (1 + _) * _ + (0 + _) * _ + (0 + _) * _; lib_nat
    | false =>
      cases Nat.beq x (V2 r k a) with
      | true => show 2 * ((r + r) * a) + _ = (0 + _) * _ + (1 + _) * _ + (0 + _) * _; lib_nat
      | false => show k - a + _ = (0 + _) * _ + (0 + _) * _ + (1 + _) * _; lib_nat

theorem len3 : ∀ (A : List Nat), gs (is1 r k a) A + gs (is2 r k a) A + gs (isO r k a) A = A.length
  | [] => rfl
  | x :: A => by
    show is1 r k a x + gs (is1 r k a) A + (is2 r k a x + gs (is2 r k a) A) + (isO r k a x + gs (isO r k a) A) = A.length + 1
    rw [← len3 A]
    show cond (Nat.beq x (V1 r k a)) 1 0 + _ + (cond (Nat.beq x (V1 r k a)) 0 (cond (Nat.beq x (V2 r k a)) 1 0) + _)
      + (cond (Nat.beq x (V1 r k a)) 0 (cond (Nat.beq x (V2 r k a)) 0 1) + _) = _
    cases Nat.beq x (V1 r k a) with
    | true => show 1 + _ + (0 + _) + (0 + _) = _; lib_nat
    | false =>
      cases Nat.beq x (V2 r k a) with
      | true => show 0 + _ + (1 + _) + (0 + _) = _; lib_nat
      | false => show 0 + _ + (0 + _) + (1 + _) = _; lib_nat

include hp hk hr ha hak hqa in
theorem counts_ch : gs (is1 r k a) (ch r k a) = 1 ∧ gs (is2 r k a) (ch r k a) = 1 := by
  have orb0 : ∀ n, n ≤ r + r → gs (is1 r k a) (gl (fun i => a + i * k) n) = 0 ∧ gs (is2 r k a) (gl (fun i => a + i * k) n) = 0 := by
    intro n
    induction n with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn
      have ⟨i1, i2⟩ := ih (Nat.le_of_succ_le hn)
      have b1 := beq_false (ne1 r k a hp hk hr ha hak n hn)
      have b2 := beq_false (ne2 r k a hp hk ha hak hqa n hn)
      constructor
      · show cond (Nat.beq (a + n * k) (V1 r k a)) 1 0 + gs (is1 r k a) (gl (fun i => a + i * k) n) = 0
        rw [b1, i1]; rfl
      · show cond (Nat.beq (a + n * k) (V1 r k a)) 0 (cond (Nat.beq (a + n * k) (V2 r k a)) 1 0)
          + gs (is2 r k a) (gl (fun i => a + i * k) n) = 0
        rw [b1, b2, i2]; rfl
  have ⟨o1, o2⟩ := orb0 (r + r) (Nat.le_refl _)
  have n12 := beq_false (fun e => ne12 r k a hp hk hr ha hak hqa e.symm)
  constructor
  · show gs (is1 r k a) (gl (fun i => a + i * k) (r + r) ++ [V1 r k a, V2 r k a]) = 1
    rw [gs_app, o1]
    show 0 + (cond (Nat.beq (V1 r k a) (V1 r k a)) 1 0 + (cond (Nat.beq (V2 r k a) (V1 r k a)) 1 0 + 0)) = 1
    rw [beq_self, n12]; rfl
  · show gs (is2 r k a) (gl (fun i => a + i * k) (r + r) ++ [V1 r k a, V2 r k a]) = 1
    rw [gs_app, o2]
    show 0 + (cond (Nat.beq (V1 r k a) (V1 r k a)) 0 (cond (Nat.beq (V1 r k a) (V2 r k a)) 1 0)
      + (cond (Nat.beq (V2 r k a) (V1 r k a)) 0 (cond (Nat.beq (V2 r k a) (V2 r k a)) 1 0) + 0)) = 1
    rw [beq_self, n12, beq_self]; rfl

include hr ha hak hqa in
theorem memH_lt (x : Nat) (hx : x ∈ ch r k a) : x < (r + r) * k := by
  cases mem_ch r k a x hx with
  | inl h =>
    have ⟨i, hi, e⟩ := h
    rw [← e]
    have h1 : a + i * k < (i + 1) * k := by rw [Nat.succ_mul, Nat.add_comm (i * k) k]; exact Nat.add_lt_add_right hak _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi))
  | inr h => cases h with
    | inl h1 =>
      rw [h1]; show r * k + (r + r) * a < (r + r) * k
      rw [show (r + r) * k = r * k + r * k by lib_nat]
      exact Nat.add_lt_add_left hqa _
    | inr h2 =>
      rw [h2]
      have e := V2_add r k a (hqa_le r k a hqa)
      have hpos : 0 < 2 * ((r + r) * a) :=
        Nat.mul_pos (Nat.succ_pos 1) (Nat.mul_pos (Nat.lt_of_lt_of_le hr (Nat.le_add_right r r)) ha)
      rw [← e]; exact Nat.lt_add_of_pos_right hpos

theorem len_app2 (x y : Nat) : ∀ (l : List Nat), (l ++ [x, y]).length = l.length + 2
  | [] => rfl
  | _ :: l => by show (l ++ [x, y]).length + 1 = l.length + 1 + 2; rw [len_app2 x y l]

include hp hk hr ha hak hqa in
/-- G667: the half-twisted orbit character is indecomposable for prime k > 2q + 1 (q = 2r even) -/
theorem qfamhalf_indec : indec ((r + r) * k) (ch r k a) = true := by
  have hq2 : 2 ≤ r + r := Nat.add_le_add hr hr
  have h2q : (r + r) + (r + r) < k := Nat.lt_of_lt_of_le
    (show (r + r) + (r + r) < 2 * (r + r) + 1 by rw [show 2 * (r + r) + 1 = ((r + r) + (r + r)) + 1 by lib_nat]; exact Nat.lt_succ_self _)
    (Nat.le_of_lt hk)
  have ⟨d, hd, hkd, dpos⟩ := kd k a hak
  have dlt : d < k := by rw [hd]; exact Nat.lt_add_of_pos_left ha
  have hk2 : ¬ k ∣ 2 := small_ndvd k 2 (Nat.succ_pos 1) (Nat.lt_of_le_of_lt hq2 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2q))
  cases hind : indec ((r + r) * k) (ch r k a) with
  | true => rfl
  | false =>
    exfalso
    cases all_false _ (splits (ch r k a)) hind with
    | intro sp hsp =>
      have hpr := splits_props (ch r k a) sp.1 sp.2 hsp.1
      have hf : (sp.1.isEmpty || sp.2.isEmpty || !(bal ((r + r) * k) sp.1 && bal ((r + r) * k) sp.2)) = false := hsp.2
      cases h1 : sp.1.isEmpty with
      | true => rw [h1] at hf; exact nomatch hf
      | false => cases h2 : sp.2.isEmpty with
        | true => rw [h1, h2] at hf; exact nomatch hf
        | false => cases hA : bal ((r + r) * k) sp.1 with
          | false => rw [h1, h2, hA] at hf; exact nomatch hf
          | true =>
            have hk3 : 2 ≤ (r + r) * k := Nat.le_trans hq2 (by
              have := Nat.mul_le_mul_left (r + r) (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le a) hak)); rw [Nat.mul_one] at this; exact this)
            have ⟨n, hn⟩ := LibGcd.le_dest hk3
            have hA' : bal (n + 2) sp.1 = true := by rw [Nat.add_comm n 2, ← hn]; exact hA
            have g1 := APPairIrrGen.units_one n
              (fun t => Nat.beq (tsum (n + 2) t sp.1 + tsum (n + 2) t sp.1) (sp.1.length * (n + 2))) hA'
            have eq1 := Nat.eq_of_beq_eq_true g1
            rw [show n + 2 = (r + r) * k by rw [hn, Nat.add_comm]] at eq1
            rw [tsum_one ((r + r) * k) sp.1 (fun x hx => memH_lt r k a hr ha hak hqa x (hpr.2.1 x hx))] at eq1
            have d1 := sum_padH_dvd r k a hp hk hr ha hak hqa sp.1 hpr.2.1
            have d2 := dvd_add' d1 d1
            rw [show gs (fun x => x) sp.1 + gs (padH r k a) sp.1 + (gs (fun x => x) sp.1 + gs (padH r k a) sp.1)
              = (gs (fun x => x) sp.1 + gs (fun x => x) sp.1) + (gs (padH r k a) sp.1 + gs (padH r k a) sp.1) by lib_nat] at d2
            have d3 : k ∣ gs (fun x => x) sp.1 + gs (fun x => x) sp.1 := ⟨sp.1.length * (r + r), by rw [eq1]; lib_nat⟩
            have d4 := dvd_of_add k _ _ (by rw [Nat.add_comm] at d2; exact d2) d3
            rw [padH_split r k a sp.1, hkd] at d4
            have ⟨c1, c2⟩ := counts_ch r k a hp hk hr ha hak hqa
            have s1 := splits_gs (is1 r k a) (ch r k a) sp.1 sp.2 hsp.1
            have s2 := splits_gs (is2 r k a) (ch r k a) sp.1 sp.2 hsp.1
            rw [c1] at s1; rw [c2] at s2
            have hl3 := len3 r k a sp.1
            have hlc : (ch r k a).length = (r + r) + 2 := by
              show (gl (fun i => a + i * k) (r + r) ++ [V1 r k a, V2 r k a]).length = _
              rw [len_app2, gl_len]
            have hAB := hpr.1
            rw [hlc] at hAB
            have hBpos : 1 ≤ sp.2.length := by
              cases hB0 : sp.2 with
              | nil => rw [hB0] at h2; exact nomatch h2
              | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
            have hApos : 1 ≤ sp.1.length := by
              cases hA0 : sp.1 with
              | nil => rw [hA0] at h1; exact nomatch h1
              | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
            have hAq : sp.1.length ≤ (r + r) + 1 := by
              have : sp.1.length + 1 ≤ sp.1.length + sp.2.length := Nat.add_le_add_left hBpos _
              rw [hAB] at this; exact Nat.le_of_succ_le_succ this
            generalize gs (is1 r k a) sp.1 = e1 at s1 hl3 d4
            generalize gs (is2 r k a) sp.1 = e2 at s2 hl3 d4
            generalize gs (isO r k a) sp.1 = s at hl3 d4
            generalize r + r = q at hq2 h2q hk2 hAq hAB d4 hk3 d3 eq1 ⊢
            have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq2
            have hqk : q < k := Nat.lt_of_le_of_lt (Nat.le_add_right q q) h2q
            -- e1, e2 ∈ {0, 1}
            have b1 : e1 ≤ 1 := by rw [← s1]; exact Nat.le_add_right _ _
            have b2 : e2 ≤ 1 := by rw [← s2]; exact Nat.le_add_right _ _
            cases e2 with
            | succ e2' =>
              cases e2' with
              | succ _ => exact absurd b2 (Nat.not_succ_le_self 1 |> fun h => by
                  intro hh; exact h (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hh))
              | zero =>
                -- e2 = 1
                cases e1 with
                | succ e1' =>
                  cases e1' with
                  | succ _ => exact absurd b1 (by intro hh; exact Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hh))
                  | zero =>
                    -- e1 = 1, e2 = 1: s + 1 ≤ q
                    have hs : s + 1 ≤ q := by
                      have : 0 + 1 + (0 + 1) + s ≤ q + 1 := by rw [hl3]; exact hAq
                      rw [show 0 + 1 + (0 + 1) + s = (s + 1) + 1 by lib_nat] at this
                      exact Nat.le_of_succ_le_succ this
                    have ⟨t, ht⟩ := LibGcd.le_dest hs
                    have e6 : (0 + 1) * (q * d) + (0 + 1) * (2 * (q * a)) + s * d
                        + ((0 + 1) * (q * d) + (0 + 1) * (2 * (q * a)) + s * d) + 2 * ((1 + t) * d) = (4 * q) * k := by
                      rw [hd, ht]; lib_nat
                    have d5 : k ∣ ((0 + 1) * (q * d) + (0 + 1) * (2 * (q * a)) + s * d
                        + ((0 + 1) * (q * d) + (0 + 1) * (2 * (q * a)) + s * d)) + 2 * ((1 + t) * d) := by
                      rw [e6]; exact ⟨4 * q, Nat.mul_comm _ _⟩
                    have d6 := dvd_of_add k _ _ (by rw [Nat.add_comm] at d5; exact d5) d4
                    cases euclid_prime hp d6 with
                    | inl h => exact hk2 h
                    | inr h => cases euclid_prime hp h with
                      | inl h' =>
                        have : 1 + t ≤ q := by rw [ht, show s + 1 + t = (1 + t) + s by lib_nat]; exact Nat.le_add_right _ _
                        exact small_ndvd k _ (by rw [Nat.add_comm]; exact Nat.succ_pos t) (Nat.lt_of_le_of_lt this hqk) h'
                      | inr h' => exact small_ndvd k d dpos dlt h'
                | zero =>
                  -- e1 = 0, e2 = 1: s ≤ q
                  have hs : s ≤ q := by
                    have : 0 + (0 + 1) + s ≤ q + 1 := by rw [hl3]; exact hAq
                    rw [show 0 + (0 + 1) + s = s + 1 by lib_nat] at this
                    exact Nat.le_of_succ_le_succ this
                  have ⟨t, ht⟩ := LibGcd.le_dest hs
                  have e6 : 0 * (q * d) + (0 + 1) * (2 * (q * a)) + s * d
                      + (0 * (q * d) + (0 + 1) * (2 * (q * a)) + s * d) + 2 * ((q + t) * d) = (4 * q) * k := by
                    rw [hd, ht]; lib_nat
                  have d5 : k ∣ (0 * (q * d) + (0 + 1) * (2 * (q * a)) + s * d
                      + (0 * (q * d) + (0 + 1) * (2 * (q * a)) + s * d)) + 2 * ((q + t) * d) := by
                    rw [e6]; exact ⟨4 * q, Nat.mul_comm _ _⟩
                  have d6 := dvd_of_add k _ _ (by rw [Nat.add_comm] at d5; exact d5) d4
                  cases euclid_prime hp d6 with
                  | inl h => exact hk2 h
                  | inr h => cases euclid_prime hp h with
                    | inl h' =>
                      have tq : t ≤ q := by rw [ht]; exact Nat.le_add_left t s
                      have : q + t ≤ q + q := Nat.add_le_add_left tq q
                      exact small_ndvd k _ (Nat.lt_of_lt_of_le hq0 (Nat.le_add_right q t)) (Nat.lt_of_le_of_lt this h2q) h'
                    | inr h' => exact small_ndvd k d dpos dlt h'
            | zero =>
              -- e2 = 0
              cases e1 with
              | succ e1' =>
                cases e1' with
                | succ _ => exact absurd b1 (by intro hh; exact Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hh))
                | zero =>
                  -- k ∣ 2 (q + s) d with s ≤ q
                  have hs : s ≤ q := by
                    have : 0 + 1 + 0 + s ≤ q + 1 := by rw [hl3]; exact hAq
                    rw [show 0 + 1 + 0 + s = s + 1 by lib_nat] at this
                    exact Nat.le_of_succ_le_succ this
                  rw [show (0 + 1) * (q * d) + 0 * (2 * (q * a)) + s * d + ((0 + 1) * (q * d) + 0 * (2 * (q * a)) + s * d)
                    = 2 * ((q + s) * d) by lib_nat] at d4
                  cases euclid_prime hp d4 with
                  | inl h => exact hk2 h
                  | inr h => cases euclid_prime hp h with
                    | inl h' =>
                      exact small_ndvd k _ (Nat.lt_of_lt_of_le hq0 (Nat.le_add_right q s))
                        (Nat.lt_of_le_of_lt (Nat.add_le_add_left hs q) h2q) h'
                    | inr h' => exact small_ndvd k d dpos dlt h'
              | zero =>
                -- e1 = e2 = 0: k ∣ 2 s d, 0 < s = |A| ≤ q + 1 < k
                have hsA : s = sp.1.length := by rw [← hl3]; lib_nat
                rw [show 0 * (q * d) + 0 * (2 * (q * a)) + s * d + (0 * (q * d) + 0 * (2 * (q * a)) + s * d)
                  = 2 * (s * d) by lib_nat] at d4
                cases euclid_prime hp d4 with
                | inl h => exact hk2 h
                | inr h => cases euclid_prime hp h with
                  | inl h' =>
                    rw [hsA] at h'
                    exact small_ndvd k _ (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hApos)
                      (Nat.lt_of_le_of_lt hAq (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_of_lt hq0) q) h2q)) h'
                  | inr h' => exact small_ndvd k d dpos dlt h'

end Fam

end QFamHalfPrime

#print axioms QFamHalfPrime.V2_add
#print axioms QFamHalfPrime.ne1
#print axioms QFamHalfPrime.ne2
#print axioms QFamHalfPrime.ne12
#print axioms QFamHalfPrime.padH_dvd
#print axioms QFamHalfPrime.sum_padH_dvd
#print axioms QFamHalfPrime.padH_split
#print axioms QFamHalfPrime.len3
#print axioms QFamHalfPrime.counts_ch
#print axioms QFamHalfPrime.memH_lt
#print axioms QFamHalfPrime.qfamhalf_indec
