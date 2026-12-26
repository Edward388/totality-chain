/-
  lib/acc/AccDavBound.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 147 (D2 and the prefix-sum
  bound of OPEN_LEMMAS "Davenport"): for every modulus m > 0, if the AND of k MOD_m gates — gate j accepts when the
  number of false variables in its set S j is divisible by m — computes AND_n, then n < m^k (dav_bound), i.e.
  k ≥ log_m (n+1). The residue vector of the prefix counts is coded by m-ary digits (code, code_lt, code_inj, via
  LibMod.div_unique); AccPhpEq.php_eq gives two prefixes with the same code; the block between them is a nonempty set
  of false variables accepted by every gate while AND_n is false. This is the weak general form of D(Z_m^k) ≤ m^k.
    cntN, code, add_cancel, code_lt, code_inj, md_cancel, xb, andN_at, cnt_lo, cnt_mid, cnt_hi, dav_bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPhpEq
import lib.ModN

namespace LibAccDavBound
open LibMod LibAccModOr

/-- number of false variables i < u with S i. -/
def cntN (S x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | u + 1 => cntN S x u + (match S u && !x u with | true => 1 | false => 0)

/-- m-ary code of the residues of r 0, …, r (k−1). -/
def code (m : Nat) (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => md m (r k) + m * code m r k

theorem add_cancel : ∀ a b c : Nat, a + b = a + c → b = c
  | 0, b, c, h => by
    have e1 : 0 + b = b := Nat.zero_add b
    have e2 : 0 + c = c := Nat.zero_add c
    rw [e1, e2] at h
    exact h
  | a + 1, b, c, h => by
    have e1 : a + 1 + b = (a + b) + 1 := Nat.succ_add a b
    have e2 : a + 1 + c = (a + c) + 1 := Nat.succ_add a c
    rw [e1, e2] at h
    exact add_cancel a b c (Nat.succ.inj h)

theorem code_lt (m : Nat) (hm : 0 < m) (r : Nat → Nat) : ∀ k, code m r k + 1 ≤ m ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    show md m (r k) + m * code m r k + 1 ≤ m ^ k * m
    have h1 : md m (r k) + 1 ≤ m := md_lt hm (r k)
    have h2 := code_lt m hm r k
    have e : md m (r k) + m * code m r k + 1 = (md m (r k) + 1) + m * code m r k := by
      generalize md m (r k) = a
      generalize m * code m r k = b
      lib_nat
    rw [e]
    have h3 : (md m (r k) + 1) + m * code m r k ≤ m + m * code m r k := Nat.add_le_add_right h1 _
    have e2 : m + m * code m r k = m * (code m r k + 1) := by
      generalize code m r k = c
      lib_nat
    rw [e2] at h3
    exact Nat.le_trans h3 (Nat.le_trans (Nat.mul_le_mul_left m h2) (Nat.le_of_eq (Nat.mul_comm m (m ^ k))))

theorem code_inj (m : Nat) (hm : 0 < m) (a b : Nat → Nat) : ∀ k, code m a k = code m b k →
    ∀ j, j < k → md m (a j) = md m (b j)
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, h, j, hj => by
    have h' : m * code m a k + md m (a k) = m * code m b k + md m (b k) := by
      have e1 : m * code m a k + md m (a k) = md m (a k) + m * code m a k := Nat.add_comm _ _
      have e2 : m * code m b k + md m (b k) = md m (b k) + m * code m b k := Nat.add_comm _ _
      rw [e1, e2]
      exact h
    have du := div_unique (code m a k) (code m b k) (md m (a k)) (md m (b k)) (md_lt hm _) (md_lt hm _) h'
    match Nat.lt_or_ge j k with
    | Or.inl hl => exact code_inj m hm a b k du.1 j hl
    | Or.inr hg =>
      have ej : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [ej]
      exact du.2

/-- if a and a + C have the same residue, m divides C. -/
theorem md_cancel (m : Nat) (hm : 0 < m) (a C : Nat) (h : md m (a + C) = md m a) : m ∣ C := by
  apply dvd_of_md_zero
  have e0 : md m (md m a + md m C) = md m a := by
    rw [← md_add hm a C]
    exact h
  have s := spec m (md m a + md m C)
  generalize dv m (md m a + md m C) = D at s
  rw [e0] at s
  have e2 : md m C = m * D := add_cancel (md m a) _ _ (s.trans (Nat.add_comm _ _))
  match D, e2 with
  | 0, e2 =>
    rw [e2]
    exact Nat.mul_zero m
  | q + 1, e2 =>
    have hlt := md_lt hm C
    rw [e2] at hlt
    have hle : m ≤ m * (q + 1) := Nat.le_trans (Nat.le_add_left m (m * q)) (Nat.le_of_eq (Nat.mul_succ m q).symm)
    exact absurd (Nat.lt_of_le_of_lt hle hlt) (Nat.lt_irrefl m)

/-- the input false exactly on [s, t). -/
def xb (s t : Nat) : Nat → Bool := fun i => !(Nat.ble s i && Nat.blt i t)

theorem andN_at (x : Nat → Bool) : ∀ n, andN x n = true → ∀ i, i < n → x i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : (x n && andN x n) = true := h
    match hx : x n, hn : andN x n with
    | true, true =>
      match Nat.lt_or_ge i n with
      | Or.inl hl => exact andN_at x n hn i hl
      | Or.inr hg =>
        have ei : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
        rw [ei]
        exact hx
    | false, true =>
      rw [hx] at h'
      exact Bool.noConfusion h'
    | false, false =>
      rw [hx] at h'
      exact Bool.noConfusion h'
    | true, false =>
      rw [hx, hn] at h'
      exact Bool.noConfusion h'

theorem cnt_lo (S : Nat → Bool) (s t : Nat) : ∀ u, u ≤ s → cntN S (xb s t) u = 0
  | 0, _ => rfl
  | u + 1, h => by
    show cntN S (xb s t) u + (match S u && !(!(Nat.ble s u && Nat.blt u t)) with | true => 1 | false => 0) = 0
    rw [cnt_lo S s t u (Nat.le_of_succ_le h), LibAccModLit.ble_false s u h]
    cases S u <;> rfl

theorem cnt_mid (S : Nat → Bool) (s t : Nat) : ∀ r, s + r ≤ t →
    cntN S (fun _ => false) s + cntN S (xb s t) (s + r) = cntN S (fun _ => false) (s + r)
  | 0, _ => by
    show cntN S (fun _ => false) s + cntN S (xb s t) s = cntN S (fun _ => false) s
    rw [cnt_lo S s t s (Nat.le_refl s)]
    rfl
  | r + 1, h => by
    have hb : Nat.blt (s + r) t = true := LibAccModLit.ble_true (s + r + 1) t h
    show cntN S (fun _ => false) s + (cntN S (xb s t) (s + r) +
        (match S (s + r) && !(!(Nat.ble s (s + r) && Nat.blt (s + r) t)) with | true => 1 | false => 0)) =
      cntN S (fun _ => false) (s + r) + (match S (s + r) && !false with | true => 1 | false => 0)
    rw [LibAccModLit.ble_true s (s + r) (Nat.le_add_right s r), hb, ← cnt_mid S s t r (Nat.le_of_succ_le h)]
    have e : (match S (s + r) && !(!(true && true)) with | true => 1 | false => 0) =
        (match S (s + r) && !false with | true => 1 | false => 0) := by
      cases S (s + r) <;> rfl
    rw [e]
    generalize (match S (s + r) && !false with | true => 1 | false => 0) = c
    generalize cntN S (fun _ => false) s = a
    generalize cntN S (xb s t) (s + r) = b
    lib_nat

theorem cnt_hi (S : Nat → Bool) (s t : Nat) : ∀ r, cntN S (xb s t) (t + r) = cntN S (xb s t) t
  | 0 => rfl
  | r + 1 => by
    show cntN S (xb s t) (t + r) + (match S (t + r) && !(!(Nat.ble s (t + r) && Nat.blt (t + r) t)) with
      | true => 1 | false => 0) = cntN S (xb s t) t
    have hb : Nat.blt (t + r) t = false := LibAccModLit.ble_false (t + r + 1) t (Nat.lt_succ_of_le (Nat.le_add_right t r))
    rw [hb]
    have e : (match S (t + r) && !(!(Nat.ble s (t + r) && false)) with | true => 1 | false => 0) = 0 := by
      cases S (t + r) <;> cases Nat.ble s (t + r) <;> rfl
    rw [e, cnt_hi S s t r]
    rfl

/-- **AND of k MOD_m gates computing AND_n needs n < m^k.** -/
theorem dav_bound (m k n : Nat) (hm : 0 < m) (S : Nat → Nat → Bool)
    (H : ∀ x, (∀ j, j < k → m ∣ cntN (S j) x n) ↔ andN x n = true) : n < m ^ k :=
  match Nat.lt_or_ge n (m ^ k) with
  | Or.inl h => h
  | Or.inr hge => by
    let c : Nat → Nat := fun t => code m (fun j => cntN (S j) (fun _ => false) t) k
    have hc : ∀ i, i ≤ m ^ k → c i < m ^ k := fun i _ => code_lt m hm _ k
    match LibAccPhpEq.php_eq (m ^ k) c hc with
    | ⟨s, t, hst, ht, he⟩ =>
      have htn : t ≤ n := Nat.le_trans ht hge
      have hacc : ∀ j, j < k → m ∣ cntN (S j) (xb s t) n := fun j hj => by
        have hres := code_inj m hm _ _ k he j hj
        match Nat.le.dest (Nat.le_of_lt hst), Nat.le.dest htn with
        | ⟨r, hr⟩, ⟨r2, hr2⟩ =>
          have hm1 := cnt_mid (S j) s t r (Nat.le_of_eq hr)
          rw [hr] at hm1
          have hhi := cnt_hi (S j) s t r2
          rw [hr2] at hhi
          rw [hhi]
          apply md_cancel m hm (cntN (S j) (fun _ => false) s)
          rw [hm1]
          exact hres.symm
      have hand := (H (xb s t)).mp hacc
      have hx := andN_at (xb s t) n hand s (Nat.lt_of_lt_of_le hst htn)
      have hf : xb s t s = false := by
        show (!(Nat.ble s s && Nat.ble (s + 1) t)) = false
        rw [LibAccModLit.ble_true s s (Nat.le_refl s), LibAccModLit.ble_true (s + 1) t hst]
        rfl
      rw [hf] at hx
      exact Bool.noConfusion hx

end LibAccDavBound

#print axioms LibAccDavBound.add_cancel
#print axioms LibAccDavBound.code_lt
#print axioms LibAccDavBound.code_inj
#print axioms LibAccDavBound.md_cancel
#print axioms LibAccDavBound.andN_at
#print axioms LibAccDavBound.cnt_lo
#print axioms LibAccDavBound.cnt_mid
#print axioms LibAccDavBound.cnt_hi
#print axioms LibAccDavBound.dav_bound
