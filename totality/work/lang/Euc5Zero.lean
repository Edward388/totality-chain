/-
  lang/Euc5Zero — T49 (general α at ℓ = 5, step 14): **the norm form of ℤ[ζ_5] vanishes only at 0**.
  N5 = 0 gives T5² = 5R5² (Euc5Form.n5_ident); squares mod 5 are 0, 1, 4, so descent gives T5 = 0; then
  2T5 is a sum of squares containing a², b², c², d² (Euc5Form.t5_pairs).
    nd, sq_mod5, five_dvd, desc, int_sq_zero, n5_zero
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.Euc5Near
import lang.Order

namespace Euc5Zero

open Euc5Form

theorem nd (c A B : Nat) (hc : c < 4) (h : c + 1 + 5 * A = 5 * B) : False :=
  match Nat.lt_or_ge A B with
  | .inl hab => match Nat.le.dest hab with
    | ⟨D, hD⟩ => by
      rw [← hD] at h
      have h2 : c + 1 = 5 + 5 * D := FermatUnique.add_cancel (5 * A) _ _ (by
        rw [show 5 * A + (c + 1) = c + 1 + 5 * A by lib_nat, h]
        lib_nat)
      exact Nat.lt_irrefl (c + 1) (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hc) (by
        rw [h2]
        exact Nat.le_add_right 5 (5 * D)))
  | .inr hba => Nat.lt_irrefl (5 * B) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 5 hba) (by
      rw [← h, show c + 1 + 5 * A = (5 * A + 1) + c by lib_nat]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (5 * A)) (Nat.le_add_right _ c)))

theorem sq_mod5 (j A B : Nat) (hj : j < 5) (h : j * j + 5 * A = 5 * B) : j = 0 :=
  match j, hj, h with
  | 0, _, _ => rfl
  | 1, _, h => (nd 0 A B (Nat.zero_lt_succ 3) h).elim
  | 2, _, h => (nd 3 A B (Nat.lt_succ_self 3) h).elim
  | 3, _, h => (nd 3 (A + 1) B (Nat.lt_succ_self 3) (by rw [← h]; lib_nat)).elim
  | 4, _, h => (nd 0 (A + 3) B (Nat.zero_lt_succ 3) (by rw [← h]; lib_nat)).elim
  | j + 5, hj, _ => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 5 j) hj) (Nat.lt_irrefl 5)

/-- t² = 5X ⇒ t = 5k. -/
theorem five_dvd (t X : Nat) (h : t * t = 5 * X) : ∃ k, t = 5 * k :=
  match Order.divmod 4 t with
  | ⟨k, j, hk, hj⟩ => by
    have hj0 : j = 0 := sq_mod5 j (k * (5 * k + 2 * j)) X hj (by
      rw [← h, hk]
      lib_nat)
    exact ⟨k, by rw [hk, hj0]; lib_nat⟩

theorem desc : ∀ F t r : Nat, t ≤ F → t * t = 5 * (r * r) → t = 0
  | 0, _, _, hF, _ => Nat.le_antisymm hF (Nat.zero_le _)
  | F + 1, t, r, hF, h =>
    match five_dvd t (r * r) h with
    | ⟨k, hk⟩ =>
      have h1 : r * r = 5 * (k * k) := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 4) (by
        rw [← h, hk]
        lib_nat)
      match five_dvd r (k * k) h1 with
      | ⟨m, hm⟩ =>
        have h2 : k * k = 5 * (m * m) := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 4) (by
          rw [← h1, hm]
          lib_nat)
        match k, hk, h2 with
        | 0, hk, _ => hk
        | k' + 1, hk, h2 =>
          have hle : k' + 1 ≤ F := Nat.le_of_succ_le_succ (Nat.le_trans
            (Nat.le.intro (show k' + 1 + 1 + (4 * k' + 3) = 5 * (k' + 1) by lib_nat)) (by rw [← hk]; exact hF))
          Nat.noConfusion (desc F (k' + 1) m hle h2)

theorem nat_sq_ne (m : Nat) : (m + 1) * (m + 1) ≠ 0 := fun e =>
  Nat.noConfusion ((show (m + 1) * (m + 1) = (m * m + m + m) + 1 by lib_nat).symm.trans e)

theorem int_sq_zero (a : Int) (h : a * a = 0) : a = 0 := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m' => exact absurd (Int.ofNat.inj (show Int.ofNat ((m' + 1) * (m' + 1)) = Int.ofNat 0 from h)) (nat_sq_ne m')
  | negSucc m => exact absurd (Int.ofNat.inj (show Int.ofNat ((m + 1) * (m + 1)) = Int.ofNat 0 from h)) (nat_sq_ne m)

theorem sq_zero_of (x : Int) (m : Nat) (hx : x * x = Int.ofNat (m * m)) (hm : m * m = 0) : x = 0 :=
  int_sq_zero x (hx.trans (congrArg Int.ofNat hm))

/-- **N5 vanishes only at 0.** -/
theorem n5_zero (a b c d : Int) (h : N5 a b c d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hI := n5_ident a b c d
  rw [h] at hI
  match Euc5Ord.sq_nat (a - b), Euc5Ord.sq_nat (a - c), Euc5Ord.sq_nat (a - d), Euc5Ord.sq_nat a,
    Euc5Ord.sq_nat (b - c), Euc5Ord.sq_nat (b - d), Euc5Ord.sq_nat b, Euc5Ord.sq_nat (c - d), Euc5Ord.sq_nat c,
    Euc5Ord.sq_nat d with
  | ⟨m1, h1⟩, ⟨m2, h2⟩, ⟨m3, h3⟩, ⟨m4, h4⟩, ⟨m5, h5⟩, ⟨m6, h6⟩, ⟨m7, h7⟩, ⟨m8, h8⟩, ⟨m9, h9⟩, ⟨m10, h10⟩ =>
    have hP : 2 * T5 a b c d = Int.ofNat (m1 * m1 + m2 * m2 + m3 * m3 + m4 * m4 + m5 * m5 + m6 * m6 + m7 * m7 + m8 * m8 + m9 * m9 + m10 * m10) := by
      rw [t5_pairs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      all_goals exact rfl
    match Euc5Near.two_t _ _ hP, Euc5Ord.sq_nat (R5 a b c d) with
    | ⟨t, ht, h2t⟩, ⟨m, hm⟩ =>
      rw [ht, hm] at hI
      have e : t * t = 5 * (m * m) := Int.ofNat.inj (show Int.ofNat t * Int.ofNat t = 5 * Int.ofNat (m * m) by
        rw [← hI]
        lib_int)
      have t0 := desc t t m (Nat.le_refl t) e
      have hs : m1 * m1 + m2 * m2 + m3 * m3 + m4 * m4 + m5 * m5 + m6 * m6 + m7 * m7 + m8 * m8 + m9 * m9 + m10 * m10 = 0 := h2t.symm.trans (congrArg (fun x => 2 * x) t0)
      have z10 := HasseDavenport.nat_sum_zero _ _ hs
      have z9 := HasseDavenport.nat_sum_zero _ _ z10.1
      have z8 := HasseDavenport.nat_sum_zero _ _ z9.1
      have z7 := HasseDavenport.nat_sum_zero _ _ z8.1
      have z6 := HasseDavenport.nat_sum_zero _ _ z7.1
      have z5 := HasseDavenport.nat_sum_zero _ _ z6.1
      have z4 := HasseDavenport.nat_sum_zero _ _ z5.1
      exact ⟨sq_zero_of a m4 h4 z4.2, sq_zero_of b m7 h7 z7.2, sq_zero_of c m9 h9 z9.2, sq_zero_of d m10 h10 z10.2⟩

end Euc5Zero

#print axioms Euc5Zero.nd
#print axioms Euc5Zero.sq_mod5
#print axioms Euc5Zero.five_dvd
#print axioms Euc5Zero.desc
#print axioms Euc5Zero.nat_sq_ne
#print axioms Euc5Zero.int_sq_zero
#print axioms Euc5Zero.sq_zero_of
#print axioms Euc5Zero.n5_zero
