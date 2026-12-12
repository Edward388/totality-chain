/-
  lang/Desc11 — T51 / G4 (b1) at all n, tool for (sw2c): **11 is not a square ratio: 11 s² = r² (naturals) forces s = 0**,
  by descent: 11 | r² ⇒ 11 | r (squares mod 11 are 0, 1, 3, 4, 5, 9), r = 11 q ⇒ s² = 11 q² ⇒ s = 11 p ⇒ 11 p² = q²,
  with q < r (fuel N ≥ r, no well-founded recursion).
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.ResP

namespace Desc11

open ColCert10 (dm dm_spec)

/-- a nonzero remainder below 11 is not a multiple of 11. -/
theorem no_rem (a b c : Nat) (hc1 : 1 ≤ c) (hc : c ≤ 10) (h : 11 * a = c + 11 * b) : False := by
  have hI : 11 * (a : Int) = (c : Int) + 11 * (b : Int) := congrArg (fun n : Nat => (n : Int)) h
  have e : (c : Int) = ((0 : Nat) : Int) + ((10 + 1 : Nat) : Int) * ((a : Int) - (b : Int)) := by
    show (c : Int) = 0 + 11 * ((a : Int) - (b : Int))
    calc (c : Int) = ((c : Int) + 11 * (b : Int)) - 11 * (b : Int) := by lib_int
      _ = 11 * (a : Int) - 11 * (b : Int) := by rw [← hI]
      _ = 0 + 11 * ((a : Int) - (b : Int)) := by lib_int
  have c0 : c = 0 := ResP.rem_unique 10 c 0 hc (Nat.zero_le 10) _ e
  rw [c0] at hc1
  exact Nat.not_succ_le_zero 0 hc1

theorem le_ten {n : Nat} (h : n + 11 ≤ 10) : False :=
  Nat.not_succ_le_self 10 (Nat.le_trans (Nat.le_add_left 11 n) h)

/-- squares of 1, …, 10 modulo 11. -/
theorem sq_res (t : Nat) (h1 : t ≤ 10) (h0 : 1 ≤ t) : ∃ c k : Nat, 1 ≤ c ∧ c ≤ 10 ∧ t * t = c + 11 * k :=
  match t, h1, h0 with
  | 0, _, h0 => (Nat.not_succ_le_zero 0 h0).elim
  | 1, _, _ => ⟨1, 0, Nat.le.intro (k := 0) rfl, Nat.le.intro (k := 9) rfl, rfl⟩
  | 2, _, _ => ⟨4, 0, Nat.le.intro (k := 3) rfl, Nat.le.intro (k := 6) rfl, rfl⟩
  | 3, _, _ => ⟨9, 0, Nat.le.intro (k := 8) rfl, Nat.le.intro (k := 1) rfl, rfl⟩
  | 4, _, _ => ⟨5, 1, Nat.le.intro (k := 4) rfl, Nat.le.intro (k := 5) rfl, rfl⟩
  | 5, _, _ => ⟨3, 2, Nat.le.intro (k := 2) rfl, Nat.le.intro (k := 7) rfl, rfl⟩
  | 6, _, _ => ⟨3, 3, Nat.le.intro (k := 2) rfl, Nat.le.intro (k := 7) rfl, rfl⟩
  | 7, _, _ => ⟨5, 4, Nat.le.intro (k := 4) rfl, Nat.le.intro (k := 5) rfl, rfl⟩
  | 8, _, _ => ⟨9, 5, Nat.le.intro (k := 8) rfl, Nat.le.intro (k := 1) rfl, rfl⟩
  | 9, _, _ => ⟨4, 7, Nat.le.intro (k := 3) rfl, Nat.le.intro (k := 6) rfl, rfl⟩
  | 10, _, _ => ⟨1, 9, Nat.le.intro (k := 0) rfl, Nat.le.intro (k := 9) rfl, rfl⟩
  | _ + 11, h1, _ => (le_ten h1).elim

/-- **11 | r² ⇒ 11 | r.** -/
theorem dvd11 (r m : Nat) (h : r * r = 11 * m) : ∃ q : Nat, r = 11 * q := by
  have sp := dm_spec 10 r
  generalize (dm 10 r).1 = q at sp
  generalize (dm 10 r).2.1 = t at sp
  generalize (dm 10 r).2.2 = u at sp
  have ht : t ≤ 10 := Nat.le_trans (Nat.le_add_right t u) (Nat.le_of_eq sp.2)
  have hr : r = t + 11 * q := sp.1
  match t, ht, hr with
  | 0, _, hr => exact ⟨q, hr.trans (by lib_nat)⟩
  | t0 + 1, ht, hr =>
    match sq_res (t0 + 1) ht (Nat.le_add_left 1 t0) with
    | ⟨c, k, hc1, hc, hk⟩ =>
      refine (no_rem m (k + 2 * (t0 + 1) * q + 11 * (q * q)) c hc1 hc ?_).elim
      rw [← h, hr]
      have e : (t0 + 1 + 11 * q) * (t0 + 1 + 11 * q)
          = (t0 + 1) * (t0 + 1) + 11 * (2 * (t0 + 1) * q + 11 * (q * q)) := by lib_nat
      rw [e, hk]
      lib_nat

theorem eleven_pos : 0 < 11 := Nat.le.intro (k := 10) rfl

/-- **descent: 11 s² = r² ⇒ s = 0** (fuel N ≥ r). -/
theorem desc : ∀ N s r : Nat, r ≤ N → 11 * (s * s) = r * r → s = 0
  | 0, s, r, hN, h => by
    match r, hN, h with
    | 0, _, h =>
      match s, h with
      | 0, _ => rfl
      | s0 + 1, h =>
        have e : 11 * ((s0 + 1) * (s0 + 1)) = (11 * (s0 * s0 + 2 * s0) + 10) + 1 := by lib_nat
        exact Nat.noConfusion (e.symm.trans h)
    | r0 + 1, hN, _ => exact (Nat.not_succ_le_zero r0 hN).elim
  | N + 1, s, r, hN, h => by
    match dvd11 r (s * s) h.symm with
    | ⟨q, hq⟩ =>
      have h2 : 11 * (s * s) = 11 * (11 * (q * q)) := by rw [h, hq]; lib_nat
      have h3 : s * s = 11 * (q * q) := Nat.eq_of_mul_eq_mul_left eleven_pos h2
      match dvd11 s (q * q) h3 with
      | ⟨p, hp⟩ =>
        have h4 : 11 * (11 * (p * p)) = 11 * (q * q) := by rw [← h3, hp]; lib_nat
        have h5 : 11 * (p * p) = q * q := Nat.eq_of_mul_eq_mul_left eleven_pos h4
        have hqN : q ≤ N := by
          match q, hq with
          | 0, _ => exact Nat.zero_le N
          | q0 + 1, hq =>
            have a : q0 + 1 + 9 + 1 ≤ N + 1 := by
              rw [hq] at hN
              exact Nat.le_trans (Nat.le_add_right (q0 + 1 + 9 + 1) (10 * q0))
                (Nat.le_trans (Nat.le_of_eq (show q0 + 1 + 9 + 1 + 10 * q0 = 11 * (q0 + 1) by lib_nat)) hN)
            exact Nat.le_trans (Nat.le_add_right (q0 + 1) 9) (Nat.le_of_succ_le_succ a)
        have p0 : p = 0 := desc N p q hqN h5
        rw [hp, p0]

end Desc11

#print axioms Desc11.no_rem
#print axioms Desc11.le_ten
#print axioms Desc11.sq_res
#print axioms Desc11.dvd11
#print axioms Desc11.eleven_pos
#print axioms Desc11.desc
