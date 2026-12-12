/-
  lang/Euc7Rat — T49 (ℓ = 7, symbols step 4): **an irreducible of ℤ[ζ_7] lies over one rational prime**. π divides
  N(π) = π·adj π (Euc7Dvd.bcst); descending through the least prime factors of N(π) with π prime (Euc7Prime) gives a
  rational prime p with π | p, and then N(π) divides N(p) = p⁶, so N(π) = p^f with 1 ≤ f ≤ 6.
    zI, zI_mul, nq_zI, not_dvd_one, desc, rat_prime
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc7Prime
import lang.Euc5Rat

namespace Euc7Rat

open FTAChain Euc7Gal Euc7Nm Euc7Gcd Euc7Dvd Euc7Fact Euc7Prime

/-- the rational integer k in ℤ[ζ_7]. -/
def zI (k : Int) : Z7 := (k, 0, 0, 0, 0, 0)

theorem zI_mul (a b : Int) : C7.mul (zI a) (zI b) = zI (a * b) := Euc7Div.one_mul6 a b

theorem nq_zI (k : Int) : Euc7Div.NN (zI k) = k * k * k * k * k * k := Euc7Div.nn_const k

theorem not_dvd_one (p : Z7) (hp : Irr p) (h : Dvd' p C7.one) : False :=
  match hp.1, h with
  | ⟨M, hM⟩, ⟨c, hc⟩ => by
    obtain ⟨q, hq⟩ := nn_nat c
    have h1 := Euc7Div.n7_mul p c
    rw [← hc, hM, hq] at h1
    have h2 : (M + 2) * q = 1 := (Int.ofNat.inj (h1.symm.trans (nq_zI 1))).trans rfl
    exact Nat.noConfusion (Nat.succ.inj (mul_one_eq (M + 2) q h2))

/-- **Descent to a rational prime under π.** -/
theorem desc (p : Z7) (hp : Irr p) : ∀ G m : Nat, m ≤ G → Dvd' p (zI (Int.ofNat (m + 2))) →
    ∃ t, (∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) ∧ Dvd' p (zI (Int.ofNat (t + 2)))
  | G, m, hG, h =>
    match lp_exists m with
    | ⟨l, hl, hmin⟩ =>
      have hr := lp_prime (m + 1 + 1) l hl hmin
      match hl with
      | ⟨k, hk⟩ => by
        have e : zI (Int.ofNat (m + 2)) = C7.mul (zI (Int.ofNat (l + 2))) (zI (Int.ofNat k)) := by
          rw [zI_mul]
          exact congrArg zI (congrArg Int.ofNat (show m + 2 = (l + 2) * k by rw [show m + 2 = m + 1 + 1 from rfl, hk]; lib_nat))
        rw [e] at h
        match irr_prime p _ _ hp h with
        | .inl h1 => exact ⟨l, hr, h1⟩
        | .inr h2 =>
          match k, hk, h2 with
          | 0, hk, _ => exact absurd hk (fun e0 => Nat.noConfusion (e0.trans (Nat.zero_mul _)))
          | 1, _, h2 => exact (not_dvd_one p hp h2).elim
          | k' + 2, hk, h2 =>
            have hlt : k' < m := by
              have e1 : m + 1 + 1 = (k' + (k' + 2) * (l + 1)) + 1 + 1 := by rw [hk]; lib_nat
              have e2 : m = k' + ((k' + 2) * (l + 1)) := Nat.succ.inj (Nat.succ.inj e1)
              rw [e2]
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k') (Nat.add_le_add_left (show 1 ≤ (k' + 2) * (l + 1) by
                rw [show (k' + 2) * (l + 1) = (k' * (l + 1) + 2 * l + 1) + 1 by lib_nat]
                exact Nat.le_add_left 1 _) k')
            match G, hG with
            | 0, hG => exact absurd (Nat.lt_of_lt_of_le hlt hG) (Nat.not_lt_zero k')
            | G' + 1, hG => exact desc p hp G' k' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hG)) h2

/-- **N(π) = p^f, 1 ≤ f ≤ 6, π | p.** -/
theorem rat_prime (p : Z7) (hp : Irr p) :
    ∃ t, (∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) ∧ Dvd' p (zI (Int.ofNat (t + 2))) ∧
      ∃ f, 1 ≤ f ∧ f ≤ 6 ∧ Euc7Div.NN p = Int.ofNat ((t + 2) ^ f) :=
  match hp.1 with
  | ⟨M, hM⟩ =>
    have h0 : Dvd' p (zI (Int.ofNat (M + 2))) := ⟨adj p, by
      have h := bcst p
      rw [hM] at h
      exact h.symm⟩
    match desc p hp M M (Nat.le_refl M) h0 with
    | ⟨t, ht, hd⟩ =>
      match hd with
      | ⟨c, hc⟩ => by
          obtain ⟨q, hq'⟩ := nn_nat c
          have hn := Euc7Div.n7_mul p c
          rw [← hc, nq_zI, hM, hq'] at hn
          have hn2 : (M + 2) * q = (t + 2) ^ 6 := Int.ofNat.inj (by
            show Int.ofNat (M + 2) * Int.ofNat q = Int.ofNat (1 * (t + 2) * (t + 2) * (t + 2) * (t + 2) * (t + 2) * (t + 2))
            rw [← hn]
            show _ = 1 * Int.ofNat (t + 2) * Int.ofNat (t + 2) * Int.ofNat (t + 2) * Int.ofNat (t + 2) * Int.ofNat (t + 2)
              * Int.ofNat (t + 2)
            lib_int)
          match Euc5Rat.pp t ht 6 (M + 2) q hn2 with
          | ⟨f, hf, hMf⟩ =>
            match f, hf, hMf with
            | 0, _, hMf => exact absurd hMf (fun e0 => Nat.noConfusion (Nat.succ.inj e0))
            | f' + 1, hf, hMf => exact ⟨t, ht, ⟨c, hc⟩, f' + 1, Nat.succ_le_succ (Nat.zero_le f'), hf, by rw [hM, hMf]⟩

end Euc7Rat

#print axioms Euc7Rat.zI
#print axioms Euc7Rat.zI_mul
#print axioms Euc7Rat.nq_zI
#print axioms Euc7Rat.not_dvd_one
#print axioms Euc7Rat.desc
#print axioms Euc7Rat.rat_prime
