/-
  lang/Euc5Rat — T49 (ℓ = 5, symbols step 3): **an irreducible of ℤ[ζ_5] lies over one rational prime**. π divides
  N(π) = π·π* (Euc5Dvd.bcst); descending through the least prime factors of N(π) with π prime (Euc5Prime) gives a
  rational prime p with π | p, and then N(π) divides N(p) = p⁴, so N(π) = p^f with 1 ≤ f ≤ 4.
    zI, zI_mul, nq_zI, not_dvd_one, pw_pos, pp, desc, rat_prime
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc5Prime
import lang.PrimePowerOne

namespace Euc5Rat

open FTAChain Euc5Form Euc5Bal Euc5Gcd Euc5Dvd Euc5Fact Euc5Prime

/-- the rational integer k in ℤ[ζ_5]. -/
def zI (k : Int) : Int × Int × Int × Int := (k, 0, 0, 0)

theorem zI_mul (a b : Int) : (Cyclo5.cyc5 LibInt.intR).mul (zI a) (zI b) = zI (a * b) := by
  show ((((a * b) + (-(((0 * 0) + (0 * 0)) + (0 * 0)))) + ((0 * 0) + (0 * 0))), ((((a * 0) + (0 * b)) + (-(((0 * 0) + (0 * 0)) + (0 * 0)))) + (0 * 0)), ((((a * 0) + (0 * 0)) + (0 * b)) + (-(((0 * 0) + (0 * 0)) + (0 * 0)))), (((((a * 0) + (0 * 0)) + (0 * 0)) + (0 * b)) + (-(((0 * 0) + (0 * 0)) + (0 * 0)))))
    = (a * b, 0, 0, 0)
  exact Euc5Norm.tup4 (by lib_int) (by lib_int) (by lib_int) (by lib_int)

theorem nq_zI (k : Int) : Nq (zI k) = k * k * k * k := by
  show N5 k 0 0 0 = _
  unfold N5
  lib_int

theorem not_dvd_one (p : Int × Int × Int × Int) (hp : Irr p) (h : Dvd' p (Cyclo5.cyc5 LibInt.intR).one) : False :=
  match hp.1, h with
  | ⟨M, hM⟩, ⟨c, hc⟩ => by
    have h1 := Euc5Box.unit_norm p c hc.symm
    rw [hM] at h1
    exact Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj h1))

theorem pw_pos (t : Nat) : ∀ k : Nat, 0 < (t + 2) ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (pw_pos t k) (Nat.zero_lt_succ _)

/-- divisors of a prime power are prime powers. -/
theorem pp (t : Nat) (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) :
    ∀ k d e : Nat, d * e = (t + 2) ^ k → ∃ f, f ≤ k ∧ d = (t + 2) ^ f
  | 0, d, e, h => ⟨0, Nat.le_refl 0, Euc5Box.nat_one d e h⟩
  | k + 1, d, e, h =>
    match d, h with
    | 0, h => absurd (h.symm.trans (Nat.zero_mul e)) (fun e0 => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le (pw_pos t (k + 1)) (Nat.le_of_eq e0)))
    | 1, _ => ⟨0, Nat.zero_le _, rfl⟩
    | i + 1 + 1, h =>
      match lp_exists i with
      | ⟨l, hl, hmin⟩ =>
        have hr := lp_prime (i + 1 + 1) l hl hmin
        have hdv : Dv (l + 1 + 1) ((t + 1 + 1) ^ (k + 1)) :=
          dv_trans _ _ _ hl ⟨e, by rw [show (t + 1 + 1) ^ (k + 1) = (t + 2) ^ (k + 1) from rfl, ← h]; lib_nat⟩
        have hlt : l + 1 + 1 = t + 1 + 1 := PrimePowerOne.prime_dvd_pow l t hr hq (k + 1) hdv
        match hl with
        | ⟨d', hd'⟩ => by
          have h2 : d' * e * (t + 2) = (t + 2) ^ k * (t + 2) := by
            rw [show (t + 2) ^ k * (t + 2) = (t + 2) ^ (k + 1) from rfl, ← h, hd', show l + 1 + 1 = t + 2 from hlt]
            lib_nat
          match pp t hq k d' e (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ (t + 1)) h2) with
          | ⟨f, hf, hdf⟩ =>
            refine ⟨f + 1, Nat.succ_le_succ hf, ?_⟩
            rw [hd', hdf, show l + 1 + 1 = t + 2 from hlt]
            all_goals exact rfl

/-- **Descent to a rational prime under π.** -/
theorem desc (p : Int × Int × Int × Int) (hp : Irr p) : ∀ G m : Nat, m ≤ G → Dvd' p (zI (Int.ofNat (m + 2))) →
    ∃ t, (∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) ∧ Dvd' p (zI (Int.ofNat (t + 2)))
  | G, m, hG, h =>
    match lp_exists m with
    | ⟨l, hl, hmin⟩ =>
      have hr := lp_prime (m + 1 + 1) l hl hmin
      match hl with
      | ⟨k, hk⟩ => by
        have e : zI (Int.ofNat (m + 2)) = (Cyclo5.cyc5 LibInt.intR).mul (zI (Int.ofNat (l + 2))) (zI (Int.ofNat k)) := by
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

/-- **N(π) = p^f, 1 ≤ f ≤ 4, π | p.** -/
theorem rat_prime (p : Int × Int × Int × Int) (hp : Irr p) :
    ∃ t, (∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) ∧ Dvd' p (zI (Int.ofNat (t + 2))) ∧
      ∃ f, 1 ≤ f ∧ f ≤ 4 ∧ Nq p = Int.ofNat ((t + 2) ^ f) :=
  match hp.1 with
  | ⟨M, hM⟩ =>
    have h0 : Dvd' p (zI (Int.ofNat (M + 2))) := ⟨cst p, by rw [← hM]; exact (bcst p).symm⟩
    match desc p hp M M (Nat.le_refl M) h0 with
    | ⟨t, ht, hd⟩ =>
      match hd with
      | ⟨c, hc⟩ =>
        match Euc5Pos.n5_nat c.1 c.2.1 c.2.2.1 c.2.2.2 with
        | ⟨q, hq⟩ => by
          have hq' : Nq c = Int.ofNat q := hq
          have hn := Euc5Box.nq_mul p c
          rw [← hc, nq_zI, hM, hq'] at hn
          have hn2 : (M + 2) * q = (t + 2) ^ 4 := Int.ofNat.inj (by
            show Int.ofNat (M + 2) * Int.ofNat q = Int.ofNat (1 * (t + 2) * (t + 2) * (t + 2) * (t + 2))
            rw [← hn]
            show _ = 1 * Int.ofNat (t + 2) * Int.ofNat (t + 2) * Int.ofNat (t + 2) * Int.ofNat (t + 2)
            lib_int)
          match pp t ht 4 (M + 2) q hn2 with
          | ⟨f, hf, hMf⟩ =>
            match f, hf, hMf with
            | 0, _, hMf => exact absurd hMf (fun e0 => Nat.noConfusion (Nat.succ.inj e0))
            | f' + 1, hf, hMf => exact ⟨t, ht, ⟨c, hc⟩, f' + 1, Nat.succ_le_succ (Nat.zero_le f'), hf, by rw [hM, hMf]⟩

end Euc5Rat

#print axioms Euc5Rat.zI
#print axioms Euc5Rat.zI_mul
#print axioms Euc5Rat.nq_zI
#print axioms Euc5Rat.not_dvd_one
#print axioms Euc5Rat.pw_pos
#print axioms Euc5Rat.pp
#print axioms Euc5Rat.desc
#print axioms Euc5Rat.rat_prime
