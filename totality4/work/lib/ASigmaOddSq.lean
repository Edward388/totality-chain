/-
  lib/ASigmaOddSq.lean — T46 shared library (for agent1/agent2 (odd divisor sums)):
    parity        every x : Nat is 2c or 2c + 1
    odd_ne_evenI  1 + 2Z ≠ 2W for Z, W ≥ 0 (Int)
    sig_odd_sq    n odd, 0 < n, σ(n) odd  ⇒  n is a perfect square
    sig_odd_iff   n odd, 0 < n:  σ(n) odd ↔ n is a perfect square
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APerfectNotSq

namespace LibASigmaOddSq
open DetChain LibInt LibARSPos LibADconvGe

theorem parity (x : Nat) : (∃ c, x = 2 * c) ∨ ∃ c, x = 2 * c + 1 := by
  have h := LibMod.spec 2 x
  have hl := LibMod.md_lt (n := 2) (by decide) x
  cases hm : LibMod.md 2 x with
  | zero => rw [hm] at h; exact Or.inl ⟨_, h⟩
  | succ j =>
    cases j with
    | zero => rw [hm] at h; exact Or.inr ⟨_, h⟩
    | succ j => rw [hm] at hl; exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)) (Nat.not_lt_zero j)

theorem odd_ne_evenI {Z W : Int} (hZ : NN Z) (hW : NN W) : 1 + 2 * Z ≠ 2 * W := fun h => by
  obtain ⟨A, hA⟩ := hZ; obtain ⟨B, hB⟩ := hW
  rw [hA, hB] at h
  have e : ((2 * A + 1 : Nat) : Int) = ((2 * B : Nat) : Int) := by
    show 2 * (A : Int) + 1 = 2 * (B : Int); rw [← h]; generalize (A : Int) = X; lib_int
  exact LibAPerfect.odd_ne_even A B (Int.ofNat.inj e)

/-- **σ(n) odd for odd n forces n to be a square.** -/
theorem sig_odd_sq : ∀ N n, n ≤ N → 0 < n → ¬ 2 ∣ n →
    (∃ Z, NN Z ∧ LibDivFun.sig intR 1 n = 1 + 2 * Z) → ∃ m, n = m * m
  | 0, n, hN, hn, _, _ => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn, hodd, hs => by
    cases Nat.lt_or_ge n 2 with
    | inl h2 => exact ⟨1, Nat.le_antisymm (Nat.le_of_lt_succ h2) hn⟩
    | inr h2 =>
      obtain ⟨q, e, r, hq, he, hr, hr0, hlt⟩ := LibMultUnique.split_one h2
      have hqodd : ¬ 2 ∣ q := fun h => hodd (by rw [he]; exact LibGcd.dvd_mul_right' (LibGcd.dvd_trans' h ⟨q ^ e, by
        show q ^ e * q = q * q ^ e; exact Nat.mul_comm _ _⟩) r)
      have hrodd : ¬ 2 ∣ r := fun h => hodd (by rw [he]; obtain ⟨c, hc⟩ := h; exact ⟨q ^ (e + 1) * c, by
        rw [hc]; generalize q ^ (e + 1) = A; generalize c = C; lib_nat⟩)
      have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq.1
      obtain ⟨Zs, hZs, es⟩ := hs
      rw [he, LibASigmaHecke.sig_mul_cop 1 (LibMobiusPow.pw_pos hq0 _) hr0 (LibPrimePow.cop_pow hq hr _)] at es
      obtain ⟨Z1, hZ1, e1⟩ := LibASigmaParity.sig_odd_pp hq hqodd 1 (e + 1)
      obtain ⟨s, hsv⟩ := LibASigmaSub.sig_nn 1 r
      rw [e1, hsv] at es
      cases parity e with
      | inl he2 =>
        exfalso
        obtain ⟨g, hg⟩ := he2
        apply odd_ne_evenI hZs (LibASym2PosAll.nn_mul (nn_add ⟨g + 1, rfl⟩ hZ1) ⟨s, rfl⟩)
        rw [← es, hg]
        show (2 * ((g + 1 : Nat) : Int) + 2 * Z1) * (s : Int) = _
        generalize ((g + 1 : Nat) : Int) = G; generalize Z1 = Y; generalize (s : Int) = S; lib_int
      | inr he2 =>
        obtain ⟨g, hg⟩ := he2
        cases parity s with
        | inl hs2 =>
          exfalso
          obtain ⟨c, hc⟩ := hs2
          apply odd_ne_evenI (W := (((e + 1 + 1 : Nat) : Int) + 2 * Z1) * (c : Int)) hZs
            (LibASym2PosAll.nn_mul (nn_add ⟨e + 1 + 1, rfl⟩ (LibASym2PosAll.nn_mul ⟨2, rfl⟩ hZ1)) ⟨c, rfl⟩)
          rw [← es, hc]
          show (((e + 1 + 1 : Nat) : Int) + 2 * Z1) * (2 * (c : Int)) = _
          generalize ((e + 1 + 1 : Nat) : Int) = E; generalize Z1 = Y; generalize (c : Int) = C; lib_int
        | inr hs2 =>
          obtain ⟨c, hc⟩ := hs2
          obtain ⟨m', hm'⟩ := sig_odd_sq N r (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) hr0 hrodd
            ⟨(c : Int), ⟨c, rfl⟩, by rw [hsv, hc]; show 2 * (c : Int) + 1 = _; generalize (c : Int) = C; lib_int⟩
          refine ⟨q ^ (g + 1) * m', ?_⟩
          rw [he, hm', hg]
          rw [show 2 * g + 1 + 1 = (g + 1) + (g + 1) by generalize g = G; lib_nat,
            LibAOddPerfectSq.pow_add' q (g + 1) (g + 1)]
          generalize q ^ (g + 1) = A; generalize m' = M; lib_nat

theorem sig_odd_iff {n : Nat} (hn : 0 < n) (hodd : ¬ 2 ∣ n) :
    (∃ Z, NN Z ∧ LibDivFun.sig intR 1 n = 1 + 2 * Z) ↔ ∃ m, n = m * m :=
  ⟨sig_odd_sq n n (Nat.le_refl n) hn hodd, fun ⟨m, hm⟩ => by
    rw [hm] at hn hodd ⊢
    have hm0 : 0 < m := by
      cases m with
      | zero => exact absurd hn (Nat.lt_irrefl 0)
      | succ k => exact Nat.zero_lt_succ k
    have hmodd : ¬ 2 ∣ m := fun h => hodd (LibGcd.dvd_mul_right' h m)
    exact LibAOddPerfectSq.sig_sq_odd 1 m m (Nat.le_refl m) hm0 hmodd⟩

end LibASigmaOddSq

#print axioms LibASigmaOddSq.parity
#print axioms LibASigmaOddSq.odd_ne_evenI
#print axioms LibASigmaOddSq.sig_odd_sq
#print axioms LibASigmaOddSq.sig_odd_iff
