/-
  lib/FermatExp.lean — T46 shared library, cycle 723 (G610): the exponent of a Fermat prime is a power of 2.

    odd_dvd     x + 1 ∣ x^{2t+1} + 1   (subtraction-free recursion: x^{2t+3} + 1 + y(y+2) = (y+1)²(x^{2t+1} + 1), x = y + 1)
    fermat_exp  2^n + 1 prime, 1 ≤ n ⇒ n = 2^s
  Lean 4 core only, no axioms.
-/
import lib.MersExp

namespace LibFermatExp
open LibMod

theorem dvd_of_add (d B C : Nat) (hd : 0 < d) (hBC : d ∣ B + C) (hC : d ∣ C) : d ∣ B := by
  apply dvd_of_md_zero
  have e1 := md_zero_of_dvd hd hBC
  have e2 := md_zero_of_dvd hd hC
  rw [md_add hd, e2, Nat.add_zero, md_md hd] at e1
  exact e1

theorem odd_dvd (y : Nat) : ∀ t, (y + 2) ∣ (y + 1) ^ (2 * t + 1) + 1
  | 0 => ⟨1, by show 1 * (y + 1) + 1 = (y + 2) * 1; lib_nat⟩
  | t + 1 => by
    obtain ⟨c, hc⟩ := odd_dvd y t
    have key : (y + 1) ^ (2 * (t + 1) + 1) + 1 + y * (y + 2) = (y + 1) * (y + 1) * ((y + 1) ^ (2 * t + 1) + 1) := by
      show (y + 1) ^ (2 * t + 1) * (y + 1) * (y + 1) + 1 + y * (y + 2) = _
      generalize (y + 1) ^ (2 * t + 1) = X; lib_nat
    apply dvd_of_add (y + 2) _ (y * (y + 2)) (Nat.succ_pos _)
    · rw [key, hc]; exact ⟨(y + 1) * (y + 1) * c, by lib_nat⟩
    · exact ⟨y, Nat.mul_comm _ _⟩

/-- **Fermat exponent:** 2^n + 1 prime ⇒ n is a power of 2. -/
theorem fermat_exp (n F : Nat) (hF : F = 2 ^ n + 1) (hn : 1 ≤ n) (hp : ∀ d, d ∣ F → d = 1 ∨ d = F) : ∃ s, n = 2 ^ s := by
  obtain ⟨hsplit, hodd⟩ := LibVal.vp_spec (by decide : 1 < 2) hn
  generalize LibVal.vp 2 n = s at hsplit
  generalize LibVal.vpRest 2 n = m at hsplit hodd
  obtain ⟨t, ht | ht⟩ := LibPow2Ord.parity m
  · exact absurd ⟨t, by rw [ht]; lib_nat⟩ hodd
  · cases t with
    | zero => exact ⟨s, by rw [hsplit, ht]; lib_nat⟩
    | succ t =>
      exfalso
      -- x = 2^{2^s} = y + 1
      obtain ⟨y, hy⟩ := LibNatSub.le_ex (LibProth.pow2_pos (2 ^ s))
      have hFx : F = (y + 1) ^ (2 * (t + 1) + 1) + 1 := by
        rw [hF, hsplit, LibMersExp.npow_mul, hy, Nat.add_comm 1 y, ht]; congr 2; lib_nat
      obtain ⟨c, hc⟩ := odd_dvd y (t + 1)
      rw [← hFx] at hc
      cases hp (y + 2) ⟨c, hc⟩ with
      | inl h => exact absurd h (fun e => Nat.noConfusion (Nat.succ.inj e))
      | inr h =>
        -- y + 2 = (y+1)^{2t+3} + 1 ⇒ y + 1 = (y+1)^{2t+3}, but y ≥ 1
        have hy1 : 1 ≤ y := by
          have h2 : 2 ≤ 2 ^ (2 ^ s) := by
            obtain ⟨c', hc'⟩ := LibNatSub.le_ex (LibProth.pow2_pos s)
            rw [hc', LibPockCore.npow_add]; exact Nat.le_mul_of_pos_right _ (LibProth.pow2_pos _)
          rw [hy, Nat.add_comm] at h2; exact Nat.le_of_succ_le_succ h2
        rw [hFx] at h
        have e : y + 1 = (y + 1) ^ (2 * (t + 1) + 1) := Nat.succ.inj h
        have pge : ∀ e', 1 ≤ (y + 1) ^ e' := fun e' => by rw [LibMersExp.geo_pow]; exact Nat.le_add_right 1 _
        have big : (y + 1) * 2 ≤ (y + 1) ^ (2 * (t + 1) + 1) := by
          show (y + 1) * 2 ≤ (y + 1) ^ (2 * t + 1) * (y + 1) * (y + 1)
          rw [Nat.mul_comm ((y + 1) ^ (2 * t + 1) * (y + 1)) (y + 1)]
          apply Nat.mul_le_mul_left
          exact Nat.le_trans (Nat.succ_le_succ hy1) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul (y + 1)).symm) (Nat.mul_le_mul (pge _) (Nat.le_refl _)))
        rw [← e, Nat.mul_two] at big
        exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.add_le_add_left (Nat.succ_pos y) _) big)

end LibFermatExp

#print axioms LibFermatExp.odd_dvd
#print axioms LibFermatExp.fermat_exp

#print axioms LibFermatExp.dvd_of_add
