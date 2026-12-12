/-
  bsd/DenSq.lean — T39 goal G906a4-3d2 (integer model): for a rational point (p/q, r/s) of y² = x³ − n²x in lowest
  terms the denominators satisfy s² = q³, and then q = d², s = d³. This file proves the arithmetic core.
    sq_dvd     a² ∣ b²  ⇒  a ∣ b                 (gcd from lib/Gcd.bezout, Gauss)
    cube_sq    s² = q³  ⇒  ∃ d, q = d², s = d³
  Lean 4 core plus lib/Gcd, lib/OrdLift (cancel_dvd), lib/Burnside (nat_cancel).
-/
import lib.Gcd
import lib.OrdLift

namespace DenSq
open LibGcd

theorem zero_of_zero_dvd {a : Nat} (h : 0 ∣ a) : a = 0 :=
  match h with
  | ⟨c, hc⟩ => hc.trans (FTAChain.nzero_mul c)

theorem sq_dvd (a b : Nat) (h : a * a ∣ b * b) : a ∣ b := by
  obtain ⟨g, ga, gb, gmax, _⟩ := bezout a b
  obtain ⟨a', ha⟩ := ga
  obtain ⟨b', hb⟩ := gb
  cases g with
  | zero =>
    have h0 : b = 0 := by rw [hb]; exact FTAChain.nzero_mul b'
    rw [h0]; exact dvd_zero' a
  | succ k =>
    have gpos : 0 < k + 1 := Nat.succ_pos k
    have cop : ∀ d, d ∣ a' → d ∣ b' → d = 1 := fun d hd1 hd2 => by
      obtain ⟨e1, he1⟩ := hd1
      obtain ⟨e2, he2⟩ := hd2
      have d1 : (k + 1) * d ∣ a := ⟨e1, by rw [ha, he1]; lib_nat⟩
      have d2 : (k + 1) * d ∣ b := ⟨e2, by rw [hb, he2]; lib_nat⟩
      have d3 : (k + 1) * d ∣ (k + 1) * 1 := by
        rw [show (k + 1) * 1 = k + 1 by lib_nat]; exact gmax _ d1 d2
      exact dvd_one' (LibOrdLift.cancel_dvd gpos d3)
    have gg : 0 < (k + 1) * (k + 1) := Nat.mul_le_mul gpos gpos
    have h2 : (k + 1) * (k + 1) * (a' * a') ∣ (k + 1) * (k + 1) * (b' * b') := by
      rw [show (k + 1) * (k + 1) * (a' * a') = a * a by rw [ha]; lib_nat,
          show (k + 1) * (k + 1) * (b' * b') = b * b by rw [hb]; lib_nat]
      exact h
    have h3 : a' ∣ b' * b' := dvd_trans' ⟨a', rfl⟩ (LibOrdLift.cancel_dvd gg h2)
    have h4 : a' ∣ b' := gauss cop h3
    have h5 : a' = 1 := cop a' (dvd_refl' a') h4
    rw [ha, h5, show (k + 1) * 1 = k + 1 by lib_nat]
    exact ⟨b', hb⟩

/-- **A cube that is a square is the cube of a square root.** -/
theorem cube_sq (q s : Nat) (h : s * s = q * q * q) : ∃ d, q = d * d ∧ s = d * d * d := by
  cases q with
  | zero =>
    have hs : s * s = 0 := by rw [h]
    cases s with
    | zero => exact ⟨0, rfl, rfl⟩
    | succ j =>
      rw [show (j + 1) * (j + 1) = (j * j + j + j) + 1 by lib_nat] at hs
      exact Nat.noConfusion hs
  | succ k =>
    have hd : (k + 1) * (k + 1) ∣ s * s := ⟨k + 1, by rw [h]⟩
    obtain ⟨d, hsd⟩ := sq_dvd (k + 1) s hd
    have gg : 0 < (k + 1) * (k + 1) := Nat.mul_le_mul (Nat.succ_pos k) (Nat.succ_pos k)
    have e : (d * d) * ((k + 1) * (k + 1)) = (k + 1) * ((k + 1) * (k + 1)) := by
      rw [show (d * d) * ((k + 1) * (k + 1)) = s * s by rw [hsd]; lib_nat, h]; lib_nat
    have e2 : d * d = k + 1 := LibBurnside.nat_cancel gg _ _ e
    exact ⟨d, e2.symm, by rw [hsd, ← e2]⟩

end DenSq

#print axioms DenSq.zero_of_zero_dvd
#print axioms DenSq.sq_dvd
#print axioms DenSq.cube_sq
