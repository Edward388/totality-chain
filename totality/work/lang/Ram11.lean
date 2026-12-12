/-
  lang/Ram11 — T50: **the ℚ(√−11) Hecke theta series vanishes at the ramified prime**: c_W(11n) = 0.
    no_prim   11 | N(z) ⇒ z ∉ H11  (12N = ρ² + 11a², so ρ ≡ 0 mod 11, while ρ of a primary element is a nonzero square mod 11)
    cw11_ram   c_W(11n) = 0 for every n and every W
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.HeckeMult11
import lang.Ram7

namespace Ram11

open FTAChain DetChain LibInt YMChain FiniteRecChain Euc11 Prim11 HeckeMult11

/-- 11 | N(z) ⇒ z is not primary. -/
theorem no_prim (z : Int × Int) (n : Nat) (h : en z = 11 * Int.ofNat n) (hp : Prim11 z) : False := by
  have hN : 12 * (11 * Int.ofNat n) = rho z * rho z + 11 * (z.1 * z.1) := by rw [← h]; exact Ram7.sqg z.1 z.2 6 11 12 3 rfl rfl rfl
  obtain ⟨e, hc | hc | hc | hc | hc⟩ := hp
  · rw [hc] at hN; exact Ram7.nd 11 1 _ (Ram7.ramgen 11 12 z.1 e 1 (Int.ofNat n) 0 1 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 11 9 _ (Ram7.ramgen 11 12 z.1 e 3 (Int.ofNat n) 0 9 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 11 5 _ (Ram7.ramgen 11 12 z.1 e 4 (Int.ofNat n) 1 5 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 11 3 _ (Ram7.ramgen 11 12 z.1 e 5 (Int.ofNat n) 2 3 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 11 4 _ (Ram7.ramgen 11 12 z.1 e 9 (Int.ofNat n) 7 4 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

/-- **c_W(11n) = 0.** -/
theorem cw11_ram (W : Int × Int → Int × Int) (n : Nat) : cw11 W (11 * n) = (Ring11.ring11 LibInt.intR).zero := by
  unfold cw11
  rw [sumK_ext (Ring11.ring11 LibInt.intR) _ (fun _ => (Ring11.ring11 LibInt.intR).zero) (fun z => by
    rw [I11_neg _ _ (fun h => no_prim z n h.1 h.2)]; lib_ring)]
  exact zsum11 _

end Ram11

#print axioms Ram11.no_prim
#print axioms Ram11.cw11_ram
