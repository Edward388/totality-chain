/-
  lang/Ram19 — T50: **the ℚ(√−19) Hecke theta series vanishes at the ramified prime**: c_W(19n) = 0.
    no_prim   19 | N(z) ⇒ z ∉ H19  (20N = ρ² + 19a², so ρ ≡ 0 mod 19, while ρ of a primary element is a nonzero square mod 19)
    cw19_ram   c_W(19n) = 0 for every n and every W
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.HeckeMult19
import lang.Ram7

namespace Ram19

open FTAChain DetChain LibInt YMChain FiniteRecChain Euc19 Prim19 HeckeMult19

/-- 19 | N(z) ⇒ z is not primary. -/
theorem no_prim (z : Int × Int) (n : Nat) (h : en z = 19 * Int.ofNat n) (hp : Prim19 z) : False := by
  have hN : 20 * (19 * Int.ofNat n) = rho z * rho z + 19 * (z.1 * z.1) := by rw [← h]; exact Ram7.sqg z.1 z.2 10 19 20 5 rfl rfl rfl
  obtain ⟨e, hc | hc | hc | hc | hc | hc | hc | hc | hc⟩ := hp
  · rw [hc] at hN; exact Ram7.nd 19 1 _ (Ram7.ramgen 19 20 z.1 e 1 (Int.ofNat n) 0 1 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 19 16 _ (Ram7.ramgen 19 20 z.1 e 4 (Int.ofNat n) 0 16 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 19 6 _ (Ram7.ramgen 19 20 z.1 e 5 (Int.ofNat n) 1 6 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 19 17 _ (Ram7.ramgen 19 20 z.1 e 6 (Int.ofNat n) 1 17 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 19 11 _ (Ram7.ramgen 19 20 z.1 e 7 (Int.ofNat n) 2 11 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 19 5 _ (Ram7.ramgen 19 20 z.1 e 9 (Int.ofNat n) 4 5 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 19 7 _ (Ram7.ramgen 19 20 z.1 e 11 (Int.ofNat n) 6 7 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 19 9 _ (Ram7.ramgen 19 20 z.1 e 16 (Int.ofNat n) 13 9 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact Ram7.nd 19 4 _ (Ram7.ramgen 19 20 z.1 e 17 (Int.ofNat n) 15 4 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

/-- **c_W(19n) = 0.** -/
theorem cw19_ram (W : Int × Int → Int × Int) (n : Nat) : cw19 W (19 * n) = (Ring19.ring19 LibInt.intR).zero := by
  unfold cw19
  rw [sumK_ext (Ring19.ring19 LibInt.intR) _ (fun _ => (Ring19.ring19 LibInt.intR).zero) (fun z => by
    rw [I19_neg _ _ (fun h => no_prim z n h.1 h.2)]; lib_ring)]
  exact zsum19 _

end Ram19

#print axioms Ram19.no_prim
#print axioms Ram19.cw19_ram
