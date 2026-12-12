/-
  lang/Ram7 — T50: **the ℚ(√−7) Hecke theta series vanishes at the ramified prime**: c_W(7n) = 0.
    no_prim   7 | N(z) ⇒ z ∉ H7  (8N = ρ² + 7a², so ρ ≡ 0 mod 7, while ρ of a primary element is a nonzero square mod 7)
    cw7_ram   c_W(7n) = 0 for every n and every W
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.HeckeMult7

namespace Ram7

open FTAChain DetChain LibInt YMChain FiniteRecChain Euc7 Prim7 HeckeMult7

/-- E (a² + ab + t b²) = (a + c b)² + D a² when 2c = E, c² = E t, D + 1 = E. -/
theorem sqg (a b c D E t : Int) (h1 : 2 * c = E) (h2 : c * c = E * t) (h3 : D + 1 = E) :
    E * (a * a + a * b + t * (b * b)) = (a + c * b) * (a + c * b) + D * (a * a) := by
  calc E * (a * a + a * b + t * (b * b)) = E * (a * a) + E * (a * b) + (E * t) * (b * b) := by lib_int
    _ = (D + 1) * (a * a) + (2 * c) * (a * b) + (c * c) * (b * b) := by rw [h3, h1, h2]
    _ = _ := by lib_int

/-- E·(Dn) = (De + c)² + Da² and c² = Dq + r give D·(…) = r. -/
theorem ramgen (D E a e c n q r : Int) (hN : E * (D * n) = (D * e + c) * (D * e + c) + D * (a * a)) (hc : c * c = D * q + r) :
    D * (E * n + -(a * a) + -(D * (e * e)) + -(2 * (e * c)) + -q) = r := by
  calc D * (E * n + -(a * a) + -(D * (e * e)) + -(2 * (e * c)) + -q) = E * (D * n) + -(D * (a * a)) + -((D * e + c) * (D * e + c)) + c * c + -(D * q) := by lib_int
    _ = r := by rw [hN, hc]; lib_int

/-- D·K = r with 0 < r < D is impossible. -/
theorem nd (D r : Nat) (K : Int) (h : Int.ofNat D * K = Int.ofNat r) (h0 : 0 < r) (hr : r < D) : False := by
  cases D with
  | zero => exact Nat.not_lt_zero _ hr
  | succ D' =>
    cases K with
    | ofNat k =>
      have hk : (D' + 1) * k = r := Int.ofNat.inj h
      cases k with
      | zero => exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le h0 (Nat.le_of_eq (hk.symm.trans (Nat.mul_zero _))))
      | succ j => exact Nat.lt_irrefl r (Nat.lt_of_lt_of_le hr (Nat.le_trans (Nat.le_add_left (D' + 1) ((D' + 1) * j)) (Nat.le_of_eq hk)))
    | negSucc j =>
      have : Int.ofNat (D' + 1) * Int.negSucc j = Int.negSucc ((D' + 1) * j + D') := by
        show Int.negOfNat ((D' + 1) * (j + 1)) = _
        show Int.negOfNat ((D' + 1) * j + D' + 1) = _
        rfl
      rw [this] at h; exact Int.noConfusion h

/-- 7 | N(z) ⇒ z is not primary. -/
theorem no_prim (z : Int × Int) (n : Nat) (h : en z = 7 * Int.ofNat n) (hp : Prim7 z) : False := by
  have hN : 8 * (7 * Int.ofNat n) = rho z * rho z + 7 * (z.1 * z.1) := by rw [← h]; exact sqg z.1 z.2 4 7 8 2 rfl rfl rfl
  obtain ⟨e, hc | hc | hc⟩ := hp
  · rw [hc] at hN; exact nd 7 1 _ (ramgen 7 8 z.1 e 1 (Int.ofNat n) 0 1 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact nd 7 4 _ (ramgen 7 8 z.1 e 2 (Int.ofNat n) 0 4 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · rw [hc] at hN; exact nd 7 2 _ (ramgen 7 8 z.1 e 4 (Int.ofNat n) 2 2 hN rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

/-- **c_W(7n) = 0.** -/
theorem cw7_ram (W : Int × Int → Int × Int) (n : Nat) : cw7 W (7 * n) = (Ring7.ring7 LibInt.intR).zero := by
  unfold cw7
  rw [sumK_ext (Ring7.ring7 LibInt.intR) _ (fun _ => (Ring7.ring7 LibInt.intR).zero) (fun z => by
    rw [I7_neg _ _ (fun h => no_prim z n h.1 h.2)]; lib_ring)]
  exact zsum7 _

end Ram7

#print axioms Ram7.sqg
#print axioms Ram7.ramgen
#print axioms Ram7.nd
#print axioms Ram7.no_prim
#print axioms Ram7.cw7_ram
