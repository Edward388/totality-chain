/-
  ym/RefEnd — T45, G78g route (B): the end of the ladder. The last reference refL (K head, junction P + 2, end ratio
  a/d, tail bound ρ = c/e) lies in the ratio class RC(1/7) when 7·K_{n+1} ≤ K_n on the head and 7c ≤ e
  (RefRC.ref_rc with the tail bounds of RefScalar.package); the constant majorant σ = 1/7 satisfies
  (4σ)⁴ ≤ σ (256·7 ≤ 7⁴), the step hypothesis of LadderFin.ladder_end_fin. Lean 4 core only, no axioms.
-/
import ym.RefLadder
import ym.RefRC

namespace RefEnd

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- head ratios ≤ 1/7 for n < n0 -/
def endOK (H : List Nat) : Nat → Bool
  | 0 => true
  | n + 1 => endOK H n && Nat.ble (7 * HeatLadder.coN H (n + 1)) (HeatLadder.coN H n)

theorem endOK_le (H : List Nat) : ∀ n, endOK H n = true → ∀ k, k < n → 7 * HeatLadder.coN H (k + 1) ≤ HeatLadder.coN H k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h' := RefBounds.and_true' _ _ h
    cases Nat.lt_or_ge k n with
    | inl hl => exact endOK_le H n h'.1 k hl
    | inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) hg]; exact Nat.le_of_ble_eq_true h'.2

/-- x·7 ≤ y (naturals) gives x ≤ (1/7)·y -/
theorem le_seventh (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x y : R) (h : O.le (K.mul x (cN K 7)) y) :
    O.le x (K.mul (RefScalar.rat K O F 1 7) y) := by
  have p := SU2CharExp.pos_of_ge_one K O h1 h10 7 (by lib_nat_le)
  have m := RefScalar.rat_mul K O F h1 h10 1 7 (by lib_nat_le)
  rw [SU2CharExp.cN_one] at m
  refine O.pos_cancel _ _ _ p.1 p.2 (O.le_trans _ _ _ h (TripleE.le_of_eq' K O _ _ ?_))
  calc y = K.mul y K.one := by lib_ring
    _ = K.mul y (K.mul (RefScalar.rat K O F 1 7) (cN K 7)) := by rw [m]
    _ = _ := by lib_ring

/-- **the last reference is in RC(1/7)** -/
theorem end_rc (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H : List Nat) (P : Nat) (E a d c e w : Nat)
    (ha : 1 ≤ a) (hd : 1 ≤ d) (he : 1 ≤ e) (hw : 1 ≤ w) (hew : e * e = c * c + w) (hR : a * (e * e * e) ≤ c * d * w)
    (hnn : ∀ k, O.le K.zero (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) (RefScalar.rat K O F a d) E) k))
    (hNE : P + 2 ≤ E) (hend : endOK H (P + 2) = true) (h7 : 7 * c ≤ e) :
    RatioStep.RC K O (RefScalar.rat K O F 1 7)
      (RefB.refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) (RefScalar.rat K O F a d) E) := by
  have sc := RefScalar.package K O F h1 h10 a d c e w ha hd he hw hew hR
  refine RefRC.ref_rc K O F _ (P + 2) _ E _ hnn (fun n hn => ?_) (fun n _ => ?_)
  · rw [RefGood.co_head K O F H (P + 2) _ E (n + 1) hNE hn, RefGood.co_head K O F H (P + 2) _ E n hNE (Nat.le_of_lt hn)]
    refine le_seventh K O F h1 h10 _ _ ?_
    have c := SU2CharExp.cN_mono K O h1 _ _ (endOK_le H (P + 2) hend n hn)
    rw [SU2CharExp.cN_mul] at c
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) c
  · -- z ≤ ρ = c/e ≤ 1/7
    refine O.le_trans _ _ _ (sc.2.1 E n).1 ?_
    have pe := SU2CharExp.pos_of_ge_one K O h1 h10 e he
    have m7 := RefScalar.rat_mul K O F h1 h10 1 7 (by lib_nat_le)
    rw [SU2CharExp.cN_one] at m7
    have mc := RefScalar.rat_mul K O F h1 h10 c e he
    refine O.pos_cancel _ _ _ pe.1 pe.2 ?_
    rw [mc]
    -- c ≤ (1/7)e ⇐ 7c ≤ e
    have q := SU2CharExp.cN_mono K O h1 _ _ h7
    rw [SU2CharExp.cN_mul] at q
    have := le_seventh K O F h1 h10 (cN K c) (cN K e) (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) q)
    exact O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring))

/-- **the constant majorant 1/7**: (4σ)⁴ ≤ σ -/
theorem seventh_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) :
    O.le (pwR K (K.add (K.add (RefScalar.rat K O F 1 7) (RefScalar.rat K O F 1 7))
      (K.add (RefScalar.rat K O F 1 7) (RefScalar.rat K O F 1 7))) 4) (RefScalar.rat K O F 1 7) := by
  have p := SU2CharExp.pos_of_ge_one K O h1 h10 7 (by lib_nat_le)
  have m := RefScalar.rat_mul K O F h1 h10 1 7 (by lib_nat_le)
  rw [SU2CharExp.cN_one] at m
  have s0 := RefScalar.rat_nn K O F h1 h10 1 7 (by lib_nat_le)
  generalize RefScalar.rat K O F 1 7 = σ at m s0 ⊢
  rw [HeatLadder.pw4 K]
  -- multiply by 7⁴: (4σ)⁴·7⁴ = 4⁴ = 256 ≤ 7³ = 343 = σ·7⁴
  have p4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ p.1 p.1) (O.mul_nonneg _ _ p.1 p.1)
  have p4n : K.mul (K.mul (cN K 7) (cN K 7)) (K.mul (cN K 7) (cN K 7)) ≠ K.zero := fun z => by
    have z1 := O.pos_mul_eq_zero _ _ (O.mul_nonneg _ _ p.1 p.1) (fun z2 => p.2 (O.pos_mul_eq_zero _ _ p.1 p.2 z2)) z
    exact p.2 (O.pos_mul_eq_zero _ _ p.1 p.2 z1)
  refine O.pos_cancel _ _ _ p4 p4n ?_
  have eL : K.mul (K.mul (K.mul (K.add (K.add σ σ) (K.add σ σ)) (K.add (K.add σ σ) (K.add σ σ)))
      (K.mul (K.add (K.add σ σ) (K.add σ σ)) (K.add (K.add σ σ) (K.add σ σ))))
      (K.mul (K.mul (cN K 7) (cN K 7)) (K.mul (cN K 7) (cN K 7))) = cN K 256 := by
    calc _ = K.mul (cN K 256) (K.mul (K.mul (K.mul σ (cN K 7)) (K.mul σ (cN K 7))) (K.mul (K.mul σ (cN K 7)) (K.mul σ (cN K 7)))) := by
          rw [show (256 : Nat) = 4 * 4 * (4 * 4) from rfl]
          repeat rw [SU2CharExp.cN_mul]
          rw [show (4 : Nat) = 1 + 1 + (1 + 1) from rfl]
          repeat rw [cN_add]
          rw [SU2CharExp.cN_one]
          lib_ring
      _ = cN K 256 := by rw [m]; lib_ring
  have eR : K.mul σ (K.mul (K.mul (cN K 7) (cN K 7)) (K.mul (cN K 7) (cN K 7))) = cN K 343 := by
    calc _ = K.mul (K.mul σ (cN K 7)) (K.mul (cN K 7) (K.mul (cN K 7) (cN K 7))) := by lib_ring
      _ = cN K 343 := by
        rw [m, show (343 : Nat) = 7 * (7 * 7) from rfl, SU2CharExp.cN_mul, SU2CharExp.cN_mul]; lib_ring
  rw [eL, eR]
  exact SU2CharExp.cN_mono K O h1 _ _ (by decide)

end RefEnd

#print axioms RefEnd.endOK_le
#print axioms RefEnd.le_seventh
#print axioms RefEnd.end_rc
#print axioms RefEnd.seventh_step
