/-
  ym/RefGood — T45, G78g route (B): a concrete route (B) reference Mr = refL (K1 head, junction N = P + 2, end
  ratio r = a/d, last index E) is v-good and has nonincreasing a, from natural-number checks on K1 (positivity,
  head VV, the two junction VV inequalities in their worst cases, the base inequality, head a-noninc) and the
  scalar facts on r and ρ = c/e (RefDen.z_bounds). These are the conditions ref_ok2 of plan_geo2.py.
  Lean 4 core only, no axioms.
-/
import ym.RefBounds

namespace RefGood

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- every head entry ≥ 1 (indices < n) -/
def posOK (H : List Nat) : Nat → Bool
  | 0 => true
  | n + 1 => posOK H n && Nat.ble 1 (HeatLadder.coN H n)

/-- head a-noninc: H_{k+1}(k+1) ≤ H_k(k+2) for k < n -/
def anonOK (H : List Nat) : Nat → Bool
  | 0 => true
  | n + 1 => anonOK H n && Nat.ble (HeatLadder.coN H (n + 1) * (n + 1)) (HeatLadder.coN H n * (n + 2))

theorem posOK_le (H : List Nat) : ∀ n, posOK H n = true → ∀ k, k < n → 1 ≤ HeatLadder.coN H k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h' := RefBounds.and_true' _ _ h
    cases Nat.lt_or_ge k n with
    | inl hl => exact posOK_le H n h'.1 k hl
    | inr hg =>
      rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) hg]
      exact Nat.le_of_ble_eq_true h'.2

theorem anonOK_le (H : List Nat) : ∀ n, anonOK H n = true → ∀ k, k < n →
    HeatLadder.coN H (k + 1) * (k + 1) ≤ HeatLadder.coN H k * (k + 2)
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h' := RefBounds.and_true' _ _ h
    cases Nat.lt_or_ge k n with
    | inl hl => exact anonOK_le H n h'.1 k hl
    | inr hg =>
      rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) hg]
      exact Nat.le_of_ble_eq_true h'.2

/-- the head of the reference -/
theorem co_head (K1 : List Nat) (N : Nat) (r : R) (E n : Nat) (hNE : N ≤ E) (hn : n ≤ N) :
    co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N r E) n = cN K (HeatLadder.coN K1 n) := by
  rw [RefB.co_refL K O F _ N r E n (Nat.le_trans hn hNE), RefB.valB_head K O F _ N r E n hn]

/-- **the reference is v-good** -/
theorem ref_good (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (K1 : List Nat) (P : Nat) (r ρ : R) (E a d c e : Nat)
    (hPE : P + 4 ≤ E) (hr0 : O.le K.zero r) (hrn : r ≠ K.zero)
    (hdd : ∀ k, O.le K.zero (RefB.den K O F r k)) (hdn : ∀ k, RefB.den K O F r k ≠ K.zero)
    (hra : K.mul r (cN K d) = cN K a) (hd : 1 ≤ d) (hρc : K.mul ρ (cN K e) = cN K c) (he : 1 ≤ e)
    (hzb : ∀ m, O.le (RefB.zB K O F r E m) ρ ∧ O.le K.zero (RefB.zB K O F r E m) ∧ (m < E → O.le r (RefB.zB K O F r E m)))
    (hpos : posOK K1 (P + 3) = true) (hok : GeoTail.vvOK K1 P = true)
    (hj1 : (HeatLadder.coN K1 P + HeatLadder.coN K1 (P + 2)) * HeatLadder.coN K1 (P + 2) * d
      ≤ (HeatLadder.coN K1 (P + 1) * d + HeatLadder.coN K1 (P + 2) * a) * HeatLadder.coN K1 (P + 1))
    (hj2 : (HeatLadder.coN K1 (P + 1) * e + c * HeatLadder.coN K1 (P + 2)) * c * d
      ≤ HeatLadder.coN K1 (P + 2) * (e * d + c * a) * e)
    (hry : a * HeatLadder.coN K1 (P + 2) ≤ d * HeatLadder.coN K1 (P + 1))
    (hbase : HeatLadder.coN K1 1 * HeatLadder.coN K1 1 ≤ (HeatLadder.coN K1 0 + HeatLadder.coN K1 2) * HeatLadder.coN K1 0) :
    L1Full.Good K O (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) (P + 2) r E) := by
  have hNE : P + 2 ≤ E := Nat.le_trans (Nat.le_add_right _ 2) hPE
  have Y : ∀ n, n ≤ P + 2 → co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) (P + 2) r E) n
      = cN K (HeatLadder.coN K1 n) := fun n hn => co_head K O F K1 (P + 2) r E n hNE hn
  have Yn : ∀ n, O.le K.zero (cN K (HeatLadder.coN K1 n)) := fun n => SU2CharExp.cN_nn K O h1 _
  have dp := SU2CharExp.pos_of_ge_one K O h1 h10 d hd
  have ep := SU2CharExp.pos_of_ge_one K O h1 h10 e he
  -- positivity of the values
  have hpv := RefB.valB_pos K O F (fun n => cN K (HeatLadder.coN K1 n)) (P + 2) r E
    (fun n hn => SU2CharExp.pos_of_ge_one K O h1 h10 _ (posOK_le K1 (P + 3) hpos n (Nat.lt_succ_of_le hn)))
    (fun n _ hnE => ⟨(RefTail.z_pos K O F h10 r hr0 hrn hdd hdn E n).1, (RefTail.z_pos K O F h10 r hr0 hrn hdd hdn E n).2 hnE⟩)
  -- the tail values
  have t3 := RefTail.ref_ratio K O F (fun n => cN K (HeatLadder.coN K1 n)) (P + 2) r E (P + 2) (Nat.le_refl _)
  have t3' : co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) (P + 2) r E) (P + 3)
      = K.mul (RefB.zB K O F r E (P + 2)) (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) (P + 2) r E) (P + 2)) := t3
  have t4 := RefTail.ref_ratio K O F (fun n => cN K (HeatLadder.coN K1 n)) (P + 2) r E (P + 3) (Nat.le_succ _)
  refine RefB.refL_good K O F h1 K1 P r E hNE hok hdn hpv ?_ ?_ ?_
  · -- VV at P: Y₃ = z·Y₂ with r ≤ z and the check (Y₀ + Y₂)Y₂ ≤ (Y₁ + rY₂)Y₁
    unfold HalfRatio.VV
    rw [Y P (Nat.le_add_right _ 2), Y (P + 2) (Nat.le_refl _), Y (P + 1) (Nat.le_succ _), t3', Y (P + 2) (Nat.le_refl _)]
    refine RefB.junction1_list K O _ _ _ _ _ r (Yn _) (Yn _) ((hzb (P + 2)).2.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_succ _) hPE))) rfl ?_
    refine O.pos_cancel _ _ _ dp.1 dp.2 ?_
    have cn := SU2CharExp.cN_mono K O h1 _ _ hj1
    repeat (first | rw [SU2CharExp.cN_mul] at cn | rw [cN_add] at cn)
    rw [← hra] at cn
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ cn (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  · -- VV at P + 1: junction_list with b = z_{P+2}, c = z_{P+3}
    unfold HalfRatio.VV
    rw [show P + 1 + 1 = P + 2 from rfl, show P + 1 + 2 = P + 2 + 1 from rfl, show P + 1 + 3 = P + 3 + 1 from rfl,
      t4, t3', Y (P + 2) (Nat.le_refl _), Y (P + 1) (Nat.le_succ _)]
    have hend : O.le (K.mul (K.add (cN K (HeatLadder.coN K1 (P + 1))) (K.mul ρ (cN K (HeatLadder.coN K1 (P + 2))))) ρ)
        (K.mul (cN K (HeatLadder.coN K1 (P + 2))) (K.add K.one (K.mul ρ r))) := by
      have D := SU2CharExp.pos_of_ge_one K O h1 h10 (e * e * d) (Nat.mul_le_mul (Nat.mul_le_mul he he) hd)
      rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul] at D
      refine O.pos_cancel _ _ _ D.1 D.2 ?_
      have cn := SU2CharExp.cN_mono K O h1 _ _ hj2
      repeat (first | rw [SU2CharExp.cN_mul] at cn | rw [cN_add] at cn)
      rw [← hρc, ← hra] at cn
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ cn (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    have hrY : O.le (K.mul r (cN K (HeatLadder.coN K1 (P + 2)))) (cN K (HeatLadder.coN K1 (P + 1))) := by
      refine O.pos_cancel _ _ _ dp.1 dp.2 ?_
      have cn := SU2CharExp.cN_mono K O h1 _ _ hry
      rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, ← hra] at cn
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ cn (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    exact RefB.junction_list K O _ _ _ _ _ _ r ρ (Yn _) (Yn _) (hzb (P + 2)).2.1 (hzb (P + 2)).1 hr0
      ((hzb (P + 3)).2.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hPE)) hrY rfl rfl hend
  · rw [Y 1 (by lib_nat_le), Y 0 (Nat.zero_le _), Y 2 (by lib_nat_le)]
    have cn := SU2CharExp.cN_mono K O h1 _ _ hbase
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, cN_add] at cn
    exact cn

/-- **the reference has nonincreasing a** (tail ratios ≤ ρ ≤ 1) -/
theorem ref_anon (h1 : O.le K.zero K.one) (K1 : List Nat) (N : Nat) (r ρ : R) (E : Nat) (hNE : N ≤ E)
    (hρ1 : O.le ρ K.one)
    (hzb : ∀ m, O.le (RefB.zB K O F r E m) ρ ∧ O.le K.zero (RefB.zB K O F r E m))
    (hnn : ∀ k, O.le K.zero (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N r E) k))
    (han : anonOK K1 N = true) :
    FlowStep.ANoninc K O (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N r E) := by
  intro k
  cases Nat.lt_or_ge k N with
  | inl hl =>
    rw [co_head K O F K1 N r E (k + 1) hNE hl, co_head K O F K1 N r E k hNE (Nat.le_of_lt hl)]
    have cn := SU2CharExp.cN_mono K O h1 _ _ (anonOK_le K1 N han k hl)
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul] at cn
    exact cn
  | inr hg =>
    rw [RefTail.ref_ratio K O F _ N r E k hg]
    have x0 := hnn k
    have z := hzb k
    have z1 : O.le (RefB.zB K O F r E k) K.one := O.le_trans _ _ _ z.1 hρ1
    have c12 : O.le (cN K (k + 1)) (cN K (k + 2)) := SU2CharExp.cN_mono K O h1 _ _ (Nat.le_succ _)
    have u := O.mul_le_mul_right _ _ (K.mul (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N r E) k) (cN K (k + 1)))
      z1 (O.mul_nonneg _ _ x0 (SU2CharExp.cN_nn K O h1 _))
    have v := O.mul_le_mul_right _ _ (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N r E) k) c12 x0
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ u
      (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ v (TripleE.le_of_eq' K O _ _ (by lib_ring)))))

end RefGood

#print axioms RefGood.posOK_le
#print axioms RefGood.anonOK_le
#print axioms RefGood.co_head
#print axioms RefGood.ref_good
#print axioms RefGood.ref_anon
