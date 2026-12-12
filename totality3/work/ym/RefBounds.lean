/-
  ym/RefBounds — T45, G78g route (B): natural-number bounds on the first L coefficients of a concrete route (B)
  reference Mr = refL (K1 head, junction N, end ratio r, last index E). Head entries (k ≤ N) are the integers K1_k;
  tail entries satisfy K1_N·r^j ≤ Mr_{N+j} ≤ K1_N·ρ^j when every tail ratio lies in [r, ρ] (RefB.valB_ge_geo /
  valB_le_geo). With r = a/d and ρ = c/e, one Bool check per side (headLE/tailLo, headGE/tailUp) gives the hypotheses
  hle, hge of LadderRef.rung_ref for integer lists Hlo ≤ Mr ≤ Hup. Lean 4 core only, no axioms.
-/
import ym.RefDen
import ym.RungCheck
import lib.NatSub

namespace RefBounds

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-! ### natural-number checks -/

/-- Hlo_k ≤ K1_k for k < n -/
def headLE (Hlo K1 : List Nat) : Nat → Bool
  | 0 => true
  | n + 1 => headLE Hlo K1 n && Nat.ble (HeatLadder.coN Hlo n) (HeatLadder.coN K1 n)

/-- Hlo_{N+j}·d^j ≤ c·a^j for 1 ≤ j ≤ T -/
def tailLo (Hlo : List Nat) (N c a d : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => tailLo Hlo N c a d j && Nat.ble (HeatLadder.coN Hlo (N + (j + 1)) * d ^ (j + 1)) (c * a ^ (j + 1))

/-- c·a^j ≤ Hup_{N+j}·d^j for 1 ≤ j ≤ T -/
def tailUp (Hup : List Nat) (N c a d : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => tailUp Hup N c a d j && Nat.ble (c * a ^ (j + 1)) (HeatLadder.coN Hup (N + (j + 1)) * d ^ (j + 1))

theorem and_true' (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact absurd h (by intro e; cases e)
  | true => exact ⟨rfl, h⟩

theorem headLE_le (Hlo K1 : List Nat) : ∀ n, headLE Hlo K1 n = true → ∀ k, k < n →
    HeatLadder.coN Hlo k ≤ HeatLadder.coN K1 k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h' := and_true' _ _ h
    cases Nat.lt_or_ge k n with
    | inl hl => exact headLE_le Hlo K1 n h'.1 k hl
    | inr hg =>
      rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) hg]
      exact Nat.le_of_ble_eq_true h'.2

theorem tailLo_le (Hlo : List Nat) (N c a d : Nat) : ∀ T, tailLo Hlo N c a d T = true → ∀ j, j < T →
    HeatLadder.coN Hlo (N + (j + 1)) * d ^ (j + 1) ≤ c * a ^ (j + 1)
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | T + 1, h, j, hj => by
    have h' := and_true' _ _ h
    cases Nat.lt_or_ge j T with
    | inl hl => exact tailLo_le Hlo N c a d T h'.1 j hl
    | inr hg =>
      rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) hg]
      exact Nat.le_of_ble_eq_true h'.2

theorem tailUp_le (Hup : List Nat) (N c a d : Nat) : ∀ T, tailUp Hup N c a d T = true → ∀ j, j < T →
    c * a ^ (j + 1) ≤ HeatLadder.coN Hup (N + (j + 1)) * d ^ (j + 1)
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | T + 1, h, j, hj => by
    have h' := and_true' _ _ h
    cases Nat.lt_or_ge j T with
    | inl hl => exact tailUp_le Hup N c a d T h'.1 j hl
    | inr hg =>
      rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) hg]
      exact Nat.le_of_ble_eq_true h'.2

theorem coN_out : ∀ (H : List Nat) (k : Nat), H.length ≤ k → HeatLadder.coN H k = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, k + 1, h => coN_out l k (Nat.le_of_succ_le_succ h)

/-! ### real-side helpers -/

theorem pw_mul (x y : R) : ∀ n, pwR K (K.mul x y) n = K.mul (pwR K x n) (pwR K y n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pwR K (K.mul x y) n) (K.mul x y) = K.mul (K.mul (pwR K x n) x) (K.mul (pwR K y n) y)
    rw [pw_mul x y n]; lib_ring

/-- r·d = a (as reals) gives r^n·d^n = a^n -/
theorem pw_frac (r : R) (a d : Nat) (hra : K.mul r (cN K d) = cN K a) (n : Nat) :
    K.mul (pwR K r n) (cN K (d ^ n)) = cN K (a ^ n) := by
  rw [CertSound.cN_pow K d n, CertSound.cN_pow K a n, ← hra, pw_mul K r (cN K d) n]

/-- cN(d^n) ≥ 1 > 0 for d ≥ 1 -/
theorem dpow_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (d : Nat) (hd : 1 ≤ d) (n : Nat) :
    O.le K.zero (cN K (d ^ n)) ∧ cN K (d ^ n) ≠ K.zero := by
  have g : O.le K.one (cN K (d ^ n)) := by
    rw [← SU2CharExp.cN_one K]; exact SU2CharExp.cN_mono K O h1 1 _ (HeatLadder.one_le_pow d hd n)
  refine ⟨O.le_trans _ _ _ h1 g, fun e => ?_⟩
  rw [e] at g
  exact h10 (O.le_antisymm _ _ g h1)

theorem geoF_head (h : Nat → R) (N0 : Nat) (σ : R) : ∀ n, n ≤ N0 → GeoTail.geoF K h N0 σ n = h n
  | 0, _ => rfl
  | n + 1, hn => by
    show (if n + 1 ≤ N0 then h (n + 1) else K.mul σ (GeoTail.geoF K h N0 σ n)) = h (n + 1)
    rw [if_pos hn]

/-- closed form of the geometric tail -/
theorem geoF_eq (h : Nat → R) (N0 : Nat) (σ : R) : ∀ j, GeoTail.geoF K h N0 σ (N0 + j) = K.mul (pwR K σ j) (h N0)
  | 0 => by
    show GeoTail.geoF K h N0 σ N0 = K.mul K.one (h N0)
    rw [geoF_head K h N0 σ N0 (Nat.le_refl N0)]; lib_ring
  | j + 1 => by
    rw [show N0 + (j + 1) = N0 + j + 1 from rfl, GeoTail.geoF_step K h N0 σ (N0 + j) (Nat.le_add_right N0 j),
      geoF_eq h N0 σ j]
    show K.mul σ (K.mul (pwR K σ j) (h N0)) = K.mul (K.mul (pwR K σ j) σ) (h N0)
    lib_ring

/-! ### the bounds -/

/-- **lower bounds of a reference from one natural-number check per part** -/
theorem ref_lo (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (K1 Hlo : List Nat) (N : Nat) (r : R) (E L T a d : Nat)
    (hr0 : O.le K.zero r) (hra : K.mul r (cN K d) = cN K a) (hd : 1 ≤ d)
    (hz : ∀ m, N ≤ m → m < E → O.le r (RefB.zB K O F r E m))
    (hnn : ∀ k, O.le K.zero (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N r E) k))
    (hL : Hlo.length = L) (hLE : L ≤ E + 1) (hNT : L = N + 1 + T)
    (hhead : headLE Hlo K1 (N + 1) = true) (htail : tailLo Hlo N (HeatLadder.coN K1 N) a d T = true) :
    ∀ k, O.le (co K (Hlo.map (cN K)) k)
      (co K (lmap (fun j => co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N r E) j) 0 L) k) := by
  intro k
  rw [GeoTail.co_mapN K Hlo k]
  cases Nat.lt_or_ge k L with
  | inr hg =>
    rw [coN_out Hlo k (by rw [hL]; exact hg), RatioStep.co_lmap_ge K _ L 0 k hg]
    exact O.le_refl _
  | inl hl =>
    rw [RatioStep.co_lmap K _ L 0 k hl, Nat.zero_add]
    have hkE : k ≤ E := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hl hLE)
    have hnnV : ∀ n, n ≤ E → O.le K.zero (RefB.valB K O F (fun n => cN K (HeatLadder.coN K1 n)) N r E n) :=
      fun n hn => by rw [← RefB.co_refL K O F _ N r E n hn]; exact hnn n
    rw [RefB.co_refL K O F _ N r E k hkE]
    cases Nat.lt_or_ge N k with
    | inr hle =>
      rw [RefB.valB_head K O F _ N r E k hle]
      exact SU2CharExp.cN_mono K O h1 _ _ (headLE_le Hlo K1 (N + 1) hhead k (Nat.lt_succ_of_le hle))
    | inl hlt =>
      obtain ⟨j, hj⟩ := LibNatSub.le_ex (show N + 1 ≤ k from hlt)
      have hk : k = N + (j + 1) := by rw [hj]; lib_nat
      have hjT : j < T := by
        have : N + 1 + j < N + 1 + T := by rw [← hj, ← hNT]; exact hl
        exact Nat.lt_of_add_lt_add_left this
      have nat := tailLo_le Hlo N _ a d T htail j hjT
      have geo := RefB.valB_ge_geo K O F (fun n => cN K (HeatLadder.coN K1 n)) N r r E hr0 hz hnnV k hkE
      rw [hk, geoF_eq K _ N r (j + 1)] at geo
      rw [hk]
      refine O.le_trans _ _ _ ?_ geo
      have dp := dpow_pos K O h1 h10 d hd (j + 1)
      refine O.pos_cancel _ _ _ dp.1 dp.2 ?_
      have c1 := SU2CharExp.cN_mono K O h1 _ _ nat
      rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, ← pw_frac K r a d hra (j + 1)] at c1
      exact O.le_trans _ _ _ c1 (TripleE.le_of_eq' K O _ _ (by lib_ring))

/-- **upper bounds of a reference from one natural-number check per part** -/
theorem ref_up (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (K1 Hup : List Nat) (N : Nat) (r ρ : R) (E L T c e : Nat)
    (hρc : K.mul ρ (cN K e) = cN K c) (he : 1 ≤ e)
    (hz : ∀ m, N ≤ m → m < E → O.le (RefB.zB K O F r E m) ρ ∧ O.le K.zero (RefB.zB K O F r E m))
    (hnn : ∀ k, O.le K.zero (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N r E) k))
    (hL : Hup.length = L) (hLE : L ≤ E + 1) (hNT : L = N + 1 + T)
    (hhead : headLE K1 Hup (N + 1) = true) (htail : tailUp Hup N (HeatLadder.coN K1 N) c e T = true) :
    ∀ k, O.le (co K (lmap (fun j => co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N r E) j) 0 L) k)
      (co K (Hup.map (cN K)) k) := by
  intro k
  rw [GeoTail.co_mapN K Hup k]
  cases Nat.lt_or_ge k L with
  | inr hg =>
    rw [RatioStep.co_lmap_ge K _ L 0 k hg]
    exact SU2CharExp.cN_nn K O h1 _
  | inl hl =>
    rw [RatioStep.co_lmap K _ L 0 k hl, Nat.zero_add]
    have hkE : k ≤ E := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hl hLE)
    have hnnV : ∀ n, n ≤ E → O.le K.zero (RefB.valB K O F (fun n => cN K (HeatLadder.coN K1 n)) N r E n) :=
      fun n hn => by rw [← RefB.co_refL K O F _ N r E n hn]; exact hnn n
    rw [RefB.co_refL K O F _ N r E k hkE]
    cases Nat.lt_or_ge N k with
    | inr hle =>
      rw [RefB.valB_head K O F _ N r E k hle]
      exact SU2CharExp.cN_mono K O h1 _ _ (headLE_le K1 Hup (N + 1) hhead k (Nat.lt_succ_of_le hle))
    | inl hlt =>
      obtain ⟨j, hj⟩ := LibNatSub.le_ex (show N + 1 ≤ k from hlt)
      have hk : k = N + (j + 1) := by rw [hj]; lib_nat
      have hjT : j < T := by
        have : N + 1 + j < N + 1 + T := by rw [← hj, ← hNT]; exact hl
        exact Nat.lt_of_add_lt_add_left this
      have nat := tailUp_le Hup N _ c e T htail j hjT
      have geo := RefB.valB_le_geo K O F (fun n => cN K (HeatLadder.coN K1 n)) N r ρ E hz hnnV k hkE
      rw [hk, geoF_eq K _ N ρ (j + 1)] at geo
      rw [hk]
      refine O.le_trans _ _ _ geo ?_
      have dp := dpow_pos K O h1 h10 e he (j + 1)
      refine O.pos_cancel _ _ _ dp.1 dp.2 ?_
      have c1 := SU2CharExp.cN_mono K O h1 _ _ nat
      rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, ← pw_frac K ρ c e hρc (j + 1)] at c1
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) c1

end RefBounds

#print axioms RefBounds.headLE_le
#print axioms RefBounds.tailLo_le
#print axioms RefBounds.tailUp_le
#print axioms RefBounds.coN_out
#print axioms RefBounds.pw_mul
#print axioms RefBounds.pw_frac
#print axioms RefBounds.dpow_pos
#print axioms RefBounds.geoF_head
#print axioms RefBounds.geoF_eq
#print axioms RefBounds.ref_lo
#print axioms RefBounds.ref_up
