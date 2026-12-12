/-
  ym/PairLo — T45, G78g route (B): interval bounds for the backward VV-equality pairs. The pairs (b_k, c_k) =
  RefB.pairB r k satisfy b_{k+1} = b_k / (1 + b_k(c_k − b_k)), c_{k+1} = b_k, c_0 = 0, b_0 = r. With a scale s and
  natural-number lists Lx = 0 :: L, Hx = 0 :: H, the checks
    lower:  L_{k+1}(S² + L_k Hc − L_k²) ≤ L_k S²,  L_{k+1} Hc ≤ S²
    upper:  b S² ≤ H_{k+1}(S² + b Lc − b²) at b = L_k and b = H_k,  L_k < H_k
  (c-bounds Lc, Hc = entry k of Lx, Hx) propagate L_k ≤ b_k S ≤ H_k. Since b_k increases with k, the tail ratio of
  the reference at distance ≥ J + 1 from the end is ≥ L_J / S: a sharp lower bound (the pairs converge in a few
  steps), used for the junction of a rung instead of the end ratio r. Lean 4 core only, no axioms.
-/
import ym.RefBounds

namespace PairLo

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem mul_ne (a b : R) (ha : O.le K.zero a) (hane : a ≠ K.zero) (hbne : b ≠ K.zero) : K.mul a b ≠ K.zero :=
  fun e => hbne (O.pos_mul_eq_zero _ _ ha hane e)

/-- **one lower step** (scaled: B = b s, C = c s; den·s² = s² + BC − B²) -/
theorem lo_step (b c s den l' lb hc : R) (hs : O.le K.zero s) (hden : O.le K.zero den)
    (eden : K.mul den (K.mul s s) = K.add (K.add (K.mul s s) (K.mul (K.mul b s) (K.mul c s))) (K.neg (K.mul (K.mul b s) (K.mul b s))))
    (hl'0 : O.le K.zero l') (hlb : O.le lb (K.mul b s)) (hC : O.le (K.mul c s) hc) (hlb0 : O.le K.zero lb)
    (hchk : O.le (K.mul l' (K.add (K.add (K.mul s s) (K.mul lb hc)) (K.neg (K.mul lb lb)))) (K.mul lb (K.mul s s)))
    (hmon : O.le (K.mul l' hc) (K.mul s s)) :
    O.le (K.mul l' (K.mul den (K.mul s s))) (K.mul (K.mul b s) (K.mul s s)) := by
  rw [eden]
  -- l'(s² + BC − B²) ≤ l'(s² + B·hc − B²)
  have B0 : O.le K.zero (K.mul b s) := O.le_trans _ _ _ hlb0 hlb
  have u := O.mul_le_mul_right _ _ (K.mul l' (K.mul b s)) hC (O.mul_nonneg _ _ hl'0 B0)
  -- g(B) − g(lb) = (B − lb)(s² − l'hc + l'(B + lb)) ≥ 0
  have d0 : O.le K.zero (K.add (K.mul b s) (K.neg lb)) := by
    have := O.add_le_add _ _ _ _ hlb (O.le_refl (K.neg lb))
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have f0 : O.le K.zero (K.add (K.add (K.mul s s) (K.neg (K.mul l' hc))) (K.mul l' (K.add (K.mul b s) lb))) := by
    have x : O.le K.zero (K.add (K.mul s s) (K.neg (K.mul l' hc))) := by
      have := O.add_le_add _ _ _ _ hmon (O.le_refl (K.neg (K.mul l' hc)))
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    have y : O.le K.zero (K.mul l' (K.add (K.mul b s) lb)) := by
      have := O.add_le_add _ _ _ _ B0 hlb0
      exact O.mul_nonneg _ _ hl'0 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this)
    have := O.add_le_add _ _ _ _ x y
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this
  have P := O.mul_nonneg _ _ d0 f0
  have s1 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ hchk P)
    (O.le_refl (K.add (K.mul (K.mul b s) (K.mul s s)) (K.neg (K.add (K.mul lb (K.mul s s))
      (K.mul (K.add (K.mul b s) (K.neg lb)) (K.add (K.add (K.mul s s) (K.neg (K.mul l' hc))) (K.mul l' (K.add (K.mul b s) lb))))))))
  have s2 := O.add_le_add _ _ _ _ u (O.le_refl (K.add (K.mul l' (K.mul s s)) (K.neg (K.mul l' (K.mul (K.mul b s) (K.mul b s))))))
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ s2
    (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ s1 (TripleE.le_of_eq' K O _ _ (by lib_ring)))))

/-- **one upper step**: concave in B, checked at both ends of [lb, hb] -/
theorem hi_step (b c s den h' lb hb lc : R) (hden : O.le K.zero den)
    (eden : K.mul den (K.mul s s) = K.add (K.add (K.mul s s) (K.mul (K.mul b s) (K.mul c s))) (K.neg (K.mul (K.mul b s) (K.mul b s))))
    (hh'0 : O.le K.zero h') (hlb : O.le lb (K.mul b s)) (hhb : O.le (K.mul b s) hb) (hC : O.le lc (K.mul c s))
    (hlb0 : O.le K.zero lb) (hlt : O.le K.zero (K.add hb (K.neg lb))) (hltn : K.add hb (K.neg lb) ≠ K.zero)
    (hcl : O.le (K.mul lb (K.mul s s)) (K.mul h' (K.add (K.add (K.mul s s) (K.mul lb lc)) (K.neg (K.mul lb lb)))))
    (hch : O.le (K.mul hb (K.mul s s)) (K.mul h' (K.add (K.add (K.mul s s) (K.mul hb lc)) (K.neg (K.mul hb hb))))) :
    O.le (K.mul (K.mul b s) (K.mul s s)) (K.mul h' (K.mul den (K.mul s s))) := by
  rw [eden]
  have B0 : O.le K.zero (K.mul b s) := O.le_trans _ _ _ hlb0 hlb
  have u := O.mul_le_mul_right _ _ (K.mul h' (K.mul b s)) hC (O.mul_nonneg _ _ hh'0 B0)
  -- f(B) = h'(s² + B·lc − B²) − B s²; (hb − lb) f(B) = (hb − B) f(lb) + (B − lb) f(hb) + h'(B − lb)(hb − B)(hb − lb)
  have a0 : O.le K.zero (K.add hb (K.neg (K.mul b s))) := by
    have := O.add_le_add _ _ _ _ hhb (O.le_refl (K.neg (K.mul b s)))
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have b0 : O.le K.zero (K.add (K.mul b s) (K.neg lb)) := by
    have := O.add_le_add _ _ _ _ hlb (O.le_refl (K.neg lb))
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have fl : O.le K.zero (K.add (K.mul h' (K.add (K.add (K.mul s s) (K.mul lb lc)) (K.neg (K.mul lb lb)))) (K.neg (K.mul lb (K.mul s s)))) := by
    have := O.add_le_add _ _ _ _ hcl (O.le_refl (K.neg (K.mul lb (K.mul s s))))
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have fh : O.le K.zero (K.add (K.mul h' (K.add (K.add (K.mul s s) (K.mul hb lc)) (K.neg (K.mul hb hb)))) (K.neg (K.mul hb (K.mul s s)))) := by
    have := O.add_le_add _ _ _ _ hch (O.le_refl (K.neg (K.mul hb (K.mul s s))))
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have t1 := O.mul_nonneg _ _ a0 fl
  have t2 := O.mul_nonneg _ _ b0 fh
  have t3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hh'0 b0) a0) hlt
  have tot := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ t1 t2) t3
  -- (hb − lb)·f(B) ≥ 0, hence f(B) ≥ 0
  have fB : O.le K.zero (K.add (K.mul h' (K.add (K.add (K.mul s s) (K.mul (K.mul b s) lc)) (K.neg (K.mul (K.mul b s) (K.mul b s)))))
      (K.neg (K.mul (K.mul b s) (K.mul s s)))) := by
    refine O.pos_cancel _ _ _ hlt hltn ?_
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ tot (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have w := O.add_le_add _ _ _ _ fB (O.le_refl (K.mul (K.mul b s) (K.mul s s)))
  have u' := O.add_le_add _ _ _ _ u (O.le_refl (K.add (K.mul h' (K.mul s s)) (K.neg (K.mul h' (K.mul (K.mul b s) (K.mul b s))))))
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ w
    (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ u' (TripleE.le_of_eq' K O _ _ (by lib_ring)))))


/-! ### the natural-number interval check and its propagation -/

/-- the checks of step k (b-bounds entry k + 1, c-bounds entry k, new bounds entry k + 2) -/
def stepOK (Lx Hx : List Nat) (S k : Nat) : Bool :=
  Nat.ble (HeatLadder.coN Lx (k + 2) * (S * S + HeatLadder.coN Lx (k + 1) * HeatLadder.coN Hx k))
      (HeatLadder.coN Lx (k + 1) * (S * S) + HeatLadder.coN Lx (k + 2) * (HeatLadder.coN Lx (k + 1) * HeatLadder.coN Lx (k + 1))) &&
  Nat.ble (HeatLadder.coN Lx (k + 2) * HeatLadder.coN Hx k) (S * S) &&
  Nat.ble (HeatLadder.coN Lx (k + 1) * (S * S) + HeatLadder.coN Hx (k + 2) * (HeatLadder.coN Lx (k + 1) * HeatLadder.coN Lx (k + 1)))
      (HeatLadder.coN Hx (k + 2) * (S * S + HeatLadder.coN Lx (k + 1) * HeatLadder.coN Lx k)) &&
  Nat.ble (HeatLadder.coN Hx (k + 1) * (S * S) + HeatLadder.coN Hx (k + 2) * (HeatLadder.coN Hx (k + 1) * HeatLadder.coN Hx (k + 1)))
      (HeatLadder.coN Hx (k + 2) * (S * S + HeatLadder.coN Hx (k + 1) * HeatLadder.coN Lx k)) &&
  Nat.blt (HeatLadder.coN Lx (k + 1)) (HeatLadder.coN Hx (k + 1))

/-- all steps k < J -/
def stepsOK (Lx Hx : List Nat) (S : Nat) : Nat → Bool
  | 0 => true
  | J + 1 => stepsOK Lx Hx S J && stepOK Lx Hx S J

theorem stepsOK_le (Lx Hx : List Nat) (S : Nat) : ∀ J, stepsOK Lx Hx S J = true → ∀ k, k < J → stepOK Lx Hx S k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | J + 1, h, k, hk => by
    have h' := RefBounds.and_true' _ _ h
    cases Nat.lt_or_ge k J with
    | inl hl => exact stepsOK_le Lx Hx S J h'.1 k hl
    | inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) hg]; exact h'.2

theorem step_parts (Lx Hx : List Nat) (S k : Nat) (h : stepOK Lx Hx S k = true) :
    HeatLadder.coN Lx (k + 2) * (S * S + HeatLadder.coN Lx (k + 1) * HeatLadder.coN Hx k)
      ≤ HeatLadder.coN Lx (k + 1) * (S * S) + HeatLadder.coN Lx (k + 2) * (HeatLadder.coN Lx (k + 1) * HeatLadder.coN Lx (k + 1)) ∧
    HeatLadder.coN Lx (k + 2) * HeatLadder.coN Hx k ≤ S * S ∧
    HeatLadder.coN Lx (k + 1) * (S * S) + HeatLadder.coN Hx (k + 2) * (HeatLadder.coN Lx (k + 1) * HeatLadder.coN Lx (k + 1))
      ≤ HeatLadder.coN Hx (k + 2) * (S * S + HeatLadder.coN Lx (k + 1) * HeatLadder.coN Lx k) ∧
    HeatLadder.coN Hx (k + 1) * (S * S) + HeatLadder.coN Hx (k + 2) * (HeatLadder.coN Hx (k + 1) * HeatLadder.coN Hx (k + 1))
      ≤ HeatLadder.coN Hx (k + 2) * (S * S + HeatLadder.coN Hx (k + 1) * HeatLadder.coN Lx k) ∧
    HeatLadder.coN Lx (k + 1) < HeatLadder.coN Hx (k + 1) := by
  unfold stepOK at h
  have a1 := RefBounds.and_true' _ _ h
  have a2 := RefBounds.and_true' _ _ a1.1
  have a3 := RefBounds.and_true' _ _ a2.1
  have a4 := RefBounds.and_true' _ _ a3.1
  exact ⟨Nat.le_of_ble_eq_true a4.1, Nat.le_of_ble_eq_true a4.2, Nat.le_of_ble_eq_true a3.2, Nat.le_of_ble_eq_true a2.2,
    Nat.lt_of_succ_le (Nat.le_of_ble_eq_true a1.2)⟩

/-- cast helper: a Nat inequality x + y ≤ z (+ w) moved to the reals and rearranged -/
theorem cast_sub (h1 : O.le K.zero K.one) (x y z : Nat) (h : x ≤ z + y) :
    O.le (K.add (cN K x) (K.neg (cN K y))) (cN K z) := by
  have c := SU2CharExp.cN_mono K O h1 _ _ h
  rw [cN_add] at c
  have := O.add_le_add _ _ _ _ c (O.le_refl (K.neg (cN K y)))
  exact O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring))

/-- **propagation of the interval bounds** along the backward pairs -/
theorem pair_bounds (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r : R) (L H : List Nat) (S a d J : Nat)
    (hS : 1 ≤ S) (hra : K.mul r (cN K d) = cN K a) (hd : 1 ≤ d)
    (hb0l : HeatLadder.coN L 0 * d ≤ a * S) (hb0h : a * S ≤ HeatLadder.coN H 0 * d)
    (hdd : ∀ k, O.le K.zero (RefB.den K O F r k)) (hdn : ∀ k, RefB.den K O F r k ≠ K.zero)
    (hok : stepsOK (0 :: L) (0 :: H) S J = true) :
    ∀ k, k ≤ J →
      (O.le (cN K (HeatLadder.coN (0 :: L) (k + 1))) (K.mul (RefB.pairB K O F r k).1 (cN K S)) ∧
        O.le (K.mul (RefB.pairB K O F r k).1 (cN K S)) (cN K (HeatLadder.coN (0 :: H) (k + 1)))) ∧
      (O.le (cN K (HeatLadder.coN (0 :: L) k)) (K.mul (RefB.pairB K O F r k).2 (cN K S)) ∧
        O.le (K.mul (RefB.pairB K O F r k).2 (cN K S)) (cN K (HeatLadder.coN (0 :: H) k)))
  | 0, _ => by
    have sp := SU2CharExp.pos_of_ge_one K O h1 h10 S hS
    have dp := SU2CharExp.pos_of_ge_one K O h1 h10 d hd
    show (O.le (cN K (HeatLadder.coN L 0)) (K.mul r (cN K S)) ∧ O.le (K.mul r (cN K S)) (cN K (HeatLadder.coN H 0))) ∧
      (O.le (cN K 0) (K.mul K.zero (cN K S)) ∧ O.le (K.mul K.zero (cN K S)) (cN K 0))
    have z : K.mul K.zero (cN K S) = cN K 0 := by show K.mul K.zero (cN K S) = K.zero; lib_ring
    refine ⟨⟨?_, ?_⟩, ⟨by rw [z]; exact O.le_refl _, by rw [z]; exact O.le_refl _⟩⟩
    · refine O.pos_cancel _ _ _ dp.1 dp.2 ?_
      have c := SU2CharExp.cN_mono K O h1 _ _ hb0l
      rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, ← hra] at c
      exact O.le_trans _ _ _ c (TripleE.le_of_eq' K O _ _ (by lib_ring))
    · refine O.pos_cancel _ _ _ dp.1 dp.2 ?_
      have c := SU2CharExp.cN_mono K O h1 _ _ hb0h
      rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, ← hra] at c
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) c
  | k + 1, hk => by
    have ih := pair_bounds h1 h10 r L H S a d J hS hra hd hb0l hb0h hdd hdn hok k (Nat.le_trans (Nat.le_succ k) hk)
    have sp := SU2CharExp.pos_of_ge_one K O h1 h10 S hS
    have st := step_parts (0 :: L) (0 :: H) S k (stepsOK_le (0 :: L) (0 :: H) S J hok k (Nat.lt_of_succ_le hk))
    refine ⟨?_, ih.1⟩
    -- the new b = b_k / den_k
    have ea : (RefB.pairB K O F r (k + 1)).1 = K.mul (RefB.pairB K O F r k).1 (F.inv (RefB.den K O F r k)) := rfl
    have inv := F.mul_inv _ (hdn k)
    have eb : K.mul (K.mul (RefB.pairB K O F r (k + 1)).1 (cN K S)) (RefB.den K O F r k)
        = K.mul (RefB.pairB K O F r k).1 (cN K S) := by
      rw [ea]
      calc K.mul (K.mul (K.mul (RefB.pairB K O F r k).1 (F.inv (RefB.den K O F r k))) (cN K S)) (RefB.den K O F r k)
          = K.mul (K.mul (RefB.pairB K O F r k).1 (cN K S)) (K.mul (RefB.den K O F r k) (F.inv (RefB.den K O F r k))) := by lib_ring
        _ = _ := by rw [inv]; lib_ring
    have eden : K.mul (RefB.den K O F r k) (K.mul (cN K S) (cN K S))
        = K.add (K.add (K.mul (cN K S) (cN K S)) (K.mul (K.mul (RefB.pairB K O F r k).1 (cN K S)) (K.mul (RefB.pairB K O F r k).2 (cN K S))))
          (K.neg (K.mul (K.mul (RefB.pairB K O F r k).1 (cN K S)) (K.mul (RefB.pairB K O F r k).1 (cN K S)))) := by
      unfold RefB.den; lib_ring
    have DS := O.mul_nonneg _ _ (hdd k) (O.mul_nonneg _ _ sp.1 sp.1)
    have DSn : K.mul (RefB.den K O F r k) (K.mul (cN K S) (cN K S)) ≠ K.zero :=
      mul_ne K O _ _ (hdd k) (hdn k) (mul_ne K O _ _ sp.1 sp.2 sp.2)
    -- the checks as real inequalities
    have nn : ∀ x, O.le K.zero (cN K x) := SU2CharExp.cN_nn K O h1
    have cl := SU2CharExp.cN_mono K O h1 _ _ st.1
    repeat (first | rw [SU2CharExp.cN_mul] at cl | rw [cN_add] at cl)
    have cm := SU2CharExp.cN_mono K O h1 _ _ st.2.1
    repeat (first | rw [SU2CharExp.cN_mul] at cm | rw [cN_add] at cm)
    have cu1 := SU2CharExp.cN_mono K O h1 _ _ st.2.2.1
    repeat (first | rw [SU2CharExp.cN_mul] at cu1 | rw [cN_add] at cu1)
    have cu2 := SU2CharExp.cN_mono K O h1 _ _ st.2.2.2.1
    repeat (first | rw [SU2CharExp.cN_mul] at cu2 | rw [cN_add] at cu2)
    have clt : O.le K.zero (K.add (cN K (HeatLadder.coN (0 :: H) (k + 1))) (K.neg (cN K (HeatLadder.coN (0 :: L) (k + 1))))) := by
      have c := SU2CharExp.cN_mono K O h1 _ _ (Nat.le_of_lt st.2.2.2.2)
      have := O.add_le_add _ _ _ _ c (O.le_refl (K.neg (cN K (HeatLadder.coN (0 :: L) (k + 1)))))
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    have cltn : K.add (cN K (HeatLadder.coN (0 :: H) (k + 1))) (K.neg (cN K (HeatLadder.coN (0 :: L) (k + 1)))) ≠ K.zero := by
      obtain ⟨g, hg⟩ := LibNatSub.le_ex (show HeatLadder.coN (0 :: L) (k + 1) + 1 ≤ HeatLadder.coN (0 :: H) (k + 1) from st.2.2.2.2)
      intro e
      rw [hg, cN_add, cN_add, SU2CharExp.cN_one] at e
      have p : O.le K.one (K.add (K.add (K.add (cN K (HeatLadder.coN (0 :: L) (k + 1))) K.one) (cN K g))
          (K.neg (cN K (HeatLadder.coN (0 :: L) (k + 1))))) := by
        have := O.add_le_add _ _ _ _ (O.le_refl K.one) (nn g)
        exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
      rw [e] at p
      exact h10 (O.le_antisymm _ _ p h1)
    have hchk : O.le (K.mul (cN K (HeatLadder.coN (0 :: L) (k + 2)))
        (K.add (K.add (K.mul (cN K S) (cN K S)) (K.mul (cN K (HeatLadder.coN (0 :: L) (k + 1))) (cN K (HeatLadder.coN (0 :: H) k))))
          (K.neg (K.mul (cN K (HeatLadder.coN (0 :: L) (k + 1))) (cN K (HeatLadder.coN (0 :: L) (k + 1)))))))
        (K.mul (cN K (HeatLadder.coN (0 :: L) (k + 1))) (K.mul (cN K S) (cN K S))) := by
      have := O.add_le_add _ _ _ _ cl (O.le_refl (K.neg (K.mul (cN K (HeatLadder.coN (0 :: L) (k + 2)))
        (K.mul (cN K (HeatLadder.coN (0 :: L) (k + 1))) (cN K (HeatLadder.coN (0 :: L) (k + 1)))))))
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    have hcl : O.le (K.mul (cN K (HeatLadder.coN (0 :: L) (k + 1))) (K.mul (cN K S) (cN K S)))
        (K.mul (cN K (HeatLadder.coN (0 :: H) (k + 2)))
          (K.add (K.add (K.mul (cN K S) (cN K S)) (K.mul (cN K (HeatLadder.coN (0 :: L) (k + 1))) (cN K (HeatLadder.coN (0 :: L) k))))
            (K.neg (K.mul (cN K (HeatLadder.coN (0 :: L) (k + 1))) (cN K (HeatLadder.coN (0 :: L) (k + 1))))))) := by
      have := O.add_le_add _ _ _ _ cu1 (O.le_refl (K.neg (K.mul (cN K (HeatLadder.coN (0 :: H) (k + 2)))
        (K.mul (cN K (HeatLadder.coN (0 :: L) (k + 1))) (cN K (HeatLadder.coN (0 :: L) (k + 1)))))))
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    have hch : O.le (K.mul (cN K (HeatLadder.coN (0 :: H) (k + 1))) (K.mul (cN K S) (cN K S)))
        (K.mul (cN K (HeatLadder.coN (0 :: H) (k + 2)))
          (K.add (K.add (K.mul (cN K S) (cN K S)) (K.mul (cN K (HeatLadder.coN (0 :: H) (k + 1))) (cN K (HeatLadder.coN (0 :: L) k))))
            (K.neg (K.mul (cN K (HeatLadder.coN (0 :: H) (k + 1))) (cN K (HeatLadder.coN (0 :: H) (k + 1))))))) := by
      have := O.add_le_add _ _ _ _ cu2 (O.le_refl (K.neg (K.mul (cN K (HeatLadder.coN (0 :: H) (k + 2)))
        (K.mul (cN K (HeatLadder.coN (0 :: H) (k + 1))) (cN K (HeatLadder.coN (0 :: H) (k + 1)))))))
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    have lo := lo_step K O (RefB.pairB K O F r k).1 (RefB.pairB K O F r k).2 (cN K S) (RefB.den K O F r k) _ _ _ sp.1 (hdd k)
      eden (nn _) ih.1.1 ih.2.2 (nn _) hchk (by rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]; exact SU2CharExp.cN_mono K O h1 _ _ st.2.1)
    have hi := hi_step K O (RefB.pairB K O F r k).1 (RefB.pairB K O F r k).2 (cN K S) (RefB.den K O F r k) _ _ _ _ (hdd k)
      eden (nn _) ih.1.1 ih.1.2 ih.2.1 (nn _) clt cltn hcl hch
    show O.le (cN K (HeatLadder.coN (0 :: L) (k + 2))) (K.mul (RefB.pairB K O F r (k + 1)).1 (cN K S)) ∧
      O.le (K.mul (RefB.pairB K O F r (k + 1)).1 (cN K S)) (cN K (HeatLadder.coN (0 :: H) (k + 2)))
    constructor
    · refine O.pos_cancel _ _ _ DS DSn ?_
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ lo (TripleE.le_of_eq' K O _ _ ?_))
      rw [← eb]; lib_ring
    · refine O.pos_cancel _ _ _ DS DSn ?_
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ hi (TripleE.le_of_eq' K O _ _ (by lib_ring)))
      rw [← eb]; lib_ring

/-- **the tail ratio at distance ≥ J + 1 from the end is ≥ L_J / S** (pairs increase in k) -/
theorem z_lower (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r : R) (L H : List Nat) (S a d J : Nat)
    (hS : 1 ≤ S) (hra : K.mul r (cN K d) = cN K a) (hd : 1 ≤ d)
    (hb0l : HeatLadder.coN L 0 * d ≤ a * S) (hb0h : a * S ≤ HeatLadder.coN H 0 * d)
    (hdd : ∀ k, O.le K.zero (RefB.den K O F r k)) (hdn : ∀ k, RefB.den K O F r k ≠ K.zero)
    (hmono : ∀ k, O.le (RefB.pairB K O F r k).1 (RefB.pairB K O F r (k + 1)).1)
    (hok : stepsOK (0 :: L) (0 :: H) S J = true) (E m t : Nat) (hE : E = m + J + 1 + t) :
    O.le (cN K (HeatLadder.coN L J)) (K.mul (RefB.zB K O F r E m) (cN K S)) := by
  have pb := (pair_bounds K O F h1 h10 r L H S a d J hS hra hd hb0l hb0h hdd hdn hok J (Nat.le_refl J)).1.1
  have sp := SU2CharExp.pos_of_ge_one K O h1 h10 S hS
  have hm : m < E := by rw [hE]; show m + 1 ≤ m + J + 1 + t; lib_nat_le
  have idx : E - 1 - m = J + t := by
    rw [LibNatSub.sub_sub', hE, show m + J + 1 + t = (1 + m) + (J + t) by lib_nat]; exact LibNatSub.add_sub_l _ _
  have mono : ∀ u, O.le (RefB.pairB K O F r J).1 (RefB.pairB K O F r (J + u)).1 := fun u => by
    induction u with
    | zero => exact O.le_refl _
    | succ u ih => exact O.le_trans _ _ _ ih (hmono (J + u))
  unfold RefB.zB
  rw [if_pos hm, idx]
  exact O.le_trans _ _ _ pb (O.mul_le_mul_right _ _ _ (mono t) sp.1)

end PairLo

#print axioms PairLo.mul_ne
#print axioms PairLo.lo_step
#print axioms PairLo.hi_step
#print axioms PairLo.stepsOK_le
#print axioms PairLo.step_parts
#print axioms PairLo.cast_sub
#print axioms PairLo.pair_bounds
#print axioms PairLo.z_lower
