/-
  ym/VAWinBd — T45, W-pos single-ball route (W4): every Boole-6 window of A_L(L+1) read by the alternating sum
  (index j < L + 1) is bounded by one expression (S = L + 1, s = S·x):
      MA L x = S²·(710000x⁴ + s·33000x³) + 2S·(72000x³ + s·610000x³) + (1500000x³ + s·49000x²)
      mul_abs    0 ≤ a ≤ A, |r| ≤ B, 0 ≤ B  ⇒  |a·r| ≤ A·B
      awin_bd    c ≤ S, 0 ≤ 867x ≤ 1, S²x ≤ 3  ⇒  |W7 (1 − x) L c| ≤ MA L x
                 (VAW7.w7_split, VWpB7a/b/c.rw_bd with b = 1 − Z^(2c) ≤ 2cx, s = c·x ≤ S·x)
      amid       |ma| ≤ 5000x⁴, |mb| ≤ 20000x³  ⇒  |S²·ma − mb| ≤ MA L x          (the six middle windows, VAMid7)
      aall_bd    j < L + 1  ⇒  |Δ⁶(rr f)_j| ≤ MA L x
  Lean 4 core only, no axioms.
-/
import ym.VAMid7
import ym.VWpB7a
import ym.VWpB7b
import ym.VWpB7c
import ym.VWinAll
import ym.VQBig

namespace VAWinBd

open DetChain LibRing SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)

def B0 (s x : R) : R := K.add (K.mul (cN K 710000) (pw K x 4)) (K.mul s (K.mul (cN K 33000) (pw K x 3)))

def B1 (s x : R) : R := K.add (K.mul (cN K 72000) (pw K x 3)) (K.mul s (K.mul (cN K 610000) (pw K x 3)))

def B2 (s x : R) : R := K.add (K.mul (cN K 1500000) (pw K x 3)) (K.mul s (K.mul (cN K 49000) (pw K x 2)))

/-- the uniform window bound -/
def MA (L : Nat) (x : R) : R :=
  K.add (K.add (K.mul (cN K ((L + 1) * (L + 1))) (B0 K (K.mul (cN K (L + 1)) x) x))
      (K.mul (K.mul (cN K 2) (cN K (L + 1))) (B1 K (K.mul (cN K (L + 1)) x) x)))
    (B2 K (K.mul (cN K (L + 1)) x) x)

theorem lin_mono (a b s s' : R) (hb : O.le K.zero b) (h : O.le s s') :
    O.le (K.add a (K.mul s b)) (K.add a (K.mul s' b)) :=
  O.add_le_add _ _ _ _ (O.le_refl a) (O.mul_le_mul_right _ _ _ h hb)

theorem nn_add (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) := by
  have t := O.add_le_add _ _ _ _ ha hb
  rw [show K.add K.zero K.zero = K.zero by lib_ring] at t
  exact t

theorem cxn (h1 : O.le K.zero K.one) (n k : Nat) (x : R) (hx : O.le K.zero x) :
    O.le K.zero (K.mul (cN K n) (pw K x k)) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 n) (PolyBox.pw_nn K O h1 x hx k)

theorem lin_nn (h1 : O.le K.zero K.one) (n m e f : Nat) (s x : R) (hs : O.le K.zero s) (hx : O.le K.zero x) :
    O.le K.zero (K.add (K.mul (cN K n) (pw K x e)) (K.mul s (K.mul (cN K m) (pw K x f)))) :=
  nn_add K O _ _ (cxn K O h1 n e x hx) (O.mul_nonneg _ _ hs (cxn K O h1 m f x hx))

theorem mul_abs (a A r B : R) (ha0 : O.le K.zero a) (haA : O.le a A) (hB : O.le K.zero B)
    (hr : O.le (K.neg B) r ∧ O.le r B) : O.le (K.neg (K.mul A B)) (K.mul a r) ∧ O.le (K.mul a r) (K.mul A B) := by
  have aB : O.le (K.mul a B) (K.mul A B) := O.mul_le_mul_right _ _ _ haA hB
  refine ⟨?_, ?_⟩
  · have t := O.mul_le_mul_right _ _ _ hr.1 ha0
    rw [K.mul_comm (K.neg B) a, K.mul_comm r a, show K.mul a (K.neg B) = K.neg (K.mul a B) by lib_ring] at t
    exact O.le_trans _ _ _ (R2aAbs.negle K O _ _ aB) t
  · have t := O.mul_le_mul_right _ _ _ hr.2 ha0
    rw [K.mul_comm r a, K.mul_comm B a] at t
    exact O.le_trans _ _ _ t aB

/-- widen an absolute bound -/
theorem widen (r B B' : R) (h : O.le B B') (hr : O.le (K.neg B) r ∧ O.le r B) : O.le (K.neg B') r ∧ O.le r B' :=
  ⟨O.le_trans _ _ _ (R2aAbs.negle K O _ _ h) hr.1, O.le_trans _ _ _ hr.2 h⟩

theorem x_le1' (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x)
    (b1 : O.le (K.mul (cN K 867) x) (K.mul (cN K (0 + (0 + 1))) K.one)) : O.le x K.one := by
  have t := VQBig.cx_le K O h1 1 867 (by decide) x hx
  rw [show K.mul (cN K 1) x = x by unfold SU2Char.cN; ring_z] at t
  rw [show K.mul (cN K (0 + (0 + 1))) K.one = K.one by show K.mul (K.add K.one K.zero) K.one = K.one; lib_ring] at b1
  exact O.le_trans _ _ _ t b1

theorem MA_nn (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (L : Nat) : O.le K.zero (MA K L x) := by
  have hs := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (L + 1)) hx
  exact nn_add K O _ _ (nn_add K O _ _
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (lin_nn K O h1 710000 33000 4 3 _ x hs hx))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (SU2CharExp.cN_nn K O h1 _))
      (lin_nn K O h1 72000 610000 3 3 _ x hs hx)))
    (lin_nn K O h1 1500000 49000 3 2 _ x hs hx)

/-- **one backward window** -/
theorem awin_bd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (L c : Nat) (hx : O.le K.zero x)
    (b0 : O.le (K.mul (cN K 0) K.one) (K.mul (cN K 867) x)) (b1 : O.le (K.mul (cN K 867) x) (K.mul (cN K (0 + (0 + 1))) K.one))
    (hc : c ≤ L + 1) (hv : O.le (K.mul (cN K ((L + 1) * (L + 1))) x) (cN K 3)) :
    O.le (K.neg (MA K L x)) (VAW7.W7 K (K.add K.one (K.neg x)) L c)
      ∧ O.le (VAW7.W7 K (K.add K.one (K.neg x)) L c) (MA K L x) := by
  have hx1 := x_le1' K O h1 x hx b1
  have hZ0 : O.le K.zero (K.add K.one (K.neg x)) := by
    have t := O.add_le_add _ _ _ _ hx1 (O.le_refl (K.neg x))
    rw [show K.add x (K.neg x) = K.zero by lib_ring] at t
    exact t
  have hZ1 : O.le (K.add K.one (K.neg x)) K.one := by
    have t := O.add_le_add _ _ _ _ (O.le_refl K.one) (R2aAbs.negnp K O x hx)
    rw [show K.add K.one K.zero = K.one by lib_ring] at t
    exact t
  generalize hZ : K.add K.one (K.neg x) = Z at hZ0 hZ1 ⊢
  rw [VAW7.w7_split K Z L c]
  have hu1 : O.le (pw K Z (2 * c)) K.one := by
    have t := VQChunk.pw_dec K O h1 Z hZ0 hZ1 0 (2 * c)
    rw [Nat.zero_add] at t
    exact t
  have hb0 : O.le K.zero (K.add K.one (K.neg (pw K Z (2 * c)))) := by
    have t := O.add_le_add _ _ _ _ hu1 (O.le_refl (K.neg (pw K Z (2 * c))))
    rw [show K.add (pw K Z (2 * c)) (K.neg (pw K Z (2 * c))) = K.zero by lib_ring] at t
    exact t
  have hb : O.le (K.add K.one (K.neg (pw K Z (2 * c)))) (K.mul (cN K 2) (K.mul (cN K c) x)) := by
    have t := BernSub.one_sub_pw K O Z hZ0 hZ1 (2 * c)
    rw [← PHead.pw_pwR K Z (2 * c), SU2CharExp.cN_mul K 2 c] at t
    have e : K.add K.one (K.neg Z) = x := by rw [← hZ]; lib_ring
    rw [e] at t
    exact O.le_trans _ _ _ t (R2aAbs.leq K O _ _ (by lib_ring))
  have hcc : c * c ≤ (L + 1) * (L + 1) := VQBig.nat_sq_le hc
  have hc2 := O.le_trans _ _ _ (VQBig.cx_le K O h1 _ _ hcc x hx) hv
  have hs : O.le (K.mul (K.mul (cN K c) x) (K.mul (cN K c) x)) (K.mul (cN K 3) x) := by
    have t := O.mul_le_mul_right _ _ _ hc2 hx
    rw [SU2CharExp.cN_mul K c c] at t
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) t
  have hs0 : O.le K.zero (K.mul (cN K c) x) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 c) hx
  have hss : O.le (K.mul (cN K c) x) (K.mul (cN K (L + 1)) x) := VQBig.cx_le K O h1 _ _ hc x hx
  have hS0 : O.le K.zero (K.mul (cN K (L + 1)) x) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (L + 1)) hx
  have eu : K.add K.one (K.neg (K.add K.one (K.neg (pw K Z (2 * c))))) = pw K Z (2 * c) := by lib_ring
  have r0 := VWpB7a.rw_bd K O h1 h10 _ (K.mul (cN K c) x) x hb0 hb hs hs0 hx b0 b1
  have r1 := VWpB7b.rw_bd K O h1 h10 _ (K.mul (cN K c) x) x hb0 hb hs hs0 hx b0 b1
  have r2 := VWpB7c.rw_bd K O h1 h10 _ (K.mul (cN K c) x) x hb0 hb hs hs0 hx b0 b1
  rw [eu, hZ] at r0 r1 r2
  have r0' := widen K O _ _ (B0 K (K.mul (cN K (L + 1)) x) x)
    (lin_mono K O _ _ _ _ (cxn K O h1 33000 3 x hx) hss) r0
  have r1' := widen K O _ _ (B1 K (K.mul (cN K (L + 1)) x) x)
    (lin_mono K O _ _ _ _ (cxn K O h1 610000 3 x hx) hss) r1
  have r2' := widen K O _ _ (B2 K (K.mul (cN K (L + 1)) x) x)
    (lin_mono K O _ _ _ _ (cxn K O h1 49000 2 x hx) hss) r2
  -- the weights
  have hsc : O.le (cN K (c * c)) (cN K ((L + 1) * (L + 1))) := VWinAll.cN_mono K O h1 _ _ hcc
  have wa0 : O.le K.zero (K.add (cN K ((L + 1) * (L + 1))) (K.neg (cN K (c * c)))) := by
    have t := O.add_le_add _ _ _ _ hsc (O.le_refl (K.neg (cN K (c * c))))
    rw [show K.add (cN K (c * c)) (K.neg (cN K (c * c))) = K.zero by lib_ring] at t
    exact t
  have waA : O.le (K.add (cN K ((L + 1) * (L + 1))) (K.neg (cN K (c * c)))) (cN K ((L + 1) * (L + 1))) := by
    have t := O.add_le_add _ _ _ _ (O.le_refl (cN K ((L + 1) * (L + 1)))) (R2aAbs.negnp K O _ (SU2CharExp.cN_nn K O h1 (c * c)))
    rw [show K.add (cN K ((L + 1) * (L + 1))) K.zero = cN K ((L + 1) * (L + 1)) by lib_ring] at t
    exact t
  have wb0 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (SU2CharExp.cN_nn K O h1 c)
  have wbA : O.le (K.mul (cN K 2) (cN K c)) (K.mul (cN K 2) (cN K (L + 1))) := by
    have t := O.mul_le_mul_right _ _ _ (VWinAll.cN_mono K O h1 c (L + 1) hc) (SU2CharExp.cN_nn K O h1 2)
    rw [K.mul_comm (cN K c), K.mul_comm (cN K (L + 1))] at t
    exact t
  have t0 := mul_abs K O _ _ _ _ wa0 waA (lin_nn K O h1 710000 33000 4 3 _ x hS0 hx) r0'
  have t1 := VWinAll.neg_abs K O _ _ (mul_abs K O _ _ _ _ wb0 wbA (lin_nn K O h1 72000 610000 3 3 _ x hS0 hx) r1')
  have t2 := VWinAll.neg_abs K O _ _ r2'
  have tT := R2aHelp.add2 K O _ _ _ _ (R2aHelp.add2 K O _ _ _ _ t0 t1) t2
  have hq0 := PolyBox.pw_nn K O h1 Z hZ0 (c * c)
  have hq1 : O.le (pw K Z (c * c)) K.one := by
    have t := VQChunk.pw_dec K O h1 Z hZ0 hZ1 0 (c * c)
    rw [Nat.zero_add] at t
    exact t
  exact VWinBd.scale01 K O _ _ _ hq0 hq1 (MA_nn K O h1 x hx L) tT.1 tT.2

/-- **a middle window** -/
theorem amid (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (L : Nat) (ma mb : R)
    (ha : O.le (K.neg (K.mul (cN K 5000) (pw K x 4))) ma ∧ O.le ma (K.mul (cN K 5000) (pw K x 4)))
    (hb : O.le (K.neg (K.mul (cN K 20000) (pw K x 3))) mb ∧ O.le mb (K.mul (cN K 20000) (pw K x 3))) :
    O.le (K.neg (MA K L x)) (K.add (K.mul (cN K ((L + 1) * (L + 1))) ma) (K.neg mb))
      ∧ O.le (K.add (K.mul (cN K ((L + 1) * (L + 1))) ma) (K.neg mb)) (MA K L x) := by
  have hS0 : O.le K.zero (K.mul (cN K (L + 1)) x) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (L + 1)) hx
  have t0 := mul_abs K O (cN K ((L + 1) * (L + 1))) (cN K ((L + 1) * (L + 1))) _ _ (SU2CharExp.cN_nn K O h1 _) (O.le_refl _) (cxn K O h1 5000 4 x hx) ha
  have t := R2aHelp.add2 K O _ _ _ _ t0 (VWinAll.neg_abs K O _ _ hb)
  apply widen K O _ _ _ _ t
  -- S²·5000x⁴ + 20000x³ ≤ MA
  have e0 : O.le (K.mul (cN K 5000) (pw K x 4)) (B0 K (K.mul (cN K (L + 1)) x) x) := by
    have a := O.mul_le_mul_right _ _ _ (VWinAll.cN_mono K O h1 5000 710000 (by decide)) (PolyBox.pw_nn K O h1 x hx 4)
    have b := O.add_le_add _ _ _ _ a (O.mul_nonneg _ _ hS0 (cxn K O h1 33000 3 x hx))
    rw [show K.add (K.mul (cN K 5000) (pw K x 4)) K.zero = K.mul (cN K 5000) (pw K x 4) by lib_ring] at b
    exact b
  have e2 : O.le (K.mul (cN K 20000) (pw K x 3)) (B2 K (K.mul (cN K (L + 1)) x) x) := by
    have a := O.mul_le_mul_right _ _ _ (VWinAll.cN_mono K O h1 20000 1500000 (by decide)) (PolyBox.pw_nn K O h1 x hx 3)
    have b := O.add_le_add _ _ _ _ a (O.mul_nonneg _ _ hS0 (cxn K O h1 49000 2 x hx))
    rw [show K.add (K.mul (cN K 20000) (pw K x 3)) K.zero = K.mul (cN K 20000) (pw K x 3) by lib_ring] at b
    exact b
  have s0 := O.mul_le_mul_right _ _ _ e0 (SU2CharExp.cN_nn K O h1 ((L + 1) * (L + 1)))
  rw [K.mul_comm _ (cN K ((L + 1) * (L + 1))), K.mul_comm _ (cN K ((L + 1) * (L + 1)))] at s0
  have m1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (SU2CharExp.cN_nn K O h1 (L + 1)))
    (lin_nn K O h1 72000 610000 3 3 _ x hS0 hx)
  have s01 := O.add_le_add _ _ _ _ s0 m1
  rw [show K.add (K.mul (cN K ((L + 1) * (L + 1))) (K.mul (cN K 5000) (pw K x 4))) K.zero
    = K.mul (cN K ((L + 1) * (L + 1))) (K.mul (cN K 5000) (pw K x 4)) by lib_ring] at s01
  exact O.add_le_add _ _ _ _ s01 e2

/-- **all Boole-6 windows of A_L(L+1) read by the alternating sum are bounded by MA L x** -/
theorem aall_bd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (L j : Nat) (hx : O.le K.zero x)
    (b0 : O.le (K.mul (cN K 0) K.one) (K.mul (cN K 867) x)) (b1 : O.le (K.mul (cN K 867) x) (K.mul (cN K (0 + (0 + 1))) K.one))
    (hv : O.le (K.mul (cN K ((L + 1) * (L + 1))) x) (cN K 3)) (hj : j < L + 1) :
    O.le (K.neg (MA K L x)) (BooleAlt.dltK K (VFoldRev.rr K (VAW7.fA K (K.add K.one (K.neg x)) L) L) 6 j)
      ∧ O.le (BooleAlt.dltK K (VFoldRev.rr K (VAW7.fA K (K.add K.one (K.neg x)) L) L) 6 j) (MA K L x) := by
  rw [VAW7.d6_eq K (K.add K.one (K.neg x)) L j]
  cases Nat.lt_or_ge (L + 1) (j + 7) with
  | inr hge =>
    cases VQChunk.le_ex hge with
    | intro c hc =>
      rw [VAW7.win_bw K (K.add K.one (K.neg x)) L j c hc]
      have hcl : c ≤ L + 1 := by rw [hc]; exact Nat.le_add_left c (j + 7)
      exact VWinAll.neg_abs K O _ _ (awin_bd K O h1 h10 x L c hx b0 b1 hcl hv)
  | inl hlt =>
    cases VQChunk.le_ex (show j + 1 ≤ L + 1 from hj) with
    | intro r hr =>
      cases r with
      | zero =>
        rw [VAMid7.win1 K _ L j (by rw [hr])]
        exact amid K O h1 x hx L _ _ (VAMid7.absA1 K O h1 h10 x b0 b1) (VAMid7.absB1 K O h1 h10 x b0 b1)
      | succ r =>
        cases r with
        | zero =>
          rw [VAMid7.win2 K _ L j (by rw [hr])]
          exact amid K O h1 x hx L _ _ (VAMid7.absA2 K O h1 h10 x b0 b1) (VAMid7.absB2 K O h1 h10 x b0 b1)
        | succ r =>
          cases r with
          | zero =>
            rw [VAMid7.win3 K _ L j (by rw [hr])]
            exact amid K O h1 x hx L _ _ (VAMid7.absA3 K O h1 h10 x b0 b1) (VAMid7.absB3 K O h1 h10 x b0 b1)
          | succ r =>
            cases r with
            | zero =>
              rw [VAMid7.win4 K _ L j (by rw [hr])]
              exact amid K O h1 x hx L _ _ (VAMid7.absA4 K O h1 h10 x b0 b1) (VAMid7.absB4 K O h1 h10 x b0 b1)
            | succ r =>
              cases r with
              | zero =>
                rw [VAMid7.win5 K _ L j (by rw [hr])]
                exact amid K O h1 x hx L _ _ (VAMid7.absA5 K O h1 h10 x b0 b1) (VAMid7.absB5 K O h1 h10 x b0 b1)
              | succ r =>
                cases r with
                | zero =>
                  rw [VAMid7.win6 K _ L j (by rw [hr])]
                  exact amid K O h1 x hx L _ _ (VAMid7.absA6 K O h1 h10 x b0 b1) (VAMid7.absB6 K O h1 h10 x b0 b1)
                | succ r =>
                  have e : j + 1 + (r + 1 + 1 + 1 + 1 + 1 + 1) = (j + 7) + r := by lib_nat
                  rw [hr, e] at hlt
                  exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right (j + 7) r) hlt) (Nat.lt_irrefl _)

end VAWinBd

#print axioms VAWinBd.lin_mono
#print axioms VAWinBd.nn_add
#print axioms VAWinBd.cxn
#print axioms VAWinBd.lin_nn
#print axioms VAWinBd.mul_abs
#print axioms VAWinBd.widen
#print axioms VAWinBd.x_le1'
#print axioms VAWinBd.MA_nn
#print axioms VAWinBd.awin_bd
#print axioms VAWinBd.amid
#print axioms VAWinBd.aall_bd
