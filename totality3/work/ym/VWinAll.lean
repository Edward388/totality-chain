/-
  ym/VWinAll — T45, W-pos single-ball route (W2a): every fourth difference of the reversed α sequence read by
  the alternating sum (index j < L + 1) is bounded by one constant
      Mb L x = 15500·x³ + (L·x)·(1500·x²):
      cN_mono    a ≤ b  ⇒  cN a ≤ cN b
      all_bd     Z = 1 − x, 0 ≤ 75x ≤ 1, L²x ≤ 3, j < L + 1  ⇒  |Δ⁴(Gr Z L)_j| ≤ Mb L x
  (backward windows: VAlphaWin.win_bw + VWinBd.win_bd with c ≤ L; the four middle windows: VAlphaMid, ≤ 200x³).
  Lean 4 core only, no axioms.
-/
import ym.VWinBd
import ym.VAlphaMid
import ym.VDelta5

namespace VWinAll

open DetChain LibRing SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)

def Mb (L : Nat) (x : R) : R :=
  K.add (K.mul (cN K 15500) (pw K x 3)) (K.mul (K.mul (cN K L) x) (K.mul (cN K 1500) (pw K x 2)))

theorem cN_mono (h1 : O.le K.zero K.one) (a b : Nat) (h : a ≤ b) : O.le (cN K a) (cN K b) := by
  cases VQChunk.le_ex h with
  | intro j hj =>
    rw [hj, SU2Char.cN_add K a j]
    have t := O.add_le_add _ _ _ _ (O.le_refl (cN K a)) (SU2CharExp.cN_nn K O h1 j)
    rw [show K.add (cN K a) K.zero = cN K a by lib_ring] at t
    exact t

theorem Mb_mono (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (c L : Nat) (h : c ≤ L) :
    O.le (Mb K c x) (Mb K L x) := by
  unfold Mb
  have t1 := O.mul_le_mul_right _ _ _ (cN_mono K O h1 c L h) hx
  have t2 := O.mul_le_mul_right _ _ _ t1 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1500) (PolyBox.pw_nn K O h1 x hx 2))
  exact O.add_le_add _ _ _ _ (O.le_refl _) t2

theorem mid_M (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (L : Nat) (m : R)
    (h : O.le (K.neg (K.mul (cN K 200) (pw K x 3))) m ∧ O.le m (K.mul (cN K 200) (pw K x 3))) :
    O.le (K.neg (Mb K L x)) m ∧ O.le m (Mb K L x) := by
  have a := O.mul_le_mul_right _ _ _ (cN_mono K O h1 200 15500 (by decide)) (PolyBox.pw_nn K O h1 x hx 3)
  have b := O.add_le_add _ _ _ _ a (O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 L) hx)
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1500) (PolyBox.pw_nn K O h1 x hx 2)))
  rw [show K.add (K.mul (cN K 200) (pw K x 3)) K.zero = K.mul (cN K 200) (pw K x 3) by lib_ring] at b
  have hM : O.le (K.mul (cN K 200) (pw K x 3)) (Mb K L x) := b
  exact ⟨O.le_trans _ _ _ (R2aAbs.negle K O _ _ hM) h.1, O.le_trans _ _ _ h.2 hM⟩

theorem neg_abs (M d : R) (h : O.le (K.neg M) d ∧ O.le d M) : O.le (K.neg M) (K.neg d) ∧ O.le (K.neg d) M := by
  refine ⟨R2aAbs.negle K O _ _ h.2, ?_⟩
  have t := R2aAbs.negle K O _ _ h.1
  rw [show K.neg (K.neg M) = M by lib_ring] at t
  exact t

/-- **all windows read by the alternating sum are bounded by Mb L x** -/
theorem all_bd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (L j : Nat) (hx : O.le K.zero x)
    (b0 : O.le (K.mul (cN K 0) K.one) (K.mul (cN K 75) x)) (b1 : O.le (K.mul (cN K 75) x) (K.mul (cN K (0 + (0 + 1))) K.one))
    (hL2 : O.le (K.mul (cN K (L * L)) x) (cN K 3)) (hj : j < L + 1) :
    O.le (K.neg (Mb K L x)) (BooleAlt.dltK K (VAlphaRev.Gr K (K.add K.one (K.neg x)) L) 4 j)
      ∧ O.le (BooleAlt.dltK K (VAlphaRev.Gr K (K.add K.one (K.neg x)) L) 4 j) (Mb K L x) := by
  rw [VDelta5.d4_eq K (K.add K.one (K.neg x)) L j]
  cases Nat.lt_or_ge (L + 1) (j + 5) with
  | inr hge =>
    cases VQChunk.le_ex hge with
    | intro c hc =>
      rw [VAlphaWin.win_bw K (K.add K.one (K.neg x)) L j c hc]
      have h2 : L + 1 = c + (j + 4) + 1 := by rw [hc]; lib_nat
      have hL' : L = c + (j + 4) := Nat.succ.inj h2
      have hcl : c ≤ L := by rw [hL']; exact Nat.le_add_right c (j + 4)
      have hcc : c * c ≤ L * L := by
        rw [hL', show (c + (j + 4)) * (c + (j + 4)) = c * c + ((2 * c + (j + 4)) * (j + 4)) by lib_nat]
        exact Nat.le_add_right _ _
      have hc2 := O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (cN_mono K O h1 _ _ hcc) hx) hL2
      have w := VWinBd.win_bd K O h1 h10 x c hx b0 b1 hc2
      have w' := neg_abs K O _ _ w
      have hm := Mb_mono K O h1 x hx c L hcl
      unfold Mb at hm
      exact ⟨O.le_trans _ _ _ (R2aAbs.negle K O _ _ hm) w'.1, O.le_trans _ _ _ w'.2 hm⟩
  | inl hlt =>
    cases VQChunk.le_ex (show j + 1 ≤ L + 1 from hj) with
    | intro r hr =>
      cases r with
      | zero =>
        rw [VAlphaMid.win1 K _ L j (by rw [hr])]
        exact mid_M K O h1 x hx L _ (VAlphaMid.abs1 K O h1 h10 x b0 b1)
      | succ r =>
        cases r with
        | zero =>
          rw [VAlphaMid.win2 K _ L j (by rw [hr])]
          exact mid_M K O h1 x hx L _ (VAlphaMid.abs2 K O h1 h10 x b0 b1)
        | succ r =>
          cases r with
          | zero =>
            rw [VAlphaMid.win3 K _ L j (by rw [hr])]
            exact mid_M K O h1 x hx L _ (VAlphaMid.abs3 K O h1 h10 x b0 b1)
          | succ r =>
            cases r with
            | zero =>
              rw [VAlphaMid.win4 K _ L j (by rw [hr])]
              exact mid_M K O h1 x hx L _ (VAlphaMid.abs4 K O h1 h10 x b0 b1)
            | succ r =>
              have e : j + 1 + (r + 1 + 1 + 1 + 1) = (j + 5) + r := by lib_nat
              rw [hr, e] at hlt
              exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right (j + 5) r) hlt) (Nat.lt_irrefl _)

end VWinAll

#print axioms VWinAll.cN_mono
#print axioms VWinAll.Mb_mono
#print axioms VWinAll.mid_M
#print axioms VWinAll.neg_abs
#print axioms VWinAll.all_bd
