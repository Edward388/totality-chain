/-
  ym/VRho — T45, W-pos / G56e-4b: the ratio criterion of DiagRho from the decrease of the u gap.  For g(k) = 2k·y^(k²),
  y = Q², 0 < Q < 1, W_p(j) = Σ_{e<p} g(2e + j), ug(p, j) = W_p(j+1)² − W_p(j)W_p(j+2):
    g_small   k·(1 − y)·g(k) ≤ 2
    w_small   j·(1 − y)·W_p(j) ≤ 2p
    ug_nn     ug(p, ·) nonincreasing  ⇒  ug(p, j) ≥ 0       (ug(p, j + m) ≥ −W_p(j+m)W_p(j+m+2) → 0, Archimedean order)
    ratio     Y(i+1)·E(i) ≤ Y(i)·E(i+1):  the difference is ug(p+1, i) + vg(p, i), p = q + 1          (VGap.v_step)
    stay      **DS q (j+1) ≤ 0  ⇒  DS q (j+m+1) ≤ 0 for every m**                                      (DiagRho.stay_all)
  Lean 4 core only, no axioms.
-/
import ym.VGap
import ym.VUDec
import ym.DiagRho
import ym.HeatLR7
import ym.VTzTail

namespace VRho

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem ug_eq (y : R) (n j : Nat) : VUDec.ugap K y n j = VGap.ug K (VFourG.g K y) n j := by
  have e0 : QBinom.sumN K (fun e => VFourG.g K y (j + 2 * e)) n = VGap.W K (VFourG.g K y) n j :=
    QBinom.sumN_ext K _ _ (fun e => by show VFourG.g K y (j + 2 * e) = VFourG.g K y (2 * e + j); rw [show j + 2 * e = 2 * e + j by lib_nat]) n
  have e1 : QBinom.sumN K (fun e => VFourG.g K y (j + (2 * e + 1))) n = VGap.W K (VFourG.g K y) n (j + 1) :=
    QBinom.sumN_ext K _ _ (fun e => by
      show VFourG.g K y (j + (2 * e + 1)) = VFourG.g K y (2 * e + (j + 1)); rw [show j + (2 * e + 1) = 2 * e + (j + 1) by lib_nat]) n
  have e2 : QBinom.sumN K (fun e => VFourG.g K y (j + (2 * e + 2))) n = VGap.W K (VFourG.g K y) n (j + 2) :=
    QBinom.sumN_ext K _ _ (fun e => by
      show VFourG.g K y (j + (2 * e + 2)) = VFourG.g K y (2 * e + (j + 2)); rw [show j + (2 * e + 2) = 2 * e + (j + 2) by lib_nat]) n
  unfold VUDec.ugap VGap.ug
  rw [e0, e1, e2]

theorem g_nn (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (k : Nat) : O.le K.zero (VFourG.g K y k) :=
  O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (AreaLower.pw_nn K O y hy0 h1 _)

theorem w_nn (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (j : Nat) : ∀ p, O.le K.zero (VGap.W K (VFourG.g K y) p j)
  | 0 => O.le_refl _
  | p + 1 => HeatGoodL.add_nn K O _ _ (w_nn h1 y hy0 j p) (g_nn K O h1 y hy0 _)

/-- **k·(1 − y)·g(k) ≤ 2** -/
theorem g_small (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (k : Nat) :
    O.le (K.mul (cN K k) (K.mul (K.add K.one (K.neg y)) (VFourG.g K y k))) (cN K 2) := by
  have t := VFour.key K O h1 y hy0 hy1 1 (k * k)
  have p0 := AreaLower.pw_nn K O y hy0 h1 (k * k)
  have e1 : pwR K y 1 = y := K.one_mul y
  rw [e1, VRemI.c1] at t
  have c : O.le (K.mul K.one (K.add K.one (K.neg (pwR K y (k * k))))) K.one := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ p0 (R2aAbs.leq K O _ _ ?_)
    generalize pwR K y (k * k) = p
    lib_ring
  have s := PolyMono.mul_le_left K O (cN K 2) _ _ (B2Box.cN_nn K O h1 2) (O.le_trans _ _ _ t c)
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_))
  · unfold VFourG.g
    rw [SU2CharExp.cN_mul K 2 k, SU2CharExp.cN_mul K k k]
    generalize pwR K y (k * k) = p
    generalize cN K k = a
    generalize cN K 2 = b
    lib_ring
  · generalize cN K 2 = b
    lib_ring

/-- **j·(1 − y)·W_p(j) ≤ 2p** -/
theorem w_small (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (j : Nat) :
    ∀ p, O.le (K.mul (cN K j) (K.mul (K.add K.one (K.neg y)) (VGap.W K (VFourG.g K y) p j))) (cN K (2 * p))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.mul (cN K j) (K.mul (K.add K.one (K.neg y)) K.zero) = K.zero
      generalize cN K j = a
      lib_ring)
  | p + 1 => by
    have ih := w_small h1 y hy0 hy1 j p
    have c0 := VHPart.le_sub K O _ _ hy1
    have g0 := O.mul_nonneg _ _ c0 (g_nn K O h1 y hy0 (2 * p + j))
    have m := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 j (2 * p + j) (Nat.le_add_left _ _)) g0
    have s := O.add_le_add _ _ _ _ ih (O.le_trans _ _ _ m (g_small K O h1 y hy0 hy1 (2 * p + j)))
    rw [← SU2Char.cN_add, show 2 * p + 2 = 2 * (p + 1) by lib_nat] at s
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) s
    show K.mul (cN K j) (K.mul (K.add K.one (K.neg y)) (K.add (VGap.W K (VFourG.g K y) p j) (VFourG.g K y (2 * p + j)))) = _
    generalize VGap.W K (VFourG.g K y) p j = w
    generalize VFourG.g K y (2 * p + j) = g
    generalize cN K j = a
    lib_ring

/-- a nonincreasing sequence decreases along j ↦ j + m -/
theorem mono_add (a : Nat → R) (h : ∀ j, O.le (a (j + 1)) (a j)) (j : Nat) : ∀ m, O.le (a (j + m)) (a j)
  | 0 => O.le_refl _
  | m + 1 => O.le_trans _ _ _ (h (j + m)) (mono_add a h j m)

/-- j·(1 − y)²·(−ug(p, j)) ≤ (2p)² -/
theorem ug_low (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (p j : Nat) :
    O.le (K.mul (cN K j) (K.mul (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))) (K.neg (VGap.ug K (VFourG.g K y) p j))))
      (K.mul (cN K (2 * p)) (cN K (2 * p))) := by
  have c0 := VHPart.le_sub K O _ _ hy1
  have w0 := w_nn K O h1 y hy0 j p
  have w2 := w_nn K O h1 y hy0 (j + 2) p
  have a := w_small K O h1 y hy0 hy1 j p
  have b1 := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 1 (j + 2) (Nat.succ_le_succ (Nat.zero_le _))) (O.mul_nonneg _ _ c0 w2)
  have b := O.le_trans _ _ _ b1 (w_small K O h1 y hy0 hy1 (j + 2) p)
  rw [VRemI.c1, K.one_mul] at b
  have P0 := B2Box.cN_nn K O h1 (2 * p)
  have m1 := O.mul_le_mul_right _ _ _ a (O.mul_nonneg _ _ c0 w2)
  have m2 := PolyMono.mul_le_left K O _ _ _ P0 b
  have sq := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 j) (O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 c0) (QuatUnit.sq_nn K O (VGap.W K (VFourG.g K y) p (j + 1))))
  refine O.le_trans _ _ _ ?_ (O.le_trans _ _ _ m1 m2)
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ sq (R2aAbs.leq K O _ _ ?_)
  unfold VGap.ug
  generalize VGap.W K (VFourG.g K y) p (j + 2) = u2
  generalize VGap.W K (VFourG.g K y) p (j + 1) = u1
  generalize VGap.W K (VFourG.g K y) p j = u0
  generalize cN K j = n
  lib_ring

/-- **the u gap is nonnegative once it is nonincreasing** -/
theorem ug_nn (h1 : O.le K.zero K.one) (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (hc : K.add K.one (K.neg y) ≠ K.zero) (p : Nat)
    (hu : ∀ j, O.le (VGap.ug K (VFourG.g K y) p (j + 1)) (VGap.ug K (VFourG.g K y) p j)) (j : Nat) :
    O.le K.zero (VGap.ug K (VFourG.g K y) p j) := by
  cases O.le_total K.zero (VGap.ug K (VFourG.g K y) p j) with
  | inl h => exact h
  | inr h =>
    cases hdec (VGap.ug K (VFourG.g K y) p j) with
    | inl e => rw [e]; exact O.le_refl _
    | inr ne =>
      have c0 := VHPart.le_sub K O _ _ hy1
      have n0 : O.le K.zero (K.neg (VGap.ug K (VFourG.g K y) p j)) := by
        have t := VHPart.le_sub K O _ _ h
        rw [K.zero_add] at t
        exact t
      have nn : K.neg (VGap.ug K (VFourG.g K y) p j) ≠ K.zero := by
        intro z
        apply ne
        have e : VGap.ug K (VFourG.g K y) p j = K.neg (K.neg (VGap.ug K (VFourG.g K y) p j)) := by
          generalize VGap.ug K (VFourG.g K y) p j = u
          lib_ring
        rw [e, z]
        lib_ring
      have cc0 := O.mul_nonneg _ _ c0 c0
      have ccn := HeatLR7.nz_mul K O _ _ c0 c0 hc hc
      have ⟨m, hm⟩ := harch _ (K.mul (cN K (2 * p)) (cN K (2 * p))) (O.mul_nonneg _ _ cc0 n0) (HeatLR7.nz_mul K O _ _ cc0 n0 ccn nn)
      refine absurd ?_ hm
      have d := VThetaErr.neg_le K O _ _ (mono_add K O _ hu j m)
      have s1 := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 m (j + m) (Nat.le_add_left _ _)) (O.mul_nonneg _ _ cc0 n0)
      have s2 := PolyMono.mul_le_left K O _ _ _ (B2Box.cN_nn K O h1 (j + m)) (PolyMono.mul_le_left K O _ _ _ cc0 d)
      exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 (ug_low K O h1 y hy0 hy1 p (j + m)))

theorem ew_W (Q : R) (j n : Nat) : DiagWin.Ew K Q j n = VGap.W K (VFourG.g K (pwR K Q 2)) n j :=
  QBinom.sumN_ext K _ _ (fun e => VGap.ff_g K Q (2 * e + j)) n

/-- **the ratio criterion**: ρ = Y/E is nonincreasing -/
theorem ratio (h1 : O.le K.zero K.one) (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (Q : R) (hy0 : O.le K.zero (pwR K Q 2)) (hy1 : O.le (pwR K Q 2) K.one) (hc : K.add K.one (K.neg (pwR K Q 2)) ≠ K.zero)
    (hu : ∀ p j, O.le (VUDec.ugap K (pwR K Q 2) p (j + 1)) (VUDec.ugap K (pwR K Q 2) p j)) (q i : Nat) :
    O.le (K.mul (DiagRho.Yw K Q q (i + 1)) (DiagWin.Ew K Q i (q + 2))) (K.mul (DiagRho.Yw K Q q i) (DiagWin.Ew K Q (i + 1) (q + 2))) := by
  have hu' : ∀ p j, O.le (VGap.ug K (VFourG.g K (pwR K Q 2)) p (j + 1)) (VGap.ug K (VFourG.g K (pwR K Q 2)) p j) := by
    intro p j
    rw [← ug_eq, ← ug_eq]
    exact hu p j
  have a := ug_nn K O h1 hdec harch _ hy0 hy1 hc (q + 2) (hu' (q + 2)) i
  have b := VGap.v_step K O h1 _ hy0 hy1 (q + 1) i (hu' (q + 1) i)
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ a b) (R2aAbs.leq K O _ _ ?_)
  unfold DiagRho.Yw
  rw [ew_W, ew_W, ew_W, VGap.ff_g, VGap.ff_g]
  generalize VFourG.g K (pwR K Q 2) = f
  have w0 : VGap.W K f (q + 1 + 1) i = VGap.W K f (q + 2) i := rfl
  have w1 : VGap.W K f (q + 2) (i + 1) = K.add (VGap.W K f (q + 1) (i + 1)) (f (2 * (q + 1) + (i + 1))) := rfl
  have w2 : VGap.W K f (q + 2) (i + 2) = K.add (VGap.W K f (q + 1) (i + 2)) (f (2 * (q + 1) + (i + 2))) := rfl
  have w2' : VGap.W K f (q + 2) (i + 1 + 1) = K.add (VGap.W K f (q + 1) (i + 2)) (f (2 * (q + 1) + (i + 2))) := rfl
  have i2 : 2 * (q + 1) + (i + 1 + 1) = 2 * (q + 1) + (i + 2) := rfl
  unfold VGap.ug VGap.vg
  rw [w0, w1, w2]
  try rw [w2']
  try rw [i2]
  generalize VGap.W K f (q + 2) i = E0
  generalize VGap.W K f (q + 1) (i + 1) = a1
  generalize VGap.W K f (q + 1) (i + 2) = a2
  generalize f (2 * (q + 1) + (i + 1)) = x1
  generalize f (2 * (q + 1) + (i + 2)) = x2
  unfold SU2Char.cN
  ring_z

/-- **sign persistence of the box-step diagonal sum for every 0 < Q < 1** -/
theorem stay (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero) (hy1 : O.le (pwR K Q 2) K.one)
    (hc : K.add K.one (K.neg (pwR K Q 2)) ≠ K.zero)
    (hu : ∀ p j, O.le (VUDec.ugap K (pwR K Q 2) p (j + 1)) (VUDec.ugap K (pwR K Q 2) p j)) (q j : Nat)
    (h : O.le (DiagSum.DS K Q q (j + 1)) K.zero) (m : Nat) : O.le (DiagSum.DS K Q q (j + m + 1)) K.zero :=
  DiagRho.stay_all K O h1 h10 Q hQ0 hQne q j
    (fun m => ratio K O h1 hdec harch Q (AreaLower.pw_nn K O Q hQ0 h1 2) hy1 hc hu q (j + m + 1)) h m

end VRho

#print axioms VRho.ug_eq
#print axioms VRho.g_small
#print axioms VRho.w_small
#print axioms VRho.ug_low
#print axioms VRho.ug_nn
#print axioms VRho.ratio
#print axioms VRho.stay
