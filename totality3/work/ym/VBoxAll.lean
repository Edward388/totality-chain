/-
  ym/VBoxAll — T45, G78m 6f-A′-2f for every 0 < Q < 1: the box steps of the heat-lr difference change sign at most once, so
  the box inequality holds at every truncation length L as soon as it holds for all large L.  (DiagAsmE / DiagAsmO had this
  for 20Q ≤ 19.)  With F(k) = 2k·Q^(2k²), W_p(j) = Σ_{e<p} F(2e + j):
    ewz_eq   EWz z m = A·[W_{m+1}(z+1) + W_{m+2}(z+1)] − B·W_{m+1}(z+2)          (even n, switching range)
    ds_eq    DS q j  = A·[W_{q+1}(j+1) + W_{q+2}(j+1)] − B·W_{q+2}(j)            (even n, full range)
    ewo_eq   EWo z j = M·W_{j+1}(z+1) − b·[W_j(z+2) + W_{j+1}(z+2)]              (odd n, switching range)
    od_eq    OD p i  = M·W_{p+1}(i+2) − b·[W_{p+1}(i+1) + W_{p+2}(i+1)]          (odd n, full range)
  Every sign persistence is one ratio comparison, and the comparisons are sums of
    ug(p, j) ≥ 0,  vg(p, j) ≥ 0   (VRho, VGap)   and   W_{p+1}(j+1)² − W_{p+2}(j)·W_p(j+2) = ug(p+1, j) + F(j)F(j+2p+2)   (w3).
    boxE_all, boxO_all   **(∀ d, 0 ≤ Box(J + d)) ⇒ ∀ L, 0 ≤ Box(L)**
    lr_even_all, lr_odd_all   the heat-lr inequality at every L from its eventual form
  The only input is the decrease of the u gap (hypothesis hu; VUDecAll.dec).  Lean 4 core only, no axioms.
-/
import ym.VRho
import ym.DiagLR

namespace VBoxAll

open YMChain LinkIntegral SU2Char DiagStep DiagOdd DiagBox DiagOddBox DiagSwE DiagSwOE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the facts on F used below -/
structure UV (f : Nat → R) : Prop where
  u : ∀ p j, O.le K.zero (VGap.ug K f p j)
  v : ∀ p j, O.le K.zero (VGap.vg K f p j)
  f0 : f 0 = K.zero
  nn : ∀ k, O.le K.zero (f k)
  ne : ∀ k, f (k + 1) ≠ K.zero

section gen
variable (f : Nat → R) (H : UV K O f)
include H

theorem w_nn (j : Nat) : ∀ p, O.le K.zero (VGap.W K f p j)
  | 0 => O.le_refl _
  | p + 1 => HeatGoodL.add_nn K O _ _ (w_nn j p) (H.nn _)

theorem w_ne (p j : Nat) : VGap.W K f (p + 1) (j + 1) ≠ K.zero :=
  DiagRho.add_ne K O _ _ (w_nn K O f H _ p) (H.nn _) (H.ne (2 * p + j))

theorem w_ne0 (p : Nat) : VGap.W K f (p + 2) 0 ≠ K.zero :=
  DiagRho.add_ne K O _ _ (w_nn K O f H _ (p + 1)) (H.nn _) (H.ne (2 * p + 1))

theorem w_zero (p : Nat) : VGap.W K f (p + 1) 0 = VGap.W K f p 2 := by
  rw [VGap.W_first K f p 0, H.f0, K.zero_add]

/-- **W_{p+1}(j+1)² − W_{p+2}(j)·W_p(j+2) = ug(p+1, j) + f(j)·f(2(p+1)+j) ≥ 0** -/
theorem w3 (p j : Nat) : O.le K.zero (K.add (K.mul (VGap.W K f (p + 1) (j + 1)) (VGap.W K f (p + 1) (j + 1)))
    (K.neg (K.mul (VGap.W K f (p + 2) j) (VGap.W K f p (j + 2))))) := by
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (H.u (p + 1) j) (O.mul_nonneg _ _ (H.nn j) (H.nn (2 * (p + 1) + j)))) (R2aAbs.leq K O _ _ ?_)
  have a : VGap.W K f (p + 2) j = K.add (VGap.W K f (p + 1) j) (f (2 * (p + 1) + j)) := rfl
  have b : VGap.W K f (p + 1) (j + 2) = K.add (VGap.W K f p (j + 2)) (f (2 * (p + 1) + j)) := by
    rw [show 2 * (p + 1) + j = 2 * p + (j + 2) by lib_nat]
    rfl
  unfold VGap.ug
  rw [a, b, VGap.W_first K f p j]
  generalize VGap.W K f (p + 1) (j + 1) = c
  generalize VGap.W K f p (j + 2) = w
  generalize f (2 * (p + 1) + j) = x
  generalize f j = y
  lib_ring

/-- even n, switching range -/
theorem cE1 (p J : Nat) : O.le (K.mul (K.add (VGap.W K f (p + 1) J) (VGap.W K f (p + 2) J)) (VGap.W K f p (J + 2)))
    (K.mul (K.add (VGap.W K f p (J + 1)) (VGap.W K f (p + 1) (J + 1))) (VGap.W K f (p + 1) (J + 1))) := by
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (H.v p J) (w3 K O f H p J)) (R2aAbs.leq K O _ _ ?_)
  unfold VGap.vg
  generalize VGap.W K f (p + 1) (J + 1) = a
  generalize VGap.W K f (p + 2) J = b
  generalize VGap.W K f p (J + 2) = c
  generalize VGap.W K f (p + 1) J = d
  generalize VGap.W K f p (J + 1) = e
  lib_ring

/-- even n, full range -/
theorem cE2 (p j : Nat) : O.le (K.mul (K.add (VGap.W K f p (j + 2)) (VGap.W K f (p + 1) (j + 2))) (VGap.W K f (p + 1) j))
    (K.mul (K.add (VGap.W K f p (j + 1)) (VGap.W K f (p + 1) (j + 1))) (VGap.W K f (p + 1) (j + 1))) := by
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (H.v p j) (H.u (p + 1) j)) (R2aAbs.leq K O _ _ ?_)
  unfold VGap.vg VGap.ug
  generalize VGap.W K f (p + 1) (j + 1) = a
  generalize VGap.W K f (p + 1) (j + 2) = b
  generalize VGap.W K f p (j + 2) = c
  generalize VGap.W K f (p + 1) j = d
  generalize VGap.W K f p (j + 1) = e
  lib_ring

/-- odd n, switching range -/
theorem cO1 (p J : Nat) : O.le (K.mul (VGap.W K f (p + 2) J) (K.add (VGap.W K f p (J + 2)) (VGap.W K f (p + 1) (J + 2))))
    (K.mul (VGap.W K f (p + 1) (J + 1)) (K.add (VGap.W K f (p + 1) (J + 1)) (VGap.W K f (p + 2) (J + 1)))) := by
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (H.v (p + 1) J) (w3 K O f H p J)) (R2aAbs.leq K O _ _ ?_)
  unfold VGap.vg
  have e : VGap.W K f (p + 1 + 1) = VGap.W K f (p + 2) := rfl
  rw [e]
  generalize VGap.W K f (p + 1) (J + 1) = a
  generalize VGap.W K f (p + 2) J = b
  generalize VGap.W K f p (J + 2) = c
  generalize VGap.W K f (p + 2) (J + 1) = d
  generalize VGap.W K f (p + 1) (J + 2) = e
  lib_ring

/-- odd n, full range -/
theorem cO2 (p j : Nat) : O.le (K.mul (VGap.W K f p (j + 2)) (K.add (VGap.W K f p j) (VGap.W K f (p + 1) j)))
    (K.mul (VGap.W K f p (j + 1)) (K.add (VGap.W K f p (j + 1)) (VGap.W K f (p + 1) (j + 1)))) := by
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (H.v p j) (H.u p j)) (R2aAbs.leq K O _ _ ?_)
  unfold VGap.vg VGap.ug
  generalize VGap.W K f (p + 1) (j + 1) = a
  generalize VGap.W K f p j = b
  generalize VGap.W K f p (j + 2) = c
  generalize VGap.W K f (p + 1) j = d
  generalize VGap.W K f p (j + 1) = e
  lib_ring

end gen

theorem td_w (Q M B : R) (z m : Nat) : QBinom.sumN K (fun e => Td K Q M B (z + 2 * e + 2)) m
    = K.add (K.mul M (VGap.W K (FF K Q) m (z + 3))) (K.neg (K.mul B (VGap.W K (FF K Q) m (z + 2)))) := by
  rw [QBinom.sumN_ext K (fun e => Td K Q M B (z + 2 * e + 2)) (fun e => Td K Q M B (2 * e + (z + 2)))
    (fun e => by show Td K Q M B (z + 2 * e + 2) = Td K Q M B (2 * e + (z + 2)); rw [show z + 2 * e + 2 = 2 * e + (z + 2) by lib_nat]) m]
  exact DiagWin.td_sum K Q M B (z + 2) m

theorem ewz_eq (Q : R) (z m : Nat) : EWz K Q z m
    = K.add (K.mul (DiagSum.Ap K Q (z + m + 1)) (K.add (VGap.W K (FF K Q) (m + 1) (z + 1)) (VGap.W K (FF K Q) (m + 2) (z + 1))))
        (K.neg (K.mul (Bp K (z + m + 1)) (VGap.W K (FF K Q) (m + 1) (z + 2)))) := by
  have w1 : VGap.W K (FF K Q) (m + 2) (z + 1) = K.add (VGap.W K (FF K Q) (m + 1) (z + 1)) (FF K Q (z + 2 * m + 2 + 1)) := by
    rw [show z + 2 * m + 2 + 1 = 2 * (m + 1) + (z + 1) by lib_nat]
    rfl
  have w2 : VGap.W K (FF K Q) (m + 1) (z + 2) = K.add (VGap.W K (FF K Q) m (z + 2)) (FF K Q (z + 2 * m + 2)) := by
    rw [show z + 2 * m + 2 = 2 * m + (z + 2) by lib_nat]
    rfl
  have mp : Mp K Q (z + m + 1) = K.mul (cN K 2) (DiagSum.Ap K Q (z + m + 1)) := rfl
  unfold EWz
  rw [td_w, w1, w2, VGap.W_first K (FF K Q) m (z + 1), mp]
  have i3 : z + 1 + 2 = z + 3 := rfl
  rw [i3]
  unfold Td
  generalize DiagSum.Ap K Q (z + m + 1) = A
  generalize Bp K (z + m + 1) = B
  generalize VGap.W K (FF K Q) m (z + 3) = a
  generalize VGap.W K (FF K Q) m (z + 2) = b
  generalize FF K Q (z + 1) = x
  generalize FF K Q (z + 2 * m + 2 + 1) = y
  generalize FF K Q (z + 2 * m + 2) = t
  unfold SU2Char.cN
  ring_z

theorem ds_eq (Q : R) (q j : Nat) : DiagSum.DS K Q q j
    = K.add (K.mul (DiagSum.Ap K Q (q + 1)) (K.add (VGap.W K (FF K Q) (q + 1) (j + 1)) (VGap.W K (FF K Q) (q + 2) (j + 1))))
        (K.neg (K.mul (Bp K (q + 1)) (VGap.W K (FF K Q) (q + 2) j))) := by
  have e0 : DiagWin.Ew K Q (j + 1) (q + 2) = VGap.W K (FF K Q) (q + 2) (j + 1) := rfl
  have e1 : DiagWin.Ew K Q j (q + 2) = VGap.W K (FF K Q) (q + 2) j := rfl
  have w1 : VGap.W K (FF K Q) (q + 2) (j + 1) = K.add (VGap.W K (FF K Q) (q + 1) (j + 1)) (FF K Q (2 * (q + 1) + (j + 1))) := rfl
  rw [DiagRho.ds_eq]
  unfold DiagRho.Yw
  rw [e0, e1, w1]
  generalize DiagSum.Ap K Q (q + 1) = A
  generalize Bp K (q + 1) = B
  generalize VGap.W K (FF K Q) (q + 1) (j + 1) = a
  generalize VGap.W K (FF K Q) (q + 2) j = b
  generalize FF K Q (2 * (q + 1) + (j + 1)) = x
  unfold SU2Char.cN
  ring_z

theorem ewo_eq (Q : R) (z j : Nat) : EWo K Q z j
    = K.add (K.mul (Modd K Q (z + j)) (VGap.W K (FF K Q) (j + 1) (z + 1)))
        (K.neg (K.mul (cN K (2 * (z + j) + 2)) (K.add (VGap.W K (FF K Q) j (z + 2)) (VGap.W K (FF K Q) (j + 1) (z + 2))))) := by
  have w2 : VGap.W K (FF K Q) (j + 1) (z + 2) = K.add (VGap.W K (FF K Q) j (z + 2)) (FF K Q (z + 2 * j + 1 + 1)) := by
    rw [show z + 2 * j + 1 + 1 = 2 * j + (z + 2) by lib_nat]
    rfl
  have bo : Bodd K (z + j) = K.mul (cN K 2) (cN K (2 * (z + j) + 2)) := SU2CharExp.cN_mul K 2 _
  unfold EWo
  rw [td_w, w2, VGap.W_first K (FF K Q) j (z + 1), bo]
  have i3 : z + 1 + 2 = z + 3 := rfl
  rw [i3]
  generalize Modd K Q (z + j) = M
  generalize cN K (2 * (z + j) + 2) = B
  generalize VGap.W K (FF K Q) j (z + 3) = a
  generalize VGap.W K (FF K Q) j (z + 2) = b
  generalize FF K Q (z + 1) = x
  generalize FF K Q (z + 2 * j + 1 + 1) = y
  unfold SU2Char.cN
  ring_z

theorem od_eq (Q : R) (p i : Nat) : OD K Q p i
    = K.add (K.mul (Modd K Q p) (VGap.W K (FF K Q) (p + 1) (i + 2)))
        (K.neg (K.mul (cN K (2 * p + 2)) (K.add (VGap.W K (FF K Q) (p + 1) (i + 1)) (VGap.W K (FF K Q) (p + 2) (i + 1))))) := by
  have w2 : VGap.W K (FF K Q) (p + 2) (i + 1) = K.add (VGap.W K (FF K Q) (p + 1) (i + 1)) (FF K Q (2 * (p + 1) + i + 1)) := rfl
  have bo : Bodd K p = K.mul (cN K 2) (cN K (2 * p + 2)) := SU2CharExp.cN_mul K 2 _
  have s : QBinom.sumN K (fun e => Td K Q (Modd K Q p) (Bodd K p) (2 * e + i + 1)) (p + 1)
      = K.add (K.mul (Modd K Q p) (VGap.W K (FF K Q) (p + 1) (i + 2))) (K.neg (K.mul (Bodd K p) (VGap.W K (FF K Q) (p + 1) (i + 1)))) :=
    DiagWin.td_sum K Q (Modd K Q p) (Bodd K p) (i + 1) (p + 1)
  unfold OD
  rw [s, w2, bo]
  generalize Modd K Q p = M
  generalize cN K (2 * p + 2) = B
  generalize VGap.W K (FF K Q) (p + 1) (i + 2) = a
  generalize VGap.W K (FF K Q) (p + 1) (i + 1) = b
  generalize FF K Q (2 * (p + 1) + i + 1) = y
  unfold SU2Char.cN
  ring_z

section box
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero) (H : UV K O (FF K Q))

include h1 hQ0 in
theorem ap_nn (p : Nat) : O.le K.zero (DiagSum.Ap K Q p) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)

include h1 hQ0 in
theorem modd_nn (p : Nat) : O.le K.zero (Modd K Q p) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))

include h1 hQ0 H in
theorem swE (z m : Nat) (h : O.le (EWz K Q (z + 1) m) K.zero) : O.le (EWz K Q z (m + 1)) K.zero := by
  rw [ewz_eq] at h ⊢
  rw [show z + 1 + m + 1 = z + (m + 1) + 1 by lib_nat] at h
  exact DiagRho.step_abs K O _ _ _ _ _ _ (ap_nn K O h1 Q hQ0 _) (w_nn K O _ H _ _) (w_ne K O _ H m (z + 2)) (w_nn K O _ H _ _)
    (cE1 K O _ H (m + 1) (z + 1)) h

include h1 hQ0 H in
theorem trE (q : Nat) (h : O.le (EWz K Q 0 q) K.zero) : O.le (DiagSum.DS K Q q 1) K.zero := by
  rw [ewz_eq] at h
  rw [ds_eq]
  have e : VGap.W K (FF K Q) (q + 1) (0 + 2) = VGap.W K (FF K Q) (q + 2) 0 := (w_zero K O _ H (q + 1)).symm
  rw [e, show 0 + q + 1 = q + 1 by lib_nat] at h
  exact DiagRho.step_abs K O _ _ _ _ _ _ (ap_nn K O h1 Q hQ0 _) (w_nn K O _ H _ _) (w_ne0 K O _ H q) (w_nn K O _ H _ _)
    (cE2 K O _ H (q + 1) 0) h

include h1 hQ0 H in
theorem dsE (q j : Nat) (h : O.le (DiagSum.DS K Q q (j + 1)) K.zero) : O.le (DiagSum.DS K Q q (j + 2)) K.zero := by
  rw [ds_eq] at h ⊢
  exact DiagRho.step_abs K O _ _ _ _ _ _ (ap_nn K O h1 Q hQ0 _) (w_nn K O _ H _ _) (w_ne K O _ H (q + 1) j) (w_nn K O _ H _ _)
    (cE2 K O _ H (q + 1) (j + 1)) h

include h1 hQ0 H in
theorem swO (z j : Nat) (h : O.le (EWo K Q (z + 1) j) K.zero) : O.le (EWo K Q z (j + 1)) K.zero := by
  rw [ewo_eq] at h ⊢
  rw [show z + 1 + j = z + (j + 1) by lib_nat] at h
  exact DiagRho.step_abs K O _ _ _ _ _ _ (modd_nn K O h1 Q hQ0 _) (HeatGoodL.add_nn K O _ _ (w_nn K O _ H _ _) (w_nn K O _ H _ _))
    (DiagRho.add_ne K O _ _ (w_nn K O _ H _ _) (w_nn K O _ H _ _) (w_ne K O _ H j (z + 2)))
    (HeatGoodL.add_nn K O _ _ (w_nn K O _ H _ _) (w_nn K O _ H _ _)) (cO1 K O _ H j (z + 1)) h

include h1 hQ0 H in
theorem trO (j : Nat) (h : O.le (EWo K Q 0 j) K.zero) : O.le (OD K Q j 0) K.zero := by
  rw [ewo_eq] at h
  rw [od_eq]
  have e0 : VGap.W K (FF K Q) j (0 + 2) = VGap.W K (FF K Q) (j + 1) 0 := (w_zero K O _ H j).symm
  have e1 : VGap.W K (FF K Q) (j + 1) (0 + 2) = VGap.W K (FF K Q) (j + 2) 0 := (w_zero K O _ H (j + 1)).symm
  rw [e0, e1, Nat.zero_add] at h
  exact DiagRho.step_abs K O _ _ _ _ _ _ (modd_nn K O h1 Q hQ0 _) (HeatGoodL.add_nn K O _ _ (w_nn K O _ H _ _) (w_nn K O _ H _ _))
    (DiagRho.add_ne K O _ _ (w_nn K O _ H _ _) (w_nn K O _ H _ _) (w_ne0 K O _ H j))
    (HeatGoodL.add_nn K O _ _ (w_nn K O _ H _ _) (w_nn K O _ H _ _)) (cO2 K O _ H (j + 1) 0) h

include h1 hQ0 H in
theorem odO (p i : Nat) (h : O.le (OD K Q p i) K.zero) : O.le (OD K Q p (i + 1)) K.zero := by
  rw [od_eq] at h ⊢
  exact DiagRho.step_abs K O _ _ _ _ _ _ (modd_nn K O h1 Q hQ0 _) (HeatGoodL.add_nn K O _ _ (w_nn K O _ H _ _) (w_nn K O _ H _ _))
    (DiagRho.add_ne K O _ _ (w_nn K O _ H _ _) (w_nn K O _ H _ _) (w_ne K O _ H (p + 1) i))
    (HeatGoodL.add_nn K O _ _ (w_nn K O _ H _ _) (w_nn K O _ H _ _)) (cO2 K O _ H (p + 1) (i + 1)) h

include h1 h10 hQ0 hQne H in
theorem persE (q k : Nat) (h : O.le (Unimodal.step K (fun k => BoxE K Q q (q + 2 + k)) k) K.zero) :
    O.le (Unimodal.step K (fun k => BoxE K Q q (q + 2 + k)) (k + 1)) K.zero := by
  have ffn := fun n => ff_nn K O h1 Q hQ0 n
  have ffne := fun n => DiagSum.ff_ne K O h1 h10 Q hQ0 hQne n
  cases DiagAsmO.trich (q + 1) k with
  | inl hc =>
    obtain ⟨a, ha⟩ := hc
    have hq : q = k + 1 + a := Nat.succ.inj (show q + 1 = k + 1 + a + 1 by rw [← ha]; lib_nat)
    subst hq
    have e0 := DiagAsmE.incAE K Q (a + 1) k
    have e1 := DiagAsmE.incAE K Q a (k + 1)
    rw [show a + 1 + k = k + 1 + a by lib_nat] at e0
    rw [show a + (k + 1) = k + 1 + a by lib_nat] at e1
    rw [DiagAsmO.step_eq K (fun j => BoxE K Q (k + 1 + a) (k + 1 + a + 2 + j)) k _ _ e0] at h
    rw [DiagAsmO.step_eq K (fun j => BoxE K Q (k + 1 + a) (k + 1 + a + 2 + j)) (k + 1) _ _ e1]
    exact DiagAsmO.of_neg K O _ _ (ffn _) (swE K O h1 Q hQ0 H a k (DiagAsmO.neg_of K O _ _ (ffn _) (ffne _) h))
  | inr hc =>
    cases hc with
    | inl hc =>
      have hk : k = q := Nat.succ.inj hc
      subst hk
      have e0 := DiagAsmE.incAE K Q 0 k
      have e1 := DiagAsmE.incBE K Q k 0
      rw [Nat.zero_add] at e0
      have i0 : k + 1 + 0 = k + 1 := rfl
      rw [i0] at e1
      rw [DiagAsmO.step_eq K (fun j => BoxE K Q k (k + 2 + j)) k _ _ e0] at h
      rw [DiagAsmO.step_eq K (fun j => BoxE K Q k (k + 2 + j)) (k + 1) _ _ e1]
      exact DiagAsmO.of_neg K O _ _ (ffn _) (trE K O h1 Q hQ0 H k (DiagAsmO.neg_of K O _ _ (ffn _) (ffne _) h))
    | inr hc =>
      obtain ⟨i, hi⟩ := hc
      subst hi
      have e0 := DiagAsmE.incBE K Q q i
      have e1 := DiagAsmE.incBE K Q q (i + 1)
      have i1 : q + 1 + (i + 1) = q + 1 + i + 1 := rfl
      rw [i1] at e1
      rw [DiagAsmO.step_eq K (fun j => BoxE K Q q (q + 2 + j)) (q + 1 + i) _ _ e0] at h
      rw [DiagAsmO.step_eq K (fun j => BoxE K Q q (q + 2 + j)) (q + 1 + i + 1) _ _ e1]
      exact DiagAsmO.of_neg K O _ _ (ffn _) (dsE K O h1 Q hQ0 H q i (DiagAsmO.neg_of K O _ _ (ffn _) (ffne _) h))

include h1 h10 hQ0 hQne H in
/-- **even n: the box inequality at every L from its eventual form** -/
theorem boxE_all (q J : Nat) (hJ : ∀ d, O.le K.zero (BoxE K Q q (J + d))) : ∀ L, O.le K.zero (BoxE K Q q L) := by
  have all := Unimodal.nn_all K O (fun k => BoxE K Q q (q + 2 + k)) (DiagAsmE.boxE_first K O h1 Q hQ0 q)
    (fun k h => persE K O h1 h10 Q hQ0 hQne H q k h) J (fun d => by
      show O.le K.zero (BoxE K Q q (q + 2 + (J + d)))
      rw [show q + 2 + (J + d) = J + (q + 2 + d) by lib_nat]; exact hJ _)
  intro L
  cases DiagAsmO.split2 q L with
  | inl h => rw [DiagAsmE.boxE_zero K Q q L h]; exact O.le_refl _
  | inr h => obtain ⟨k, hk⟩ := h; rw [hk]; exact all k

include h1 h10 hQ0 hQne H in
theorem persO (p k : Nat) (h : O.le (Unimodal.step K (fun k => BoxO K Q p (p + 2 + k)) k) K.zero) :
    O.le (Unimodal.step K (fun k => BoxO K Q p (p + 2 + k)) (k + 1)) K.zero := by
  have ffn := fun n => ff_nn K O h1 Q hQ0 n
  have ffne := fun n => DiagSum.ff_ne K O h1 h10 Q hQ0 hQne n
  cases DiagAsmO.trich p k with
  | inl hc =>
    obtain ⟨a, ha⟩ := hc
    subst ha
    have e0 := DiagAsmO.incA K Q (a + 1) k
    have e1 := DiagAsmO.incA K Q a (k + 1)
    rw [show a + 1 + (k + 1) = k + 2 + a by lib_nat] at e0
    rw [show a + (k + 1 + 1) = k + 2 + a by lib_nat] at e1
    rw [DiagAsmO.step_eq K (fun j => BoxO K Q (k + 2 + a) (k + 2 + a + 2 + j)) k _ _ e0] at h
    rw [DiagAsmO.step_eq K (fun j => BoxO K Q (k + 2 + a) (k + 2 + a + 2 + j)) (k + 1) _ _ e1]
    exact DiagAsmO.of_neg K O _ _ (ffn _) (swO K O h1 Q hQ0 H a (k + 1) (DiagAsmO.neg_of K O _ _ (ffn _) (ffne _) h))
  | inr hc =>
    cases hc with
    | inl hc =>
      subst hc
      have e0 := DiagAsmO.incA K Q 0 k
      rw [show 0 + (k + 1) = k + 1 by lib_nat] at e0
      have e1 := DiagAsmO.incB K Q (k + 1) 0
      rw [show k + 1 + 0 = k + 1 by lib_nat] at e1
      rw [DiagAsmO.step_eq K (fun j => BoxO K Q (k + 1) (k + 1 + 2 + j)) k _ _ e0] at h
      rw [DiagAsmO.step_eq K (fun j => BoxO K Q (k + 1) (k + 1 + 2 + j)) (k + 1) _ _ e1]
      exact DiagAsmO.of_neg K O _ _ (ffn _) (trO K O h1 Q hQ0 H (k + 1) (DiagAsmO.neg_of K O _ _ (ffn _) (ffne _) h))
    | inr hc =>
      obtain ⟨i, hi⟩ := hc
      subst hi
      have e0 := DiagAsmO.incB K Q p i
      have e1 := DiagAsmO.incB K Q p (i + 1)
      rw [show p + (i + 1) = p + i + 1 by lib_nat] at e1
      rw [DiagAsmO.step_eq K (fun j => BoxO K Q p (p + 2 + j)) (p + i) _ _ e0] at h
      rw [DiagAsmO.step_eq K (fun j => BoxO K Q p (p + 2 + j)) (p + i + 1) _ _ e1]
      exact DiagAsmO.of_neg K O _ _ (ffn _) (odO K O h1 Q hQ0 H p i (DiagAsmO.neg_of K O _ _ (ffn _) (ffne _) h))

include h1 h10 hQ0 hQne H in
/-- **odd n: the box inequality at every L from its eventual form** -/
theorem boxO_all (hQ1 : O.le Q K.one) (p J : Nat) (hJ : ∀ d, O.le K.zero (BoxO K Q p (J + d))) : ∀ L, O.le K.zero (BoxO K Q p L) := by
  have T0 : O.le K.zero (BoxO K Q p (p + 2 + 0)) := by
    have e : BoxO K Q p (p + 2 + 0) = K.add (BoxO K Q p (p + 1)) (K.mul (FF K Q (p + 2)) (EWo K Q p 0)) := swo_step K Q p 0
    rw [e, DiagAsmO.boxO_zero K Q p (p + 1) (Nat.le_refl _)]
    exact O.le_trans _ _ _ (O.mul_nonneg _ _ (ff_nn K O h1 Q hQ0 _) (DiagAsmO.ewo0_nn K O h1 Q hQ0 hQ1 p))
      (N0Close.le_eq K O _ _ (by generalize K.mul (FF K Q (p + 2)) (EWo K Q p 0) = w; lib_ring))
  have all := Unimodal.nn_all K O (fun k => BoxO K Q p (p + 2 + k)) T0 (fun k h => persO K O h1 h10 Q hQ0 hQne H p k h) J (fun d => by
      show O.le K.zero (BoxO K Q p (p + 2 + (J + d)))
      rw [show p + 2 + (J + d) = J + (p + 2 + d) by lib_nat]; exact hJ _)
  intro L
  cases DiagAsmO.split2 p L with
  | inl h => rw [DiagAsmO.boxO_zero K Q p L h]; exact O.le_refl _
  | inr h => obtain ⟨k, hk⟩ := h; rw [hk]; exact all k

end box

/-- **the facts on F(k) = 2k·Q^(2k²) from the decrease of the u gap** -/
theorem uv (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero) (hy1 : O.le (pwR K Q 2) K.one)
    (hc : K.add K.one (K.neg (pwR K Q 2)) ≠ K.zero)
    (hu : ∀ p j, O.le (VUDec.ugap K (pwR K Q 2) p (j + 1)) (VUDec.ugap K (pwR K Q 2) p j)) : UV K O (FF K Q) := by
  have hy0 := AreaLower.pw_nn K O Q hQ0 h1 2
  have e : ∀ p j, VGap.W K (FF K Q) p j = VGap.W K (VFourG.g K (pwR K Q 2)) p j := fun p j => VRho.ew_W K Q j p
  have hu' : ∀ p j, O.le (VGap.ug K (VFourG.g K (pwR K Q 2)) p (j + 1)) (VGap.ug K (VFourG.g K (pwR K Q 2)) p j) := by
    intro p j
    rw [← VRho.ug_eq, ← VRho.ug_eq]
    exact hu p j
  refine ⟨?_, ?_, ?_, fun k => ff_nn K O h1 Q hQ0 k, fun k => DiagSum.ff_ne K O h1 h10 Q hQ0 hQne k⟩
  · intro p j
    unfold VGap.ug
    rw [e, e, e]
    exact VRho.ug_nn K O h1 hdec harch _ hy0 hy1 hc p (hu' p) j
  · intro p j
    unfold VGap.vg
    rw [e, e, e, e]
    exact VGap.v_step K O h1 _ hy0 hy1 p j (hu' p j)
  · show K.mul K.zero (pwR K Q (2 * 0 * 0)) = K.zero
    generalize pwR K Q (2 * 0 * 0) = a
    lib_ring

open HeatR MigdalCone

/-- **even n = 2(q + 1): heat-lr at every L from its eventual form** -/
theorem lr_even_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (H : UV K O (FF K Q)) (q J : Nat) (hJ : ∀ d, O.le K.zero (BoxE K Q q (J + d))) (L : Nat) :
    O.le (K.mul (cN K (2 * (q + 1) + 1)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (q + 1) + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (q + 1))) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q (q + 1) L, HeatAsmG.cgc_oddG K Q (q + 1) L]
  apply ThetaLow.le_of_sub K O
  refine O.le_trans _ _ _ (boxE_all K O h1 h10 Q hQ0 hQne H q J hJ L) (N0Close.le_eq K O _ _ ?_)
  rfl

/-- **odd n = 2p + 1: heat-lr at every L from its eventual form** -/
theorem lr_odd_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (H : UV K O (FF K Q)) (p J : Nat) (hJ : ∀ d, O.le K.zero (BoxO K Q p (J + d))) (L : Nat) :
    O.le (K.mul (cN K (2 * p + 2)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (p + 1))) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q (p + 1) L, HeatAsmG.cgc_oddG K Q p L]
  apply ThetaLow.le_of_sub K O
  refine O.le_trans _ _ _ (boxO_all K O h1 h10 Q hQ0 hQne H hQ1 p J hJ L) (N0Close.le_eq K O _ _ ?_)
  rfl

end VBoxAll

#print axioms VBoxAll.w3
#print axioms VBoxAll.ewz_eq
#print axioms VBoxAll.ds_eq
#print axioms VBoxAll.ewo_eq
#print axioms VBoxAll.od_eq
#print axioms VBoxAll.persE
#print axioms VBoxAll.boxE_all
#print axioms VBoxAll.persO
#print axioms VBoxAll.boxO_all
#print axioms VBoxAll.uv
#print axioms VBoxAll.lr_even_all
#print axioms VBoxAll.lr_odd_all
