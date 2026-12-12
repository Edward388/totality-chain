/-
  ym/R2a7Zb — T45, G56e-4b5 [T1] (R2a-7h): the end factor z = w^m·q^{m²} (w = 1 − u, q = 1 − x) against the
  truncated binomial lower bounds of R2aT6, in the form used by the R2a-7 certificates:
      zfull   0 < u, 6u ≤ 1, 0 ≤ x ≤ 1, 3 ≤ m·u, m = M + 6, m² = N + 6  ⇒
              z·(L6u(u)·L6x(u, x)) ≤ 518400·u¹²       (518400 = 720²; R2aZ.zb, R2aT6.t6u, R2aT6.t6x)
  (the proof is the end-factor step of R2aWin.win_i, stated on its own; pos_add, u_le1, L6_pos copied from R2aWin).
  Lean 4 core only, no axioms.
-/
import ym.R2aT6
import ym.R2aZ
import ym.R2aPos
import ym.B2Box
import ym.NegBin
import ym.SU2CharExp
import ym.RingZ
import ym.PolyMono
import ym.N0Close
import ym.BDom

namespace R2a7Zb

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

-- copied from R2aWin (to avoid importing the cell cover)

theorem pos_add (a b : R) (ha : YMChain.Pos K O a) (hb : O.le K.zero b) : YMChain.Pos K O (K.add a b) := by
  have s := O.add_le_add _ _ _ _ ha.1 hb
  have hab : O.le K.zero (K.add a b) := O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) s
  refine ⟨hab, fun e => ha.2 ?_⟩
  have l : O.le a (K.add a b) :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ (O.le_refl a) hb)
  rw [e] at l
  exact O.le_antisymm _ _ l ha.1

theorem u_le1 (h1 : O.le K.zero K.one) (u : R) (hu0 : O.le K.zero u) (hu6 : O.le (K.mul (cN K 6) u) (cN K 1)) :
    O.le u K.one := by
  have s := O.add_le_add _ _ _ _ (O.le_refl u) (O.mul_nonneg _ _ (BDom.cnn K O h1 5) hu0)
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by unfold SU2Char.cN; ring_z)) (O.le_trans _ _ _ hu6
      (N0Close.le_eq K O _ _ (by unfold SU2Char.cN; ring_z)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem L6_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x : R) (hu : YMChain.Pos K O u)
    (hu6 : O.le (K.mul (cN K 6) u) (cN K 1)) (hx0 : O.le K.zero x) :
    YMChain.Pos K O (R2aT6.L6u K u) ∧ YMChain.Pos K O (R2aT6.L6x K u x) := by
  have hu1 := u_le1 K O h1 u hu.1 hu6
  have fu : ∀ j : Nat, j ≤ 6 → O.le K.zero (K.add (cN K 3) (K.neg (K.mul (cN K j) u))) := fun j hj =>
    BDom.subNN K O _ _ (O.le_trans _ _ _ (O.mul_le_mul_right _ _ u (SU2CharExp.cN_mono K O h1 _ _ hj) hu.1)
      (O.le_trans _ _ _ hu6 (SU2CharExp.cN_mono K O h1 1 3 (by decide))))
  have fx : ∀ j : Nat, j ≤ 6 → O.le K.zero (K.add (K.mul (cN K 9) x) (K.neg (K.mul (cN K j) (K.mul x (K.mul u u))))) := by
    intro j hj
    have a1 : O.le (K.mul (cN K j) (K.mul u u)) (cN K 1) :=
      O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring))
        (O.le_trans _ _ _ (O.mul_le_mul_right _ _ u (O.le_trans _ _ _ (O.mul_le_mul_right _ _ u (SU2CharExp.cN_mono K O h1 _ _ hj) hu.1) hu6) hu.1)
          (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by unfold SU2Char.cN; ring_z)) (O.le_trans _ _ _ hu1
            (N0Close.le_eq K O _ _ (by unfold SU2Char.cN; ring_z)))))
    have a2 : O.le (K.mul (cN K j) (K.mul u u)) (cN K 9) := O.le_trans _ _ _ a1 (SU2CharExp.cN_mono K O h1 1 9 (by decide))
    have a3 := PolyMono.mul_le_left K O x _ _ hx0 a2
    exact BDom.subNN K O _ _ (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ a3 (N0Close.le_eq K O _ _ (by lib_ring))))
  unfold R2aT6.L6u R2aT6.L6x
  exact ⟨(pos_add K O _ _ (pos_add K O _ _ (pos_add K O _ _ (pos_add K O _ _ (pos_add K O _ _ (pos_add K O _ _ (B2Box.pos_mul K O _ _ (R2aPos.cpos K O h1 h10 719) ⟨h1, h10⟩) (O.mul_nonneg _ _ (BDom.cnn K O h1 720) (O.mul_nonneg _ _ h1 (fu 0 (by decide))))) (O.mul_nonneg _ _ (BDom.cnn K O h1 360) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (fu 0 (by decide))) (fu 1 (by decide))))) (O.mul_nonneg _ _ (BDom.cnn K O h1 120) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (fu 0 (by decide))) (fu 1 (by decide))) (fu 2 (by decide))))) (O.mul_nonneg _ _ (BDom.cnn K O h1 30) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (fu 0 (by decide))) (fu 1 (by decide))) (fu 2 (by decide))) (fu 3 (by decide))))) (O.mul_nonneg _ _ (BDom.cnn K O h1 6) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (fu 0 (by decide))) (fu 1 (by decide))) (fu 2 (by decide))) (fu 3 (by decide))) (fu 4 (by decide))))) (O.mul_nonneg _ _ (BDom.cnn K O h1 1) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (fu 0 (by decide))) (fu 1 (by decide))) (fu 2 (by decide))) (fu 3 (by decide))) (fu 4 (by decide))) (fu 5 (by decide))))), (pos_add K O _ _ (pos_add K O _ _ (pos_add K O _ _ (pos_add K O _ _ (pos_add K O _ _ (pos_add K O _ _ (B2Box.pos_mul K O _ _ (R2aPos.cpos K O h1 h10 719) (B2Box.pos_mul K O _ _ ⟨h1, h10⟩ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ ⟨h1, h10⟩ hu) hu) hu) hu) hu) hu) hu) hu) hu) hu) hu) hu))) (O.mul_nonneg _ _ (BDom.cnn K O h1 720) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (fx 0 (by decide))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hu.1) hu.1) hu.1) hu.1) hu.1) hu.1) hu.1) hu.1) hu.1) hu.1)))) (O.mul_nonneg _ _ (BDom.cnn K O h1 360) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (fx 0 (by decide))) (fx 1 (by decide))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hu.1) hu.1) hu.1) hu.1) hu.1) hu.1) hu.1) hu.1)))) (O.mul_nonneg _ _ (BDom.cnn K O h1 120) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (fx 0 (by decide))) (fx 1 (by decide))) (fx 2 (by decide))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hu.1) hu.1) hu.1) hu.1) hu.1) hu.1)))) (O.mul_nonneg _ _ (BDom.cnn K O h1 30) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (fx 0 (by decide))) (fx 1 (by decide))) (fx 2 (by decide))) (fx 3 (by decide))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hu.1) hu.1) hu.1) hu.1)))) (O.mul_nonneg _ _ (BDom.cnn K O h1 6) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (fx 0 (by decide))) (fx 1 (by decide))) (fx 2 (by decide))) (fx 3 (by decide))) (fx 4 (by decide))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hu.1) hu.1)))) (O.mul_nonneg _ _ (BDom.cnn K O h1 1) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 (fx 0 (by decide))) (fx 1 (by decide))) (fx 2 (by decide))) (fx 3 (by decide))) (fx 4 (by decide))) (fx 5 (by decide))) h1)))⟩

set_option maxHeartbeats 0 in
theorem zfull (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x : R) (hu : YMChain.Pos K O u)
    (hu6 : O.le (K.mul (cN K 6) u) (cN K 1)) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (m M N : Nat)
    (hM : m = M + 6) (hN : m * m = N + 6) (ht3 : O.le (cN K 3) (K.mul (cN K m) u)) :
    O.le (K.mul (K.mul (pwR K (K.add K.one (K.neg u)) m) (pwR K (K.add K.one (K.neg x)) (m * m)))
        (K.mul (R2aT6.L6u K u) (R2aT6.L6x K u x)))
      (K.mul (cN K 518400) (pwR K u 12)) := by
  have hu0 := hu.1
  have hu1 := u_le1 K O h1 u hu0 hu6
  have hw0 : O.le K.zero (K.add K.one (K.neg u)) := BDom.subNN K O _ _ hu1
  have hz0 : O.le K.zero (K.mul (pwR K (K.add K.one (K.neg u)) m) (pwR K (K.add K.one (K.neg x)) (m * m))) :=
    O.mul_nonneg _ _ (NegBin.pw_nn K O _ hw0 h1 m) (NegBin.pw_nn K O _ (BDom.subNN K O _ _ hx1) h1 (m * m))
  have h5 : O.le K.zero (K.add (cN K 3) (K.neg (K.mul (cN K 5) u))) :=
    BDom.subNN K O _ _ (O.le_trans _ _ _ (O.mul_le_mul_right _ _ u (SU2CharExp.cN_mono K O h1 5 6 (by decide)) hu0)
      (O.le_trans _ _ _ hu6 (SU2CharExp.cN_mono K O h1 1 3 (by decide))))
  have h9 : O.le K.zero (K.add (cN K 9) (K.neg (K.mul (cN K 5) (K.mul u u)))) := by
    have a1 : O.le (K.mul (cN K 5) (K.mul u u)) (cN K 1) :=
      O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring))
        (O.le_trans _ _ _ (O.mul_le_mul_right _ _ u (O.le_trans _ _ _ (O.mul_le_mul_right _ _ u (SU2CharExp.cN_mono K O h1 5 6 (by decide)) hu0) hu6) hu0)
          (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by unfold SU2Char.cN; ring_z)) (O.le_trans _ _ _ hu1
            (N0Close.le_eq K O _ _ (by unfold SU2Char.cN; ring_z)))))
    exact BDom.subNN K O _ _ (O.le_trans _ _ _ a1 (SU2CharExp.cN_mono K O h1 1 9 (by decide)))
  have tu := R2aT6.t6u K O h1 u m hu0 h5 ht3
  have tx := R2aT6.t6x K O h1 u x m hu0 hx0 h9 ht3
  have zb := R2aZ.zb K O h1 u x hu0 hu1 hx0 hx1 M N
  rw [← hM, ← hN] at zb
  have hzT : O.le (K.mul (K.mul (pwR K (K.add K.one (K.neg u)) m) (pwR K (K.add K.one (K.neg x)) (m * m)))
      (K.mul (BinLow.T6 K (cN K m) u) (BinLow.T6 K (cN K (m * m)) x))) (cN K 518400) := by
    generalize pwR K (K.add K.one (K.neg u)) m = a at zb ⊢
    generalize pwR K (K.add K.one (K.neg x)) (m * m) = b at zb ⊢
    generalize (BinLow.T6 K (cN K m) u) = c at zb ⊢
    generalize (BinLow.T6 K (cN K (m * m)) x) = d at zb ⊢
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ zb (N0Close.le_eq K O _ _ (by unfold SU2Char.cN; ring_z)))
  obtain ⟨pu, px⟩ := L6_pos K O h1 h10 u x hu hu6 hx0
  -- L6u·L6x ≤ T6u·(u¹²·T6x)
  have pr := (R2aT6.pm K O _ _ _ _ pu.1 tu px.1 tx).1
  have s := PolyMono.mul_le_left K O _ _ _ hz0 pr
  have u12 := NegBin.pw_nn K O u hu0 h1 12
  have s2 := PolyMono.mul_le_left K O _ _ _ u12 hzT
  refine O.le_trans _ _ _ s (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_)))
  · generalize K.mul (pwR K (K.add K.one (K.neg u)) m) (pwR K (K.add K.one (K.neg x)) (m * m)) = z
    generalize BinLow.T6 K (cN K m) u = c
    generalize BinLow.T6 K (cN K (m * m)) x = d
    generalize pwR K u 12 = U
    lib_ring
  · generalize pwR K u 12 = U
    lib_ring

end R2a7Zb

#print axioms R2a7Zb.pos_add
#print axioms R2a7Zb.u_le1
#print axioms R2a7Zb.L6_pos
#print axioms R2a7Zb.zfull
