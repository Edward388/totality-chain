/-
  ym/DiagSwOE — T45, G78m 6f-A′-2f, odd n = 2p + 1 (p = z + j): the box steps while the diagonals switch on,
  L = z + 2j + 1 = p + 1 + j ≤ 2p + 1.  The positive and the negative diagonals c ≤ j gain one term each:
    pos_swo, neg_swo, pos_zeroO, neg_zeroO   one diagonal at the step L → L + 1
    swo_step    BoxO(L+1) = BoxO L + FF(L+1)·EWo z j,
                EWo z j = −(2p+2)FF(L+1) + Σ_{e<j} Td(Modd p, Bodd p; z+2e+2) + Modd p·FF(z+1)
    swo_cross   FF N · EWo z (j+1) ≤ FF(N+1) · EWo (z+1) j,   N = z + 2j + 3, j ≥ 1   (20Q ≤ 19)
    tr_cross    FF N · OD p 0 ≤ FF(N+1) · EWo 0 p,   N = 2p + 2, p ≥ 1   (into the full range of DiagOddBox)
    swo_pers, tr_pers   the sign is kept
  Lean 4 core only, no axioms.
-/
import ym.DiagSwOLC
import ym.DiagOddBox

namespace DiagSwOE

open YMChain LinkIntegral SU2Char HeatR HeatCg DiagStep DiagSum DiagOdd DiagOddBox

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pos_swo (Q : R) (p L z c e : Nat) (hp : p = z + (c + e)) (hL : L = z + 2 * (c + e) + 1) :
    posO K Q p (L + 1) c
      = K.add (posO K Q p L c) (mulS K (2 * c + 1) (K.mul (FF K Q (L + 1)) (FF K Q (z + 1 + 2 * e)))) := by
  subst hL; subst hp
  unfold posO
  have r0 : z + 2 * (c + e) + 1 - (z + (c + e) + c + 1) = e := by
    rw [show z + 2 * (c + e) + 1 = (z + (c + e) + c + 1) + e by lib_nat]; exact LibNatSub.add_sub_l _ _
  have r1 : z + 2 * (c + e) + 1 + 1 - (z + (c + e) + c + 1) = e + 1 := by
    rw [show z + 2 * (c + e) + 1 + 1 = (z + (c + e) + c + 1) + (e + 1) by lib_nat]; exact LibNatSub.add_sub_l _ _
  rw [r0, r1]
  show mulS K (2 * c + 1) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (z + (c + e)) + 3 + 2 * t) (2 * c + 1)) e)
      (wgt K Q (2 * (z + (c + e)) + 3 + 2 * e) (2 * c + 1))) = _
  rw [HeatLRPair.mulS_add K, show 2 * (z + (c + e)) + 3 + 2 * e = (2 * c + 1) + 2 * (z + 1 + 2 * e) by lib_nat,
    DiagBox.wgt_ff K Q (2 * c + 1) (z + 1 + 2 * e),
    show 2 * c + 1 + (z + 1 + 2 * e) = z + 2 * (c + e) + 1 + 1 by lib_nat]

theorem neg_swo (Q : R) (p L z c e : Nat) (hp : p = z + (c + e)) (hL : L = z + 2 * (c + e) + 1) :
    negO K Q p (L + 1) c
      = K.add (negO K Q p L c) (mulS K (2 * c) (K.mul (FF K Q (L + 1)) (FF K Q (z + 2 + 2 * e)))) := by
  subst hL; subst hp
  unfold negO
  have r0 : z + 2 * (c + e) + 1 - (z + (c + e) + 1 + c) = e := by
    rw [show z + 2 * (c + e) + 1 = (z + (c + e) + 1 + c) + e by lib_nat]; exact LibNatSub.add_sub_l _ _
  have r1 : z + 2 * (c + e) + 1 + 1 - (z + (c + e) + 1 + c) = e + 1 := by
    rw [show z + 2 * (c + e) + 1 + 1 = (z + (c + e) + 1 + c) + (e + 1) by lib_nat]; exact LibNatSub.add_sub_l _ _
  rw [r0, r1]
  show mulS K (2 * c) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (z + (c + e) + 1) + 2 + 2 * t) (2 * c)) e)
      (wgt K Q (2 * (z + (c + e) + 1) + 2 + 2 * e) (2 * c))) = _
  rw [HeatLRPair.mulS_add K, show 2 * (z + (c + e) + 1) + 2 + 2 * e = 2 * c + 2 * (z + 2 + 2 * e) by lib_nat,
    DiagBox.wgt_ff K Q (2 * c) (z + 2 + 2 * e),
    show 2 * c + (z + 2 + 2 * e) = z + 2 * (c + e) + 1 + 1 by lib_nat]

theorem pos_zeroO (Q : R) (p L c : Nat) (h : L + 1 ≤ p + c + 1) : posO K Q p (L + 1) c = posO K Q p L c := by
  unfold posO
  rw [LibNatSub.sub_eq_zero h, LibNatSub.sub_eq_zero (Nat.le_trans (Nat.le_succ L) h)]

theorem neg_zeroO (Q : R) (p L c : Nat) (h : L + 1 ≤ p + 1 + c) : negO K Q p (L + 1) c = negO K Q p L c := by
  unfold negO
  rw [LibNatSub.sub_eq_zero h, LibNatSub.sub_eq_zero (Nat.le_trans (Nat.le_succ L) h)]

def EWo (Q : R) (z j : Nat) : R :=
  K.add (K.neg (K.mul (cN K (2 * (z + j) + 2)) (FF K Q (z + 2 * j + 1 + 1))))
    (K.add (QBinom.sumN K (fun e => Td K Q (Modd K Q (z + j)) (Bodd K (z + j)) (z + 2 * e + 2)) j)
      (K.mul (Modd K Q (z + j)) (FF K Q (z + 1))))

theorem swo_step (Q : R) (z j : Nat) :
    BoxO K Q (z + j) (z + 2 * j + 1 + 1)
      = K.add (BoxO K Q (z + j) (z + 2 * j + 1)) (K.mul (FF K Q (z + 2 * j + 1 + 1)) (EWo K Q z j)) := by
  have hP : QBinom.sumN K (posO K Q (z + j) (z + 2 * j + 1 + 1)) (z + j + 1)
      = K.add (QBinom.sumN K (posO K Q (z + j) (z + 2 * j + 1)) (z + j + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (z + 2 * j + 1 + 1))
            (FF K Q (z + 1 + 2 * (j - c))))) (j + 1)) := by
    rw [show z + j + 1 = (j + 1) + z by lib_nat, ThetaDup4.sumN_split K _ (j + 1) z,
      ThetaDup4.sumN_split K _ (j + 1) z]
    have hA : QBinom.sumN K (posO K Q (z + j) (z + 2 * j + 1 + 1)) (j + 1)
        = K.add (QBinom.sumN K (posO K Q (z + j) (z + 2 * j + 1)) (j + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (z + 2 * j + 1 + 1))
            (FF K Q (z + 1 + 2 * (j - c))))) (j + 1)) := by
      rw [← QBinom.sumN_add]
      exact ThetaDup3.sumN_ext_lt K _ _ (j + 1) (fun c hc => by
        have hce := LibNatSub.add_sub_of_le (Nat.le_of_lt_succ hc)
        exact pos_swo K Q (z + j) (z + 2 * j + 1) z c (j - c) (by rw [hce]) (by rw [hce]))
    have hZ : QBinom.sumN K (fun i => posO K Q (z + j) (z + 2 * j + 1 + 1) (j + 1 + i)) z
        = QBinom.sumN K (fun i => posO K Q (z + j) (z + 2 * j + 1) (j + 1 + i)) z :=
      ThetaDup3.sumN_ext_lt K _ _ z (fun i _ => pos_zeroO K Q (z + j) (z + 2 * j + 1) (j + 1 + i) (by lib_nat_le))
    rw [hA, hZ]
    generalize QBinom.sumN K (posO K Q (z + j) (z + 2 * j + 1)) (j + 1) = a
    generalize QBinom.sumN K (fun i => posO K Q (z + j) (z + 2 * j + 1) (j + 1 + i)) z = b
    generalize QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (z + 2 * j + 1 + 1))
      (FF K Q (z + 1 + 2 * (j - c))))) (j + 1) = d
    lib_ring
  have hN : QBinom.sumN K (negO K Q (z + j) (z + 2 * j + 1 + 1)) (z + j + 1 + 1)
      = K.add (QBinom.sumN K (negO K Q (z + j) (z + 2 * j + 1)) (z + j + 1 + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (z + 2 * j + 1 + 1))
            (FF K Q (z + 2 + 2 * (j - c))))) (j + 1)) := by
    rw [show z + j + 1 + 1 = (j + 1) + (z + 1) by lib_nat, ThetaDup4.sumN_split K _ (j + 1) (z + 1),
      ThetaDup4.sumN_split K _ (j + 1) (z + 1)]
    have hA : QBinom.sumN K (negO K Q (z + j) (z + 2 * j + 1 + 1)) (j + 1)
        = K.add (QBinom.sumN K (negO K Q (z + j) (z + 2 * j + 1)) (j + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (z + 2 * j + 1 + 1))
            (FF K Q (z + 2 + 2 * (j - c))))) (j + 1)) := by
      rw [← QBinom.sumN_add]
      exact ThetaDup3.sumN_ext_lt K _ _ (j + 1) (fun c hc => by
        have hce := LibNatSub.add_sub_of_le (Nat.le_of_lt_succ hc)
        exact neg_swo K Q (z + j) (z + 2 * j + 1) z c (j - c) (by rw [hce]) (by rw [hce]))
    have hZ : QBinom.sumN K (fun i => negO K Q (z + j) (z + 2 * j + 1 + 1) (j + 1 + i)) (z + 1)
        = QBinom.sumN K (fun i => negO K Q (z + j) (z + 2 * j + 1) (j + 1 + i)) (z + 1) :=
      ThetaDup3.sumN_ext_lt K _ _ (z + 1) (fun i _ =>
        neg_zeroO K Q (z + j) (z + 2 * j + 1) (j + 1 + i) (by lib_nat_le))
    rw [hA, hZ]
    generalize QBinom.sumN K (negO K Q (z + j) (z + 2 * j + 1)) (j + 1) = a
    generalize QBinom.sumN K (fun i => negO K Q (z + j) (z + 2 * j + 1) (j + 1 + i)) (z + 1) = b
    generalize QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (z + 2 * j + 1 + 1))
      (FF K Q (z + 2 + 2 * (j - c))))) (j + 1) = d
    lib_ring
  -- the increments in the e-indexing
  have hrP : QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (z + 2 * j + 1 + 1))
        (FF K Q (z + 1 + 2 * (j - c))))) (j + 1)
      = QBinom.sumN K (fun e => K.mul (cN K 2) (K.mul (FF K Q (z + 2 * j + 1 + 1)) (FF K Q (z + 1 + 2 * e))))
          (j + 1) :=
    ThetaDup4.sumN_rev K _ _ (j + 1) (fun c e hce => by
      have hp : c + e = j := Nat.succ.inj hce
      have : j - c = e := by rw [← hp]; exact LibNatSub.add_sub_l _ _
      show mulS K (2 * c + 1) _ = _
      rw [HeatLRPair.mulS_two K (2 * c), this])
  have hIP : QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (z + 2 * j + 1 + 1))
        (FF K Q (z + 1 + 2 * (j - c))))) (j + 1)
      = K.mul (cN K 2) (K.mul (FF K Q (z + 2 * j + 1 + 1))
          (QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * e)) (j + 1))) := by
    rw [hrP, QBinom.sumN_mul, QBinom.sumN_mul]
  have hrN : QBinom.sumN K (fun c => mulS K (2 * (c + 1)) (K.mul (FF K Q (z + 2 * j + 1 + 1))
        (FF K Q (z + 2 + 2 * (j - (c + 1)))))) j
      = QBinom.sumN K (fun e => K.mul (cN K 2) (K.mul (FF K Q (z + 2 * j + 1 + 1)) (FF K Q (z + 2 + 2 * e)))) j :=
    ThetaDup4.sumN_rev K _ _ j (fun c e hce => by
      have : j - (c + 1) = e := by
        rw [show j = (c + 1) + e by rw [← hce]; lib_nat]; exact LibNatSub.add_sub_l _ _
      show mulS K (2 * c + 1 + 1) _ = _
      rw [HeatLRPair.mulS_two K (2 * c + 1), this])
  have hIN : QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (z + 2 * j + 1 + 1))
        (FF K Q (z + 2 + 2 * (j - c))))) (j + 1)
      = K.add (K.mul (FF K Q (z + 2 * j + 1 + 1)) (FF K Q (z + 2 * j + 1 + 1)))
          (K.mul (cN K 2) (K.mul (FF K Q (z + 2 * j + 1 + 1))
            (QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) j))) := by
    rw [QBinom.sumN_shift K _ j, hrN, QBinom.sumN_mul, QBinom.sumN_mul]
    show K.add (K.mul (FF K Q (z + 2 * j + 1 + 1)) (FF K Q (z + 2 + 2 * (j - 0)))) _ = _
    rw [show z + 2 + 2 * (j - 0) = z + 2 * j + 1 + 1 by show z + 2 + 2 * j = z + 2 * j + 1 + 1; lib_nat]
  have hEW : EWo K Q z j
      = K.add (K.add (K.neg (K.mul (cN K (2 * (z + j) + 2)) (FF K Q (z + 2 * j + 1 + 1))))
            (K.mul (Modd K Q (z + j)) (QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * e)) (j + 1))))
          (K.neg (K.mul (Bodd K (z + j)) (QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) j))) := by
    unfold EWo Td
    rw [QBinom.sumN_add, QBinom.sumN_mul, DiagBox.sumN_negmul K, QBinom.sumN_shift K (fun e => FF K Q (z + 1 + 2 * e)) j]
    have e1 : QBinom.sumN K (fun e => FF K Q (z + 2 * e + 2 + 1)) j
        = QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * (e + 1))) j :=
      ThetaDup3.sumN_ext_lt K _ _ j (fun e _ => by rw [show z + 2 * e + 2 + 1 = z + 1 + 2 * (e + 1) by lib_nat])
    have e2 : QBinom.sumN K (fun e => FF K Q (z + 2 * e + 2)) j = QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) j :=
      ThetaDup3.sumN_ext_lt K _ _ j (fun e _ => by rw [show z + 2 * e + 2 = z + 2 + 2 * e by lib_nat])
    rw [e1, e2]
    show _ = K.add (K.add (K.neg (K.mul (cN K (2 * (z + j) + 2)) (FF K Q (z + 2 * j + 1 + 1))))
        (K.mul (Modd K Q (z + j)) (K.add (FF K Q (z + 1))
          (QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * (e + 1))) j))))
      (K.neg (K.mul (Bodd K (z + j)) (QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) j)))
    generalize FF K Q (z + 2 * j + 1 + 1) = X0; generalize FF K Q (z + 1) = X1
    generalize QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * (e + 1))) j = SX
    generalize QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) j = SY
    generalize Modd K Q (z + j) = M; generalize Bodd K (z + j) = B; generalize cN K (2 * (z + j) + 2) = b
    lib_ring
  unfold BoxO
  rw [hP, hN, hIP, hIN, hEW]
  unfold Modd Bodd
  rw [cN_split K 2 (2 * (z + j) + 2) (2 * (2 * (z + j) + 2)) rfl]
  generalize QBinom.sumN K (posO K Q (z + j) (z + 2 * j + 1)) (z + j + 1) = P0
  generalize QBinom.sumN K (negO K Q (z + j) (z + 2 * j + 1)) (z + j + 1 + 1) = N0
  generalize QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * e)) (j + 1) = SX
  generalize QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) j = SY
  generalize FF K Q (z + 2 * j + 1 + 1) = F
  generalize cN K (2 * (z + j) + 3) = a; generalize pwR K Q (4 * (z + j) + 5) = u
  generalize cN K (2 * (z + j) + 2) = b; generalize cN K 2 = two
  lib_ring

theorem swo_cross (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (z j : Nat) (hj : 1 ≤ j) :
    O.le (K.mul (FF K Q (z + 2 * j + 3)) (EWo K Q z (j + 1)))
      (K.mul (FF K Q (z + 2 * j + 3 + 1)) (EWo K Q (z + 1) j)) := by
  have Mnn : O.le K.zero (Modd K Q (z + 1 + j)) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2)
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
  have top : O.le (K.mul (FF K Q (z + 2 * j + 3)) (K.neg (K.mul (cN K (2 * (z + 1 + j) + 2)) (FF K Q (z + 2 * j + 3 + 1)))))
      (K.mul (FF K Q (z + 2 * j + 3 + 1)) (K.neg (K.mul (cN K (2 * (z + 1 + j) + 2)) (FF K Q (z + 2 * j + 3))))) :=
    N0Close.le_eq K O _ _ (by
      generalize FF K Q (z + 2 * j + 3) = x; generalize FF K Q (z + 2 * j + 3 + 1) = y
      generalize cN K (2 * (z + 1 + j) + 2) = b; lib_ring)
  have sm := sum_cross K O (FF K Q (z + 2 * j + 3)) (FF K Q (z + 2 * j + 3 + 1))
    (fun e => Td K Q (Modd K Q (z + 1 + j)) (Bodd K (z + 1 + j)) (z + 2 * e + 3))
    (fun e => Td K Q (Modd K Q (z + 1 + j)) (Bodd K (z + 1 + j)) (z + 2 * e + 4)) j (by
      intro e he
      obtain ⟨c, hc⟩ := Nat.le.dest he
      subst hc
      have x := crossCo K O h1 h10 Q hQ0 hQ1 h19 c (z + 2 * e + 2) (z + e + 2) (z + 2 * (e + 1 + c) + 3) (by lib_nat)
      rw [show c + (z + e + 2) = z + 1 + (e + 1 + c) by lib_nat] at x
      exact x)
  have h2 : 2 ≤ z + 1 + j := by
    obtain ⟨k, hk⟩ := Nat.le.dest hj
    rw [← hk]; lib_nat_le
  have lone := DiagSwO.lone_gen K O h1 Q (Modd K Q (z + 1 + j)) (Bodd K (z + 1 + j)) hQ0 Mnn (z + 1) (z + 2 * j + 3)
    (DiagSwO.lco_ff K O h1 Q hQ0 (z + 1) j (DiagSwO.lcos_all K O h1 h10 Q hQ0 hQ1 h19 (z + 1) j hj h2))
  have t := O.add_le_add _ _ _ _ top (O.add_le_add _ _ _ _ sm lone)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
  · unfold EWo
    rw [QBinom.sumN_shift K _ j]
    have e1 : QBinom.sumN K (fun e => Td K Q (Modd K Q (z + (j + 1))) (Bodd K (z + (j + 1))) (z + 2 * (e + 1) + 2)) j
        = QBinom.sumN K (fun e => Td K Q (Modd K Q (z + 1 + j)) (Bodd K (z + 1 + j)) (z + 2 * e + 4)) j :=
      ThetaDup3.sumN_ext_lt K _ _ j (fun e _ => by
        rw [show z + (j + 1) = z + 1 + j by lib_nat, show z + 2 * (e + 1) + 2 = z + 2 * e + 4 by lib_nat])
    rw [e1, show z + (j + 1) = z + 1 + j by lib_nat, show z + 2 * (j + 1) + 1 + 1 = z + 2 * j + 3 + 1 by lib_nat,
      show z + 2 * 0 + 2 = z + 1 + 1 from rfl]
    generalize FF K Q (z + 2 * j + 3) = F
    generalize K.neg (K.mul (cN K (2 * (z + 1 + j) + 2)) (FF K Q (z + 2 * j + 3 + 1))) = T0
    generalize Td K Q (Modd K Q (z + 1 + j)) (Bodd K (z + 1 + j)) (z + 1 + 1) = T1
    generalize QBinom.sumN K (fun e => Td K Q (Modd K Q (z + 1 + j)) (Bodd K (z + 1 + j)) (z + 2 * e + 4)) j = S
    generalize K.mul (Modd K Q (z + 1 + j)) (FF K Q (z + 1)) = L1
    lib_ring
  · unfold EWo
    have e1 : QBinom.sumN K (fun e => Td K Q (Modd K Q (z + 1 + j)) (Bodd K (z + 1 + j)) (z + 1 + 2 * e + 2)) j
        = QBinom.sumN K (fun e => Td K Q (Modd K Q (z + 1 + j)) (Bodd K (z + 1 + j)) (z + 2 * e + 3)) j :=
      ThetaDup3.sumN_ext_lt K _ _ j (fun e _ => by rw [show z + 1 + 2 * e + 2 = z + 2 * e + 3 by lib_nat])
    rw [e1, show z + 1 + 2 * j + 1 + 1 = z + 2 * j + 3 by lib_nat]
    generalize FF K Q (z + 2 * j + 3 + 1) = F
    generalize K.neg (K.mul (cN K (2 * (z + 1 + j) + 2)) (FF K Q (z + 2 * j + 3))) = T0
    generalize QBinom.sumN K (fun e => Td K Q (Modd K Q (z + 1 + j)) (Bodd K (z + 1 + j)) (z + 2 * e + 3)) j = S
    generalize K.mul (Modd K Q (z + 1 + j)) (FF K Q (z + 1 + 1)) = L1
    lib_ring

theorem tr_cross (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q : Nat) :
    O.le (K.mul (FF K Q (2 * (q + 1) + 2)) (OD K Q (q + 1) 0))
      (K.mul (FF K Q (2 * (q + 1) + 2 + 1)) (EWo K Q 0 (q + 1))) := by
  have Mnn : O.le K.zero (Modd K Q (q + 1)) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2)
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
  have top : O.le (K.mul (FF K Q (2 * (q + 1) + 2)) (K.neg (K.mul (cN K (2 * (q + 1) + 2)) (FF K Q (2 * (q + 1) + 2 + 1)))))
      (K.mul (FF K Q (2 * (q + 1) + 2 + 1)) (K.neg (K.mul (cN K (2 * (q + 1) + 2)) (FF K Q (2 * (q + 1) + 2))))) :=
    N0Close.le_eq K O _ _ (by
      generalize FF K Q (2 * (q + 1) + 2) = x; generalize FF K Q (2 * (q + 1) + 2 + 1) = y
      generalize cN K (2 * (q + 1) + 2) = b; lib_ring)
  have sm := sum_cross K O (FF K Q (2 * (q + 1) + 2)) (FF K Q (2 * (q + 1) + 2 + 1))
    (fun e => Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (2 * e + 2))
    (fun e => Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (2 * e + 3)) (q + 1) (by
      intro e he
      obtain ⟨c, hc⟩ := Nat.le.dest he
      have x := crossCo K O h1 h10 Q hQ0 hQ1 h19 c (2 * e + 1) (e + 1) (2 * (q + 1) + 2) (by rw [← hc]; lib_nat)
      rw [show c + (e + 1) = q + 1 by rw [← hc]; lib_nat] at x
      exact x)
  have lone : O.le (K.mul (FF K Q (2 * (q + 1) + 2)) (K.add (Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (0 + 1))
        (K.mul (Modd K Q (q + 1)) (FF K Q 0))))
      (K.mul (FF K Q (2 * (q + 1) + 2 + 1)) (K.mul (Modd K Q (q + 1)) (FF K Q (0 + 1)))) := by
    cases q with
    | zero => exact DiagSwO.lone_exco K O h1 h10 Q hQ0 hQ1 h19
    | succ q =>
      have l := DiagSwO.lco_ff K O h1 Q hQ0 0 (q + 1 + 1)
        (DiagSwO.lcos_all K O h1 h10 Q hQ0 hQ1 h19 0 (q + 1 + 1) (by lib_nat_le) (by lib_nat_le))
      rw [show 0 + (q + 1 + 1) = q + 1 + 1 by lib_nat] at l
      exact DiagSwO.lone_gen K O h1 Q _ _ hQ0 Mnn 0 _ l
  have t := O.add_le_add _ _ _ _ top (O.add_le_add _ _ _ _ sm lone)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
  · unfold OD
    rw [QBinom.sumN_shift K _ (q + 1)]
    have e1 : QBinom.sumN K (fun e => Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (2 * (e + 1) + 0 + 1)) (q + 1)
        = QBinom.sumN K (fun e => Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (2 * e + 3)) (q + 1) :=
      ThetaDup3.sumN_ext_lt K _ _ (q + 1) (fun e _ => by rw [show 2 * (e + 1) + 0 + 1 = 2 * e + 3 by lib_nat])
    rw [e1, show 2 * (q + 1 + 1) + 0 + 1 = 2 * (q + 1) + 2 + 1 by lib_nat]
    show K.mul (FF K Q (2 * (q + 1) + 2))
        (K.add (K.neg (K.mul (cN K (2 * (q + 1) + 2)) (FF K Q (2 * (q + 1) + 2 + 1))))
          (K.add (Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (0 + 1))
            (QBinom.sumN K (fun e => Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (2 * e + 3)) (q + 1)))) = _
    show _ = K.add (K.mul (FF K Q (2 * (q + 1) + 2)) (K.neg (K.mul (cN K (2 * (q + 1) + 2)) (FF K Q (2 * (q + 1) + 2 + 1)))))
      (K.add (K.mul (FF K Q (2 * (q + 1) + 2))
          (QBinom.sumN K (fun e => Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (2 * e + 3)) (q + 1)))
        (K.mul (FF K Q (2 * (q + 1) + 2)) (K.add (Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (0 + 1))
          (K.mul (Modd K Q (q + 1)) (FF K Q 0)))))
    generalize FF K Q (2 * (q + 1) + 2) = F
    generalize K.neg (K.mul (cN K (2 * (q + 1) + 2)) (FF K Q (2 * (q + 1) + 2 + 1))) = T0
    generalize Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (0 + 1) = T1
    generalize QBinom.sumN K (fun e => Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (2 * e + 3)) (q + 1) = S
    have z0 : K.mul (Modd K Q (q + 1)) (FF K Q 0) = K.zero := by
      unfold FF; show K.mul _ (K.mul K.zero _) = _; lib_ring
    rw [z0]
    lib_ring
  · unfold EWo
    have e1 : QBinom.sumN K (fun e => Td K Q (Modd K Q (0 + (q + 1))) (Bodd K (0 + (q + 1))) (0 + 2 * e + 2)) (q + 1)
        = QBinom.sumN K (fun e => Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (2 * e + 2)) (q + 1) :=
      ThetaDup3.sumN_ext_lt K _ _ (q + 1) (fun e _ => by
        rw [show 0 + (q + 1) = q + 1 by lib_nat, show 0 + 2 * e + 2 = 2 * e + 2 by lib_nat])
    rw [e1, show 0 + (q + 1) = q + 1 by lib_nat, show 0 + 2 * (q + 1) + 1 + 1 = 2 * (q + 1) + 2 by lib_nat]
    generalize FF K Q (2 * (q + 1) + 2 + 1) = F
    generalize K.neg (K.mul (cN K (2 * (q + 1) + 2)) (FF K Q (2 * (q + 1) + 2))) = T0
    generalize QBinom.sumN K (fun e => Td K Q (Modd K Q (q + 1)) (Bodd K (q + 1)) (2 * e + 2)) (q + 1) = S
    generalize K.mul (Modd K Q (q + 1)) (FF K Q (0 + 1)) = L1
    lib_ring

theorem swo_pers (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (z j : Nat) (hj : 1 ≤ j)
    (h : O.le (EWo K Q (z + 1) j) K.zero) : O.le (EWo K Q z (j + 1)) K.zero := by
  have x := swo_cross K O h1 h10 Q hQ0 hQ1 h19 z j hj
  have y := N0CellC.mul_le_l K O _ _ _ (ff_nn K O h1 Q hQ0 (z + 2 * j + 3 + 1)) h
  have hne := ff_ne K O h1 h10 Q hQ0 hQne (z + 2 * j + 2)
  apply O.pos_cancel _ _ (FF K Q (z + 2 * j + 3)) (ff_nn K O h1 Q hQ0 _) hne
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ x (O.le_trans _ _ _ y
    (N0Close.le_eq K O _ _ ?_)))
  · generalize FF K Q (z + 2 * j + 3) = a; generalize EWo K Q z (j + 1) = d; lib_ring
  · generalize FF K Q (z + 2 * j + 3) = a; generalize FF K Q (z + 2 * j + 3 + 1) = b; lib_ring

theorem tr_pers (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q : Nat)
    (h : O.le (EWo K Q 0 (q + 1)) K.zero) : O.le (OD K Q (q + 1) 0) K.zero := by
  have x := tr_cross K O h1 h10 Q hQ0 hQ1 h19 q
  have y := N0CellC.mul_le_l K O _ _ _ (ff_nn K O h1 Q hQ0 (2 * (q + 1) + 2 + 1)) h
  have hne := ff_ne K O h1 h10 Q hQ0 hQne (2 * (q + 1) + 1)
  apply O.pos_cancel _ _ (FF K Q (2 * (q + 1) + 2)) (ff_nn K O h1 Q hQ0 _) hne
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ x (O.le_trans _ _ _ y
    (N0Close.le_eq K O _ _ ?_)))
  · generalize FF K Q (2 * (q + 1) + 2) = a; generalize OD K Q (q + 1) 0 = d; lib_ring
  · generalize FF K Q (2 * (q + 1) + 2) = a; generalize FF K Q (2 * (q + 1) + 2 + 1) = b; lib_ring

end DiagSwOE

#print axioms DiagSwOE.pos_swo
#print axioms DiagSwOE.neg_swo
#print axioms DiagSwOE.pos_zeroO
#print axioms DiagSwOE.neg_zeroO
#print axioms DiagSwOE.swo_step
#print axioms DiagSwOE.swo_cross
#print axioms DiagSwOE.tr_cross
#print axioms DiagSwOE.swo_pers
#print axioms DiagSwOE.tr_pers
