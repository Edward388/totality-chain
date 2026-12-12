/-
  ym/DiagSwE — T45, G78m 6f-A′-2f, even n = 2p (p = z + m + 1): the box steps while the diagonals switch on,
  L = z + 2m + 2 = p + (m + 1) ≤ 2p.  Diagonals c ≤ m + 1 gain a positive term, diagonals c ≤ m a negative one:
    pos_sw, neg_sw, pos_zero, neg_zero   one diagonal at the step L → L + 1
    sw_step     BoxE(L+1) = BoxE L + FF(L+1)·EWz z m,
                EWz z m = Td(Ap, Bp; z+2m+2) + Σ_{e<m} Td(Mp, Bp; z+2e+2) + Mp·FF(z+1)
    sw_cross    FF N · EWz z (m+1) ≤ FF(N+1) · EWz (z+1) m,   N = z + 2m + 3   (20Q ≤ 19)
                (cross0 on the top, crossC on the diagonals, DiagSwLC.lone_of_lc / lone_exc on the lone diagonal)
    sw_pers     EWz (z+1) m ≤ 0 ⇒ EWz z (m+1) ≤ 0
  Lean 4 core only, no axioms.
-/
import ym.DiagSwLC
import ym.DiagBox

namespace DiagSwE

open YMChain LinkIntegral SU2Char HeatR HeatCg DiagStep DiagSum DiagBox

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pos_sw (Q : R) (q L z c e : Nat) (hq : q + 1 = z + (c + e)) (hL : L = z + 2 * (c + e)) :
    posD K Q q (L + 1) c
      = K.add (posD K Q q L c) (mulS K (2 * c) (K.mul (FF K Q (L + 1)) (FF K Q (z + 1 + 2 * e)))) := by
  subst hL
  unfold posD
  rw [hq]
  have r0 : z + 2 * (c + e) - (z + (c + e) + c) = e := by
    rw [show z + 2 * (c + e) = (z + (c + e) + c) + e by lib_nat]; exact LibNatSub.add_sub_l _ _
  have r1 : z + 2 * (c + e) + 1 - (z + (c + e) + c) = e + 1 := by
    rw [show z + 2 * (c + e) + 1 = (z + (c + e) + c) + (e + 1) by lib_nat]; exact LibNatSub.add_sub_l _ _
  rw [r0, r1]
  show mulS K (2 * c) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (z + (c + e)) + 2 + 2 * t) (2 * c)) e)
      (wgt K Q (2 * (z + (c + e)) + 2 + 2 * e) (2 * c))) = _
  rw [HeatLRPair.mulS_add K, show 2 * (z + (c + e)) + 2 + 2 * e = 2 * c + 2 * (z + 1 + 2 * e) by lib_nat,
    wgt_ff K Q (2 * c) (z + 1 + 2 * e), show 2 * c + (z + 1 + 2 * e) = z + 2 * (c + e) + 1 by lib_nat]

theorem neg_sw (Q : R) (q L z c e : Nat) (hq : q + 1 = z + (c + e + 1)) (hL : L = z + 2 * (c + e + 1)) :
    negD K Q q (L + 1) c
      = K.add (negD K Q q L c) (mulS K (2 * c + 1) (K.mul (FF K Q (L + 1)) (FF K Q (z + 2 + 2 * e)))) := by
  subst hL
  unfold negD
  rw [hq]
  have r0 : z + 2 * (c + e + 1) - (z + (c + e + 1) + c + 1) = e := by
    rw [show z + 2 * (c + e + 1) = (z + (c + e + 1) + c + 1) + e by lib_nat]; exact LibNatSub.add_sub_l _ _
  have r1 : z + 2 * (c + e + 1) + 1 - (z + (c + e + 1) + c + 1) = e + 1 := by
    rw [show z + 2 * (c + e + 1) + 1 = (z + (c + e + 1) + c + 1) + (e + 1) by lib_nat]
    exact LibNatSub.add_sub_l _ _
  rw [r0, r1]
  show mulS K (2 * c + 1) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (z + (c + e + 1)) + 3 + 2 * t) (2 * c + 1)) e)
      (wgt K Q (2 * (z + (c + e + 1)) + 3 + 2 * e) (2 * c + 1))) = _
  rw [HeatLRPair.mulS_add K, show 2 * (z + (c + e + 1)) + 3 + 2 * e = (2 * c + 1) + 2 * (z + 2 + 2 * e) by lib_nat,
    wgt_ff K Q (2 * c + 1) (z + 2 + 2 * e), show 2 * c + 1 + (z + 2 + 2 * e) = z + 2 * (c + e + 1) + 1 by lib_nat]

theorem pos_zero (Q : R) (q L c : Nat) (h : L + 1 ≤ q + 1 + c) : posD K Q q (L + 1) c = posD K Q q L c := by
  unfold posD
  rw [LibNatSub.sub_eq_zero h, LibNatSub.sub_eq_zero (Nat.le_trans (Nat.le_succ L) h)]

theorem neg_zero (Q : R) (q L c : Nat) (h : L + 1 ≤ q + 1 + c + 1) : negD K Q q (L + 1) c = negD K Q q L c := by
  unfold negD
  rw [LibNatSub.sub_eq_zero h, LibNatSub.sub_eq_zero (Nat.le_trans (Nat.le_succ L) h)]

def EWz (Q : R) (z m : Nat) : R :=
  K.add (Td K Q (Ap K Q (z + m + 1)) (Bp K (z + m + 1)) (z + 2 * m + 2))
    (K.add (QBinom.sumN K (fun e => Td K Q (Mp K Q (z + m + 1)) (Bp K (z + m + 1)) (z + 2 * e + 2)) m)
      (K.mul (Mp K Q (z + m + 1)) (FF K Q (z + 1))))

theorem sw_step (Q : R) (z m : Nat) :
    BoxE K Q (z + m) (z + 2 * m + 2 + 1)
      = K.add (BoxE K Q (z + m) (z + 2 * m + 2)) (K.mul (FF K Q (z + 2 * m + 2 + 1)) (EWz K Q z m)) := by
  -- positive diagonals: c < m + 2 gain, the other z do not
  have hP : QBinom.sumN K (posD K Q (z + m) (z + 2 * m + 2 + 1)) (z + m + 1 + 1)
      = K.add (QBinom.sumN K (posD K Q (z + m) (z + 2 * m + 2)) (z + m + 1 + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (z + 2 * m + 2 + 1))
            (FF K Q (z + 1 + 2 * (m + 1 - c))))) (m + 1 + 1)) := by
    rw [show z + m + 1 + 1 = (m + 1 + 1) + z by lib_nat, ThetaDup4.sumN_split K _ (m + 1 + 1) z,
      ThetaDup4.sumN_split K _ (m + 1 + 1) z]
    have hA : QBinom.sumN K (posD K Q (z + m) (z + 2 * m + 2 + 1)) (m + 1 + 1)
        = K.add (QBinom.sumN K (posD K Q (z + m) (z + 2 * m + 2)) (m + 1 + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (z + 2 * m + 2 + 1))
            (FF K Q (z + 1 + 2 * (m + 1 - c))))) (m + 1 + 1)) := by
      rw [← QBinom.sumN_add]
      exact ThetaDup3.sumN_ext_lt K _ _ (m + 1 + 1) (fun c hc => by
        have hce := LibNatSub.add_sub_of_le (Nat.le_of_lt_succ hc)
        exact pos_sw K Q (z + m) (z + 2 * m + 2) z c (m + 1 - c) (by rw [hce]; lib_nat) (by rw [hce]; lib_nat))
    have hZ : QBinom.sumN K (fun i => posD K Q (z + m) (z + 2 * m + 2 + 1) (m + 1 + 1 + i)) z
        = QBinom.sumN K (fun i => posD K Q (z + m) (z + 2 * m + 2) (m + 1 + 1 + i)) z :=
      ThetaDup3.sumN_ext_lt K _ _ z (fun i _ => pos_zero K Q (z + m) (z + 2 * m + 2) (m + 1 + 1 + i) (by lib_nat_le))
    rw [hA, hZ]
    generalize QBinom.sumN K (posD K Q (z + m) (z + 2 * m + 2)) (m + 1 + 1) = a
    generalize QBinom.sumN K (fun i => posD K Q (z + m) (z + 2 * m + 2) (m + 1 + 1 + i)) z = b
    generalize QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (z + 2 * m + 2 + 1))
      (FF K Q (z + 1 + 2 * (m + 1 - c))))) (m + 1 + 1) = d
    lib_ring
  have hN : QBinom.sumN K (negD K Q (z + m) (z + 2 * m + 2 + 1)) (z + m + 1 + 1)
      = K.add (QBinom.sumN K (negD K Q (z + m) (z + 2 * m + 2)) (z + m + 1 + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (z + 2 * m + 2 + 1))
            (FF K Q (z + 2 + 2 * (m - c))))) (m + 1)) := by
    rw [show z + m + 1 + 1 = (m + 1) + (z + 1) by lib_nat, ThetaDup4.sumN_split K _ (m + 1) (z + 1),
      ThetaDup4.sumN_split K _ (m + 1) (z + 1)]
    have hA : QBinom.sumN K (negD K Q (z + m) (z + 2 * m + 2 + 1)) (m + 1)
        = K.add (QBinom.sumN K (negD K Q (z + m) (z + 2 * m + 2)) (m + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (z + 2 * m + 2 + 1))
            (FF K Q (z + 2 + 2 * (m - c))))) (m + 1)) := by
      rw [← QBinom.sumN_add]
      exact ThetaDup3.sumN_ext_lt K _ _ (m + 1) (fun c hc => by
        have hce := LibNatSub.add_sub_of_le (Nat.le_of_lt_succ hc)
        exact neg_sw K Q (z + m) (z + 2 * m + 2) z c (m - c) (by rw [hce]; lib_nat) (by rw [hce]; lib_nat))
    have hZ : QBinom.sumN K (fun i => negD K Q (z + m) (z + 2 * m + 2 + 1) (m + 1 + i)) (z + 1)
        = QBinom.sumN K (fun i => negD K Q (z + m) (z + 2 * m + 2) (m + 1 + i)) (z + 1) :=
      ThetaDup3.sumN_ext_lt K _ _ (z + 1) (fun i _ =>
        neg_zero K Q (z + m) (z + 2 * m + 2) (m + 1 + i) (by lib_nat_le))
    rw [hA, hZ]
    generalize QBinom.sumN K (negD K Q (z + m) (z + 2 * m + 2)) (m + 1) = a
    generalize QBinom.sumN K (fun i => negD K Q (z + m) (z + 2 * m + 2) (m + 1 + i)) (z + 1) = b
    generalize QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (z + 2 * m + 2 + 1))
      (FF K Q (z + 2 + 2 * (m - c))))) (m + 1) = d
    lib_ring
  -- the increments in the e-indexing
  have hrP : QBinom.sumN K (fun c => mulS K (2 * (c + 1)) (K.mul (FF K Q (z + 2 * m + 2 + 1))
        (FF K Q (z + 1 + 2 * (m + 1 - (c + 1)))))) (m + 1)
      = QBinom.sumN K (fun e => K.mul (cN K 2) (K.mul (FF K Q (z + 2 * m + 2 + 1)) (FF K Q (z + 1 + 2 * e))))
          (m + 1) :=
    ThetaDup4.sumN_rev K _ _ (m + 1) (fun c e hce => by
      have : m + 1 - (c + 1) = e := by
        rw [show m + 1 = (c + 1) + e by rw [← hce]; lib_nat]; exact LibNatSub.add_sub_l _ _
      show mulS K (2 * c + 1 + 1) _ = _
      rw [HeatLRPair.mulS_two K (2 * c + 1), this])
  have hIP : QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (z + 2 * m + 2 + 1))
        (FF K Q (z + 1 + 2 * (m + 1 - c))))) (m + 1 + 1)
      = K.add (K.mul (FF K Q (z + 2 * m + 2 + 1)) (FF K Q (z + 2 * m + 2 + 1)))
          (K.mul (cN K 2) (K.mul (FF K Q (z + 2 * m + 2 + 1))
            (QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * e)) (m + 1)))) := by
    rw [QBinom.sumN_shift K _ (m + 1), hrP, QBinom.sumN_mul, QBinom.sumN_mul]
    show K.add (K.mul (FF K Q (z + 2 * m + 2 + 1)) (FF K Q (z + 1 + 2 * (m + 1 - 0)))) _ = _
    rw [show z + 1 + 2 * (m + 1 - 0) = z + 2 * m + 2 + 1 by show z + 1 + 2 * (m + 1) = z + 2 * m + 2 + 1; lib_nat]
  have hrN : QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (z + 2 * m + 2 + 1))
        (FF K Q (z + 2 + 2 * (m - c))))) (m + 1)
      = QBinom.sumN K (fun e => K.mul (cN K 2) (K.mul (FF K Q (z + 2 * m + 2 + 1)) (FF K Q (z + 2 + 2 * e))))
          (m + 1) :=
    ThetaDup4.sumN_rev K _ _ (m + 1) (fun c e hce => by
      have hp : c + e = m := Nat.succ.inj hce
      have : m - c = e := by rw [← hp]; exact LibNatSub.add_sub_l _ _
      show mulS K (2 * c + 1) _ = _
      rw [HeatLRPair.mulS_two K (2 * c), this])
  have hIN : QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (z + 2 * m + 2 + 1))
        (FF K Q (z + 2 + 2 * (m - c))))) (m + 1)
      = K.mul (cN K 2) (K.mul (FF K Q (z + 2 * m + 2 + 1))
          (QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) (m + 1))) := by
    rw [hrN, QBinom.sumN_mul, QBinom.sumN_mul]
  have hEW : EWz K Q z m
      = K.add (K.add (K.mul (Ap K Q (z + m + 1)) (FF K Q (z + 2 * m + 2 + 1)))
            (K.mul (Mp K Q (z + m + 1)) (QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * e)) (m + 1))))
          (K.neg (K.mul (Bp K (z + m + 1)) (QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) (m + 1)))) := by
    unfold EWz Td
    rw [QBinom.sumN_add, QBinom.sumN_mul, sumN_negmul K, QBinom.sumN_shift K (fun e => FF K Q (z + 1 + 2 * e)) m]
    show _ = K.add (K.add (K.mul (Ap K Q (z + m + 1)) (FF K Q (z + 2 * m + 2 + 1)))
        (K.mul (Mp K Q (z + m + 1)) (K.add (FF K Q (z + 1 + 2 * 0))
          (QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * (e + 1))) m))))
      (K.neg (K.mul (Bp K (z + m + 1)) (K.add (QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) m)
        (FF K Q (z + 2 + 2 * m)))))
    have e1 : QBinom.sumN K (fun e => FF K Q (z + 2 * e + 2 + 1)) m
        = QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * (e + 1))) m :=
      ThetaDup3.sumN_ext_lt K _ _ m (fun e _ => by rw [show z + 2 * e + 2 + 1 = z + 1 + 2 * (e + 1) by lib_nat])
    have e2 : QBinom.sumN K (fun e => FF K Q (z + 2 * e + 2)) m = QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) m :=
      ThetaDup3.sumN_ext_lt K _ _ m (fun e _ => by rw [show z + 2 * e + 2 = z + 2 + 2 * e by lib_nat])
    rw [e1, e2, show z + 1 + 2 * 0 = z + 1 from rfl, show z + 2 + 2 * m = z + 2 * m + 2 by lib_nat]
    generalize FF K Q (z + 2 * m + 2 + 1) = X0; generalize FF K Q (z + 2 * m + 2) = Y0
    generalize FF K Q (z + 1) = X1
    generalize QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * (e + 1))) m = SX
    generalize QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) m = SY
    generalize Ap K Q (z + m + 1) = A; generalize Mp K Q (z + m + 1) = M; generalize Bp K (z + m + 1) = B
    lib_ring
  unfold BoxE
  rw [hP, hN, hIP, hIN, hEW]
  unfold Ap Mp Bp
  rw [cN_split K 2 (2 * (z + m + 1) + 1) (2 * (2 * (z + m + 1) + 1)) rfl]
  generalize QBinom.sumN K (posD K Q (z + m) (z + 2 * m + 2)) (z + m + 1 + 1) = P0
  generalize QBinom.sumN K (negD K Q (z + m) (z + 2 * m + 2)) (z + m + 1 + 1) = N0
  generalize QBinom.sumN K (fun e => FF K Q (z + 1 + 2 * e)) (m + 1) = SX
  generalize QBinom.sumN K (fun e => FF K Q (z + 2 + 2 * e)) (m + 1) = SY
  generalize FF K Q (z + 2 * m + 2 + 1) = F
  generalize cN K (2 * (z + m + 1) + 2) = a; generalize pwR K Q (4 * (z + m + 1) + 3) = u
  generalize cN K (2 * (z + m + 1) + 1) = b; generalize cN K 2 = two
  lib_ring

theorem sw_cross (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (z m : Nat) :
    O.le (K.mul (FF K Q (z + 2 * m + 3)) (EWz K Q z (m + 1)))
      (K.mul (FF K Q (z + 2 * m + 3 + 1)) (EWz K Q (z + 1) m)) := by
  have Anns : O.le K.zero (Ap K Q (z + m + 2)) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)
  -- top diagonal
  have top := cross0 K O h1 Q (Ap K Q (z + m + 2)) (Bp K (z + m + 2)) hQ0 hQ1 Anns (z + 2 * m + 3)
  -- the diagonals present at both lengths
  have sm := sum_cross K O (FF K Q (z + 2 * m + 3)) (FF K Q (z + 2 * m + 3 + 1))
    (fun e => Td K Q (Mp K Q (z + m + 2)) (Bp K (z + m + 2)) (z + 2 * e + 3))
    (fun e => Td K Q (Mp K Q (z + m + 2)) (Bp K (z + m + 2)) (z + 2 * e + 4)) m (by
      intro e he
      obtain ⟨c, hc⟩ := Nat.le.dest he
      subst hc
      have x := crossC K O h1 h10 Q hQ0 hQ1 h19 c (z + 2 * e + 2) (z + e + 2) (z + 2 * (e + 1 + c) + 3) (by lib_nat)
      rw [show c + 1 + (z + e + 2) = z + (e + 1 + c) + 2 by lib_nat] at x
      exact x)
  -- the lone diagonal
  have lone : O.le (K.mul (FF K Q (z + 2 * m + 3)) (K.add (Td K Q (Mp K Q (z + m + 2)) (Bp K (z + m + 2)) (z + 2))
        (K.mul (Mp K Q (z + m + 2)) (FF K Q (z + 1)))))
      (K.mul (FF K Q (z + 2 * m + 3 + 1)) (K.mul (Mp K Q (z + m + 2)) (FF K Q (z + 2)))) := by
    cases z with
    | zero =>
      cases m with
      | zero => exact DiagSw.lone_exc K O h1 h10 Q hQ0 hQ1 h19
      | succ m =>
        exact DiagSw.lone_of_lc K O h1 Q hQ0 0 (m + 1) _
          (DiagSw.lc_ff K O h1 Q hQ0 0 (m + 1) (DiagSw.lcs_all K O h1 h10 Q hQ0 hQ1 h19 0 (m + 1) (by lib_nat_le)))
    | succ y =>
      exact DiagSw.lone_of_lc K O h1 Q hQ0 (y + 1) m _
        (DiagSw.lc_ff K O h1 Q hQ0 (y + 1) m (DiagSw.lcs_all K O h1 h10 Q hQ0 hQ1 h19 (y + 1) m (by lib_nat_le)))
  have t := O.add_le_add _ _ _ _ top (O.add_le_add _ _ _ _ sm lone)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
  · -- next: EWz z (m+1), with the e = 0 diagonal split off as the lone one's partner
    unfold EWz
    rw [QBinom.sumN_shift K _ m]
    have e1 : QBinom.sumN K (fun e => Td K Q (Mp K Q (z + (m + 1) + 1)) (Bp K (z + (m + 1) + 1)) (z + 2 * (e + 1) + 2)) m
        = QBinom.sumN K (fun e => Td K Q (Mp K Q (z + m + 2)) (Bp K (z + m + 2)) (z + 2 * e + 4)) m :=
      ThetaDup3.sumN_ext_lt K _ _ m (fun e _ => by
        rw [show z + (m + 1) + 1 = z + m + 2 by lib_nat, show z + 2 * (e + 1) + 2 = z + 2 * e + 4 by lib_nat])
    rw [e1, show z + (m + 1) + 1 = z + m + 2 by lib_nat, show z + 2 * (m + 1) + 2 = z + 2 * m + 3 + 1 by lib_nat,
      show z + 2 * 0 + 2 = z + 2 from rfl]
    generalize FF K Q (z + 2 * m + 3) = F
    generalize Td K Q (Ap K Q (z + m + 2)) (Bp K (z + m + 2)) (z + 2 * m + 3 + 1) = T0
    generalize Td K Q (Mp K Q (z + m + 2)) (Bp K (z + m + 2)) (z + 2) = T1
    generalize QBinom.sumN K (fun e => Td K Q (Mp K Q (z + m + 2)) (Bp K (z + m + 2)) (z + 2 * e + 4)) m = S
    generalize K.mul (Mp K Q (z + m + 2)) (FF K Q (z + 1)) = L1
    lib_ring
  · unfold EWz
    have e1 : QBinom.sumN K (fun e => Td K Q (Mp K Q (z + 1 + m + 1)) (Bp K (z + 1 + m + 1)) (z + 1 + 2 * e + 2)) m
        = QBinom.sumN K (fun e => Td K Q (Mp K Q (z + m + 2)) (Bp K (z + m + 2)) (z + 2 * e + 3)) m :=
      ThetaDup3.sumN_ext_lt K _ _ m (fun e _ => by
        rw [show z + 1 + m + 1 = z + m + 2 by lib_nat, show z + 1 + 2 * e + 2 = z + 2 * e + 3 by lib_nat])
    rw [e1, show z + 1 + m + 1 = z + m + 2 by lib_nat, show z + 1 + 2 * m + 2 = z + 2 * m + 3 by lib_nat,
      show z + 1 + 1 = z + 2 from rfl]
    generalize FF K Q (z + 2 * m + 3 + 1) = F
    generalize Td K Q (Ap K Q (z + m + 2)) (Bp K (z + m + 2)) (z + 2 * m + 3) = T0
    generalize QBinom.sumN K (fun e => Td K Q (Mp K Q (z + m + 2)) (Bp K (z + m + 2)) (z + 2 * e + 3)) m = S
    generalize K.mul (Mp K Q (z + m + 2)) (FF K Q (z + 2)) = L1
    lib_ring

theorem sw_pers (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (z m : Nat)
    (h : O.le (EWz K Q (z + 1) m) K.zero) : O.le (EWz K Q z (m + 1)) K.zero := by
  have x := sw_cross K O h1 h10 Q hQ0 hQ1 h19 z m
  have y := N0CellC.mul_le_l K O _ _ _ (ff_nn K O h1 Q hQ0 (z + 2 * m + 3 + 1)) h
  have hne := ff_ne K O h1 h10 Q hQ0 hQne (z + 2 * m + 2)
  apply O.pos_cancel _ _ (FF K Q (z + 2 * m + 3)) (ff_nn K O h1 Q hQ0 _) hne
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ x (O.le_trans _ _ _ y
    (N0Close.le_eq K O _ _ ?_)))
  · generalize FF K Q (z + 2 * m + 3) = a; generalize EWz K Q z (m + 1) = d; lib_ring
  · generalize FF K Q (z + 2 * m + 3) = a; generalize FF K Q (z + 2 * m + 3 + 1) = b; lib_ring

end DiagSwE

#print axioms DiagSwE.pos_sw
#print axioms DiagSwE.neg_sw
#print axioms DiagSwE.pos_zero
#print axioms DiagSwE.neg_zero
#print axioms DiagSwE.sw_step
#print axioms DiagSwE.sw_cross
#print axioms DiagSwE.sw_pers
