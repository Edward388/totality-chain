/-
  ym/DiagOddBox — T45, G78m 6f-A′-2f, odd n = 2p + 1: the box step of the odd heat-lr difference and its one
  sign change (20Q ≤ 19).  In the HeatAsmG ranges (cgc_oddG p, cgc_evenG (p+1)),
      BoxO L = (2p+3)Q^{4p+5} Σ_{c≤p} μ_{2c+1} Σ_{t<L−(p+c+1)} wgt(2p+3+2t, 2c+1)
               − (2p+2) Σ_{c≤p+1} μ_{2c} Σ_{t<L−(p+1+c)} wgt(2(p+1)+2+2t, 2c).
  From L = 2(p+1) + i on every diagonal gains one term per step, and
    box_stepO   BoxO(L+1) = BoxO L + FF(L+1)·OD p i,
                OD p i = −(2p+2)FF(L+1) + Σ_{e≤p} Td(Modd p, Bodd p; 2e+i+1)
    od_cross    FF N · OD p (i+1) ≤ FF(N+1) · OD p i     (N = L + 1; DiagOddStep.crossCo on every diagonal)
    od_stay     OD p i ≤ 0 ⇒ OD p (i+m) ≤ 0
    boxO_dec    OD p i ≤ 0 ⇒ BoxO(L+m) ≤ BoxO L
  Lean 4 core only, no axioms.
-/
import ym.DiagOddStep
import ym.DiagBox

namespace DiagOddBox

open YMChain LinkIntegral SU2Char HeatR HeatCg DiagStep DiagOdd

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def posO (Q : R) (p L c : Nat) : R :=
  mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))

def negO (Q : R) (p L c : Nat) : R :=
  mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * c)) (L - (p + 1 + c)))

def BoxO (Q : R) (p L : Nat) : R :=
  K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (QBinom.sumN K (posO K Q p L) (p + 1))))
    (K.neg (K.mul (cN K (2 * p + 2)) (QBinom.sumN K (negO K Q p L) (p + 1 + 1))))

def OD (Q : R) (p i : Nat) : R :=
  K.add (K.neg (K.mul (cN K (2 * p + 2)) (FF K Q (2 * (p + 1) + i + 1))))
    (QBinom.sumN K (fun e => Td K Q (Modd K Q p) (Bodd K p) (2 * e + i + 1)) (p + 1))

theorem pos_stepO (Q : R) (p i c e : Nat) (hc : c + e = p) :
    posO K Q p (2 * (p + 1) + i + 1) c
      = K.add (posO K Q p (2 * (p + 1) + i) c)
          (mulS K (2 * c + 1) (K.mul (FF K Q (2 * (p + 1) + i + 1)) (FF K Q (2 * e + i + 2)))) := by
  unfold posO
  have r0 : 2 * (p + 1) + i - (p + c + 1) = e + 1 + i := by
    rw [show 2 * (p + 1) + i = (p + c + 1) + (e + 1 + i) by rw [← hc]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  have r1 : 2 * (p + 1) + i + 1 - (p + c + 1) = e + 1 + i + 1 := by
    rw [show 2 * (p + 1) + i + 1 = (p + c + 1) + (e + 1 + i + 1) by rw [← hc]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  rw [r0, r1]
  show mulS K (2 * c + 1) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (e + 1 + i))
      (wgt K Q (2 * p + 3 + 2 * (e + 1 + i)) (2 * c + 1))) = _
  rw [HeatLRPair.mulS_add K, show 2 * p + 3 + 2 * (e + 1 + i) = (2 * c + 1) + 2 * (2 * e + i + 2) by
      rw [← hc]; lib_nat, DiagBox.wgt_ff K Q (2 * c + 1) (2 * e + i + 2),
    show 2 * c + 1 + (2 * e + i + 2) = 2 * (p + 1) + i + 1 by rw [← hc]; lib_nat]

theorem neg_stepO (Q : R) (p i c e : Nat) (hc : c + e = p + 1) :
    negO K Q p (2 * (p + 1) + i + 1) c
      = K.add (negO K Q p (2 * (p + 1) + i) c)
          (mulS K (2 * c) (K.mul (FF K Q (2 * (p + 1) + i + 1)) (FF K Q (2 * e + i + 1)))) := by
  unfold negO
  have r0 : 2 * (p + 1) + i - (p + 1 + c) = e + i := by
    rw [show 2 * (p + 1) + i = (p + 1 + c) + (e + i) by rw [← hc]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  have r1 : 2 * (p + 1) + i + 1 - (p + 1 + c) = e + i + 1 := by
    rw [show 2 * (p + 1) + i + 1 = (p + 1 + c) + (e + i + 1) by rw [← hc]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  rw [r0, r1]
  show mulS K (2 * c) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * c)) (e + i))
      (wgt K Q (2 * (p + 1) + 2 + 2 * (e + i)) (2 * c))) = _
  rw [HeatLRPair.mulS_add K, show 2 * (p + 1) + 2 + 2 * (e + i) = 2 * c + 2 * (2 * e + i + 1) by
      rw [← hc]; lib_nat, DiagBox.wgt_ff K Q (2 * c) (2 * e + i + 1),
    show 2 * c + (2 * e + i + 1) = 2 * (p + 1) + i + 1 by rw [← hc]; lib_nat]

theorem box_stepO (Q : R) (p i : Nat) :
    BoxO K Q p (2 * (p + 1) + i + 1)
      = K.add (BoxO K Q p (2 * (p + 1) + i)) (K.mul (FF K Q (2 * (p + 1) + i + 1)) (OD K Q p i)) := by
  have hP : QBinom.sumN K (posO K Q p (2 * (p + 1) + i + 1)) (p + 1)
      = K.add (QBinom.sumN K (posO K Q p (2 * (p + 1) + i)) (p + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (2 * (p + 1) + i + 1))
            (FF K Q (2 * (p - c) + i + 2)))) (p + 1)) := by
    rw [← QBinom.sumN_add]
    exact ThetaDup3.sumN_ext_lt K _ _ (p + 1) (fun c hc =>
      pos_stepO K Q p i c (p - c) (LibNatSub.add_sub_of_le (Nat.le_of_lt_succ hc)))
  have hN : QBinom.sumN K (negO K Q p (2 * (p + 1) + i + 1)) (p + 1 + 1)
      = K.add (QBinom.sumN K (negO K Q p (2 * (p + 1) + i)) (p + 1 + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (2 * (p + 1) + i + 1))
            (FF K Q (2 * (p + 1 - c) + i + 1)))) (p + 1 + 1)) := by
    rw [← QBinom.sumN_add]
    exact ThetaDup3.sumN_ext_lt K _ _ (p + 1 + 1) (fun c hc =>
      neg_stepO K Q p i c (p + 1 - c) (LibNatSub.add_sub_of_le (Nat.le_of_lt_succ hc)))
  have hrP : QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (2 * (p + 1) + i + 1))
        (FF K Q (2 * (p - c) + i + 2)))) (p + 1)
      = QBinom.sumN K (fun e => K.mul (cN K 2) (K.mul (FF K Q (2 * (p + 1) + i + 1)) (FF K Q (2 * e + i + 2))))
          (p + 1) :=
    ThetaDup4.sumN_rev K _ _ (p + 1) (fun c e hce => by
      have hp : c + e = p := Nat.succ.inj hce
      have : p - c = e := by rw [← hp]; exact LibNatSub.add_sub_l _ _
      show mulS K (2 * c + 1) _ = _
      rw [HeatLRPair.mulS_two K (2 * c), this])
  have hIP : QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (2 * (p + 1) + i + 1))
        (FF K Q (2 * (p - c) + i + 2)))) (p + 1)
      = K.mul (cN K 2) (K.mul (FF K Q (2 * (p + 1) + i + 1))
          (QBinom.sumN K (fun e => FF K Q (2 * e + i + 2)) (p + 1))) := by
    rw [hrP, QBinom.sumN_mul, QBinom.sumN_mul]
  have hrN : QBinom.sumN K (fun c => mulS K (2 * (c + 1)) (K.mul (FF K Q (2 * (p + 1) + i + 1))
        (FF K Q (2 * (p + 1 - (c + 1)) + i + 1)))) (p + 1)
      = QBinom.sumN K (fun e => K.mul (cN K 2) (K.mul (FF K Q (2 * (p + 1) + i + 1)) (FF K Q (2 * e + i + 1))))
          (p + 1) :=
    ThetaDup4.sumN_rev K _ _ (p + 1) (fun c e hce => by
      have : p + 1 - (c + 1) = e := by
        rw [show p + 1 = (c + 1) + e by rw [← hce]; lib_nat]; exact LibNatSub.add_sub_l _ _
      show mulS K (2 * c + 1 + 1) _ = _
      rw [HeatLRPair.mulS_two K (2 * c + 1), this])
  have hIN : QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (2 * (p + 1) + i + 1))
        (FF K Q (2 * (p + 1 - c) + i + 1)))) (p + 1 + 1)
      = K.add (K.mul (FF K Q (2 * (p + 1) + i + 1)) (FF K Q (2 * (p + 1) + i + 1)))
          (K.mul (cN K 2) (K.mul (FF K Q (2 * (p + 1) + i + 1))
            (QBinom.sumN K (fun e => FF K Q (2 * e + i + 1)) (p + 1)))) := by
    rw [QBinom.sumN_shift K _ (p + 1), hrN, QBinom.sumN_mul, QBinom.sumN_mul]
    try rfl
  have hOD : OD K Q p i
      = K.add (K.neg (K.mul (cN K (2 * p + 2)) (FF K Q (2 * (p + 1) + i + 1))))
          (K.add (K.mul (Modd K Q p) (QBinom.sumN K (fun e => FF K Q (2 * e + i + 2)) (p + 1)))
            (K.neg (K.mul (Bodd K p) (QBinom.sumN K (fun e => FF K Q (2 * e + i + 1)) (p + 1))))) := by
    show K.add (K.neg (K.mul (cN K (2 * p + 2)) (FF K Q (2 * (p + 1) + i + 1))))
        (QBinom.sumN K (fun e => K.add (K.mul (Modd K Q p) (FF K Q (2 * e + i + 2)))
          (K.neg (K.mul (Bodd K p) (FF K Q (2 * e + i + 1))))) (p + 1)) = _
    rw [QBinom.sumN_add, QBinom.sumN_mul, DiagBox.sumN_negmul K]
  unfold BoxO
  rw [hP, hN, hIP, hIN, hOD]
  unfold Modd Bodd
  rw [cN_split K 2 (2 * p + 2) (2 * (2 * p + 2)) rfl]
  generalize QBinom.sumN K (posO K Q p (2 * (p + 1) + i)) (p + 1) = P0
  generalize QBinom.sumN K (negO K Q p (2 * (p + 1) + i)) (p + 1 + 1) = N0
  generalize QBinom.sumN K (fun e => FF K Q (2 * e + i + 2)) (p + 1) = SX
  generalize QBinom.sumN K (fun e => FF K Q (2 * e + i + 1)) (p + 1) = SY
  generalize FF K Q (2 * (p + 1) + i + 1) = F
  generalize cN K (2 * p + 3) = a; generalize pwR K Q (4 * p + 5) = u
  generalize cN K (2 * p + 2) = b; generalize cN K 2 = two
  lib_ring

theorem od_cross (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p i : Nat) :
    O.le (K.mul (FF K Q (2 * (p + 1) + i + 1)) (OD K Q p (i + 1)))
      (K.mul (FF K Q (2 * (p + 1) + i + 1 + 1)) (OD K Q p i)) := by
  have sm := DiagSum.sum_cross K O (FF K Q (2 * (p + 1) + i + 1)) (FF K Q (2 * (p + 1) + i + 1 + 1))
    (fun e => Td K Q (Modd K Q p) (Bodd K p) (2 * e + i + 1))
    (fun e => Td K Q (Modd K Q p) (Bodd K p) (2 * e + (i + 1) + 1)) (p + 1) (by
      intro e he
      obtain ⟨c, hc⟩ := Nat.le.dest (Nat.le_of_lt_succ he)
      subst hc
      have x := crossCo K O h1 h10 Q hQ0 hQ1 h19 c (2 * e + i) e (2 * (e + c + 1) + i + 1) (by lib_nat)
      rw [show c + e = e + c by lib_nat] at x
      exact x)
  have top : O.le (K.mul (FF K Q (2 * (p + 1) + i + 1))
        (K.neg (K.mul (cN K (2 * p + 2)) (FF K Q (2 * (p + 1) + i + 1 + 1)))))
      (K.mul (FF K Q (2 * (p + 1) + i + 1 + 1)) (K.neg (K.mul (cN K (2 * p + 2)) (FF K Q (2 * (p + 1) + i + 1))))) :=
    N0Close.le_eq K O _ _ (by
      generalize FF K Q (2 * (p + 1) + i + 1) = x; generalize FF K Q (2 * (p + 1) + i + 1 + 1) = y
      generalize cN K (2 * p + 2) = b; lib_ring)
  have t := O.add_le_add _ _ _ _ top sm
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
  · show K.mul (FF K Q (2 * (p + 1) + i + 1))
        (K.add (K.neg (K.mul (cN K (2 * p + 2)) (FF K Q (2 * (p + 1) + i + 1 + 1))))
          (QBinom.sumN K (fun e => Td K Q (Modd K Q p) (Bodd K p) (2 * e + (i + 1) + 1)) (p + 1)))
      = K.add (K.mul (FF K Q (2 * (p + 1) + i + 1))
            (K.neg (K.mul (cN K (2 * p + 2)) (FF K Q (2 * (p + 1) + i + 1 + 1)))))
          (K.mul (FF K Q (2 * (p + 1) + i + 1))
            (QBinom.sumN K (fun e => Td K Q (Modd K Q p) (Bodd K p) (2 * e + (i + 1) + 1)) (p + 1)))
    generalize FF K Q (2 * (p + 1) + i + 1) = a
    generalize K.neg (K.mul (cN K (2 * p + 2)) (FF K Q (2 * (p + 1) + i + 1 + 1))) = x
    generalize QBinom.sumN K (fun e => Td K Q (Modd K Q p) (Bodd K p) (2 * e + (i + 1) + 1)) (p + 1) = y
    lib_ring
  · show K.add (K.mul (FF K Q (2 * (p + 1) + i + 1 + 1))
            (K.neg (K.mul (cN K (2 * p + 2)) (FF K Q (2 * (p + 1) + i + 1)))))
          (K.mul (FF K Q (2 * (p + 1) + i + 1 + 1))
            (QBinom.sumN K (fun e => Td K Q (Modd K Q p) (Bodd K p) (2 * e + i + 1)) (p + 1)))
      = K.mul (FF K Q (2 * (p + 1) + i + 1 + 1))
        (K.add (K.neg (K.mul (cN K (2 * p + 2)) (FF K Q (2 * (p + 1) + i + 1))))
          (QBinom.sumN K (fun e => Td K Q (Modd K Q p) (Bodd K p) (2 * e + i + 1)) (p + 1)))
    generalize FF K Q (2 * (p + 1) + i + 1 + 1) = a
    generalize K.neg (K.mul (cN K (2 * p + 2)) (FF K Q (2 * (p + 1) + i + 1))) = x
    generalize QBinom.sumN K (fun e => Td K Q (Modd K Q p) (Bodd K p) (2 * e + i + 1)) (p + 1) = y
    lib_ring

theorem od_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p i : Nat)
    (h : O.le (OD K Q p i) K.zero) : O.le (OD K Q p (i + 1)) K.zero := by
  have x := od_cross K O h1 h10 Q hQ0 hQ1 h19 p i
  have y := N0CellC.mul_le_l K O _ _ _ (ff_nn K O h1 Q hQ0 (2 * (p + 1) + i + 1 + 1)) h
  have hne := DiagSum.ff_ne K O h1 h10 Q hQ0 hQne (2 * (p + 1) + i)
  apply O.pos_cancel _ _ (FF K Q (2 * (p + 1) + i + 1)) (ff_nn K O h1 Q hQ0 _) hne
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ x (O.le_trans _ _ _ y
    (N0Close.le_eq K O _ _ ?_)))
  · generalize FF K Q (2 * (p + 1) + i + 1) = a; generalize OD K Q p (i + 1) = d; lib_ring
  · generalize FF K Q (2 * (p + 1) + i + 1) = a; generalize FF K Q (2 * (p + 1) + i + 1 + 1) = b; lib_ring

theorem od_stay (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p i : Nat)
    (h : O.le (OD K Q p i) K.zero) : ∀ m, O.le (OD K Q p (i + m)) K.zero
  | 0 => h
  | m + 1 => od_step K O h1 h10 Q hQ0 hQne hQ1 h19 p (i + m) (od_stay h1 h10 Q hQ0 hQne hQ1 h19 p i h m)

/-- **after the first nonpositive step the odd box difference is nonincreasing** (0 < Q, 20Q ≤ 19) -/
theorem boxO_dec (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p i : Nat)
    (h : O.le (OD K Q p i) K.zero) : ∀ m, O.le (BoxO K Q p (2 * (p + 1) + i + m)) (BoxO K Q p (2 * (p + 1) + i))
  | 0 => O.le_refl _
  | m + 1 => by
    have d := od_stay K O h1 h10 Q hQ0 hQne hQ1 h19 p i h m
    have mm := N0CellC.mul_le_l K O _ _ (FF K Q (2 * (p + 1) + (i + m) + 1)) (ff_nn K O h1 Q hQ0 _) d
    have st := box_stepO K Q p (i + m)
    have a := O.add_le_add _ _ _ _ (O.le_refl (BoxO K Q p (2 * (p + 1) + (i + m)))) mm
    rw [← st] at a
    rw [show 2 * (p + 1) + (i + m) + 1 = 2 * (p + 1) + i + (m + 1) by lib_nat,
      show 2 * (p + 1) + (i + m) = 2 * (p + 1) + i + m by lib_nat] at a
    exact O.le_trans _ _ _ a (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring))
      (boxO_dec h1 h10 Q hQ0 hQne hQ1 h19 p i h m))

end DiagOddBox

#print axioms DiagOddBox.pos_stepO
#print axioms DiagOddBox.neg_stepO
#print axioms DiagOddBox.box_stepO
#print axioms DiagOddBox.od_cross
#print axioms DiagOddBox.od_step
#print axioms DiagOddBox.od_stay
#print axioms DiagOddBox.boxO_dec
