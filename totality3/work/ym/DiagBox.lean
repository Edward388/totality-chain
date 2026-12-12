/-
  ym/DiagBox — T45, G78m 6f-A′-2f: the box step of the even-n heat-lr difference is F(2L+2)·DS (L ≥ 2p+1), so for
  20Q ≤ 19 the box difference is nonincreasing in L from L = 2p + 1 on.  For n = 2p, p = q + 1 (HeatAsmG ranges),
      BoxE L = (2p+2)Q^{4p+3} Σ_{c≤p} μ_{2c} Σ_{t<L−(p+c)} wgt(2p+2+2t, 2c) − (2p+1) Σ_{c≤p} μ_{2c+1} Σ_{t<L−(p+c+1)} wgt(2p+3+2t, 2c+1)
  (= (2p+2)Q^{4p+3}·4q²c_{2p}(L) − (2p+1)·4q²c_{2p+1}(L) by HeatAsmG.cgc_evenG/oddG).  At L = 2p+1+i every diagonal
  gains one term: wgt(2c + 2b, 2c) = FF(L+1)·FF(b) on the positive side (b = 2e+i+2, e = p − c) and
  wgt(2c+1 + 2b, 2c+1) = FF(L+1)·FF(b) on the negative side (b = 2e+i+1).
    wgt_ff              wgt(d + 2b, d) = FF(d+b)·FF(b)
    pos_step, neg_step  one diagonal, L → L + 1
    box_step            BoxE(L+1) = BoxE L + FF(L+1)·DS q (i+1),   L = 2(q+1) + 1 + i
    box_dec, box_dec_all   BoxE(L + m) ≤ BoxE L    (0 < Q, 20Q ≤ 19)
  Lean 4 core only, no axioms.
-/
import ym.DiagBase
import ym.HeatAsmG

namespace DiagBox

open YMChain LinkIntegral SU2Char HeatR HeatCg DiagStep DiagSum

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def posD (Q : R) (q L c : Nat) : R :=
  mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * (q + 1) + 2 + 2 * t) (2 * c)) (L - (q + 1 + c)))

def negD (Q : R) (q L c : Nat) : R :=
  mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * (q + 1) + 3 + 2 * t) (2 * c + 1)) (L - (q + 1 + c + 1)))

def BoxE (Q : R) (q L : Nat) : R :=
  K.add (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3)) (QBinom.sumN K (posD K Q q L) (q + 1 + 1))))
    (K.neg (K.mul (cN K (2 * (q + 1) + 1)) (QBinom.sumN K (negD K Q q L) (q + 1 + 1))))

theorem wgt_ff (Q : R) (d b : Nat) : wgt K Q (d + 2 * b) d = K.mul (FF K Q (d + b)) (FF K Q b) := by
  unfold HeatR.wgt FF
  rw [cN_sum K (d * d) (2 * (d + b) * (2 * b)) ((d + 2 * b) * (d + 2 * b)) (by lib_nat),
    pw_split K Q (2 * (d + b) * (d + b)) (2 * b * b) ((d + 2 * b) * (d + 2 * b) + d * d) (by lib_nat),
    cN_split K (2 * (d + b)) (2 * b) (2 * (d + b) * (2 * b)) rfl]
  generalize cN K (d * d) = x0; generalize cN K (2 * (d + b)) = x1; generalize cN K (2 * b) = x2
  generalize pwR K Q (2 * (d + b) * (d + b)) = y1; generalize pwR K Q (2 * b * b) = y2; lib_ring

theorem pos_step (Q : R) (q i c e : Nat) (hc : c + e = q + 1) :
    posD K Q q (2 * (q + 1) + 1 + i + 1) c
      = K.add (posD K Q q (2 * (q + 1) + 1 + i) c)
          (mulS K (2 * c) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1)) (FF K Q (2 * e + i + 2)))) := by
  unfold posD
  have r0 : 2 * (q + 1) + 1 + i - (q + 1 + c) = e + 1 + i := by
    rw [show 2 * (q + 1) + 1 + i = (q + 1 + c) + (e + 1 + i) by rw [← hc]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  have r1 : 2 * (q + 1) + 1 + i + 1 - (q + 1 + c) = e + 1 + i + 1 := by
    rw [show 2 * (q + 1) + 1 + i + 1 = (q + 1 + c) + (e + 1 + i + 1) by rw [← hc]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  rw [r0, r1]
  show mulS K (2 * c) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (q + 1) + 2 + 2 * t) (2 * c)) (e + 1 + i))
      (wgt K Q (2 * (q + 1) + 2 + 2 * (e + 1 + i)) (2 * c))) = _
  rw [HeatLRPair.mulS_add K, show 2 * (q + 1) + 2 + 2 * (e + 1 + i) = 2 * c + 2 * (2 * e + i + 2) by
      rw [← hc]; lib_nat, wgt_ff K Q (2 * c) (2 * e + i + 2),
    show 2 * c + (2 * e + i + 2) = 2 * (q + 1) + 1 + i + 1 by rw [← hc]; lib_nat]

theorem neg_step (Q : R) (q i c e : Nat) (hc : c + e = q + 1) :
    negD K Q q (2 * (q + 1) + 1 + i + 1) c
      = K.add (negD K Q q (2 * (q + 1) + 1 + i) c)
          (mulS K (2 * c + 1) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1)) (FF K Q (2 * e + i + 1)))) := by
  unfold negD
  have r0 : 2 * (q + 1) + 1 + i - (q + 1 + c + 1) = e + i := by
    rw [show 2 * (q + 1) + 1 + i = (q + 1 + c + 1) + (e + i) by rw [← hc]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  have r1 : 2 * (q + 1) + 1 + i + 1 - (q + 1 + c + 1) = e + i + 1 := by
    rw [show 2 * (q + 1) + 1 + i + 1 = (q + 1 + c + 1) + (e + i + 1) by rw [← hc]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  rw [r0, r1]
  show mulS K (2 * c + 1) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (q + 1) + 3 + 2 * t) (2 * c + 1)) (e + i))
      (wgt K Q (2 * (q + 1) + 3 + 2 * (e + i)) (2 * c + 1))) = _
  rw [HeatLRPair.mulS_add K, show 2 * (q + 1) + 3 + 2 * (e + i) = (2 * c + 1) + 2 * (2 * e + i + 1) by
      rw [← hc]; lib_nat, wgt_ff K Q (2 * c + 1) (2 * e + i + 1),
    show 2 * c + 1 + (2 * e + i + 1) = 2 * (q + 1) + 1 + i + 1 by rw [← hc]; lib_nat]

theorem sumN_negmul (B : R) (g : Nat → R) : ∀ n,
    QBinom.sumN K (fun e => K.neg (K.mul B (g e))) n = K.neg (K.mul B (QBinom.sumN K g n))
  | 0 => by show K.zero = K.neg (K.mul B K.zero); lib_ring
  | n + 1 => by
    show K.add (QBinom.sumN K (fun e => K.neg (K.mul B (g e))) n) (K.neg (K.mul B (g n)))
      = K.neg (K.mul B (K.add (QBinom.sumN K g n) (g n)))
    rw [sumN_negmul B g n]
    generalize QBinom.sumN K g n = s; generalize g n = x; lib_ring

theorem box_step (Q : R) (q i : Nat) :
    BoxE K Q q (2 * (q + 1) + 1 + i + 1)
      = K.add (BoxE K Q q (2 * (q + 1) + 1 + i)) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1)) (DS K Q q (i + 1))) := by
  -- the increments, with e = q + 1 − c
  have hP : QBinom.sumN K (posD K Q q (2 * (q + 1) + 1 + i + 1)) (q + 1 + 1)
      = K.add (QBinom.sumN K (posD K Q q (2 * (q + 1) + 1 + i)) (q + 1 + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1))
            (FF K Q (2 * (q + 1 - c) + i + 2)))) (q + 1 + 1)) := by
    rw [← QBinom.sumN_add]
    exact ThetaDup3.sumN_ext_lt K _ _ (q + 1 + 1) (fun c hc =>
      pos_step K Q q i c (q + 1 - c) (LibNatSub.add_sub_of_le (Nat.le_of_lt_succ hc)))
  have hN : QBinom.sumN K (negD K Q q (2 * (q + 1) + 1 + i + 1)) (q + 1 + 1)
      = K.add (QBinom.sumN K (negD K Q q (2 * (q + 1) + 1 + i)) (q + 1 + 1))
          (QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1))
            (FF K Q (2 * (q + 1 - c) + i + 1)))) (q + 1 + 1)) := by
    rw [← QBinom.sumN_add]
    exact ThetaDup3.sumN_ext_lt K _ _ (q + 1 + 1) (fun c hc =>
      neg_step K Q q i c (q + 1 - c) (LibNatSub.add_sub_of_le (Nat.le_of_lt_succ hc)))
  -- the increment sums in the e-indexing of DS
  have hrP : QBinom.sumN K (fun c => mulS K (2 * (c + 1)) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1))
        (FF K Q (2 * (q + 1 - (c + 1)) + i + 2)))) (q + 1)
      = QBinom.sumN K (fun e => K.mul (cN K 2) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1)) (FF K Q (2 * e + i + 2))))
          (q + 1) :=
    ThetaDup4.sumN_rev K _ _ (q + 1) (fun c e hce => by
      show mulS K (2 * c + 1 + 1) _ = _
      have : q + 1 - (c + 1) = e := by
        rw [show q + 1 = (c + 1) + e by rw [← hce]; lib_nat]; exact LibNatSub.add_sub_l _ _
      rw [HeatLRPair.mulS_two K (2 * c + 1), this])
  have hIP : QBinom.sumN K (fun c => mulS K (2 * c) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1))
        (FF K Q (2 * (q + 1 - c) + i + 2)))) (q + 1 + 1)
      = K.add (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1)) (FF K Q (2 * (q + 1) + i + 2)))
          (K.mul (cN K 2) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1))
            (QBinom.sumN K (fun e => FF K Q (2 * e + i + 2)) (q + 1)))) := by
    rw [QBinom.sumN_shift K _ (q + 1), hrP, QBinom.sumN_mul, QBinom.sumN_mul]
    rfl
  have hrN : QBinom.sumN K (fun c => mulS K (2 * (c + 1) + 1) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1))
        (FF K Q (2 * (q + 1 - (c + 1)) + i + 1)))) (q + 1)
      = QBinom.sumN K (fun e => K.mul (cN K 2) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1)) (FF K Q (2 * e + i + 1))))
          (q + 1) :=
    ThetaDup4.sumN_rev K _ _ (q + 1) (fun c e hce => by
      have : q + 1 - (c + 1) = e := by
        rw [show q + 1 = (c + 1) + e by rw [← hce]; lib_nat]; exact LibNatSub.add_sub_l _ _
      rw [HeatLRPair.mulS_two K (2 * (c + 1)), this])
  have hIN : QBinom.sumN K (fun c => mulS K (2 * c + 1) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1))
        (FF K Q (2 * (q + 1 - c) + i + 1)))) (q + 1 + 1)
      = K.add (K.mul (cN K 2) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1)) (FF K Q (2 * (q + 1) + i + 1))))
          (K.mul (cN K 2) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1))
            (QBinom.sumN K (fun e => FF K Q (2 * e + i + 1)) (q + 1)))) := by
    rw [QBinom.sumN_shift K _ (q + 1), hrN, QBinom.sumN_mul, QBinom.sumN_mul, HeatLRPair.mulS_two K (2 * 0)]
    rfl
  have hDS : DS K Q q (i + 1)
      = K.add (K.add (K.mul (Ap K Q (q + 1)) (FF K Q (2 * (q + 1) + i + 2)))
            (K.neg (K.mul (Bp K (q + 1)) (FF K Q (2 * (q + 1) + i + 1)))))
          (K.add (K.mul (Mp K Q (q + 1)) (QBinom.sumN K (fun e => FF K Q (2 * e + i + 2)) (q + 1)))
            (K.neg (K.mul (Bp K (q + 1)) (QBinom.sumN K (fun e => FF K Q (2 * e + i + 1)) (q + 1))))) := by
    show K.add (K.add (K.mul (Ap K Q (q + 1)) (FF K Q (2 * (q + 1) + i + 2)))
          (K.neg (K.mul (Bp K (q + 1)) (FF K Q (2 * (q + 1) + i + 1)))))
        (QBinom.sumN K (fun e => K.add (K.mul (Mp K Q (q + 1)) (FF K Q (2 * e + i + 2)))
          (K.neg (K.mul (Bp K (q + 1)) (FF K Q (2 * e + i + 1))))) (q + 1)) = _
    rw [QBinom.sumN_add, QBinom.sumN_mul, sumN_negmul K]
  unfold BoxE
  rw [hP, hN, hIP, hIN, hDS]
  unfold Ap Mp Bp
  rw [cN_split K 2 (2 * (q + 1) + 1) (2 * (2 * (q + 1) + 1)) rfl]
  generalize QBinom.sumN K (posD K Q q (2 * (q + 1) + 1 + i)) (q + 1 + 1) = P0
  generalize QBinom.sumN K (negD K Q q (2 * (q + 1) + 1 + i)) (q + 1 + 1) = N0
  generalize QBinom.sumN K (fun e => FF K Q (2 * e + i + 2)) (q + 1) = SX
  generalize QBinom.sumN K (fun e => FF K Q (2 * e + i + 1)) (q + 1) = SY
  generalize FF K Q (2 * (q + 1) + 1 + i + 1) = F
  generalize FF K Q (2 * (q + 1) + i + 2) = X0
  generalize FF K Q (2 * (q + 1) + i + 1) = Y0
  generalize cN K (2 * (q + 1) + 2) = a; generalize pwR K Q (4 * (q + 1) + 3) = u
  generalize cN K (2 * (q + 1) + 1) = b; generalize cN K 2 = two
  lib_ring

/-- **the even box difference is nonincreasing from L = 2p + 1 on** (0 < Q, 20Q ≤ 19) -/
theorem box_dec (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q i : Nat) :
    O.le (BoxE K Q q (2 * (q + 1) + 1 + i + 1)) (BoxE K Q q (2 * (q + 1) + 1 + i)) := by
  have d := DiagBase.ds_all K O h1 h10 Q hQ0 hQne hQ1 h19 q i
  rw [show 0 + 1 + i = i + 1 by lib_nat] at d
  have m := N0CellC.mul_le_l K O _ _ (FF K Q (2 * (q + 1) + 1 + i + 1)) (ff_nn K O h1 Q hQ0 _) d
  rw [box_step K Q q i]
  have a := O.add_le_add _ _ _ _ (O.le_refl (BoxE K Q q (2 * (q + 1) + 1 + i))) m
  exact O.le_trans _ _ _ a (N0Close.le_eq K O _ _ (by lib_ring))

theorem box_dec_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q i : Nat) :
    ∀ m, O.le (BoxE K Q q (2 * (q + 1) + 1 + i + m)) (BoxE K Q q (2 * (q + 1) + 1 + i))
  | 0 => O.le_refl _
  | m + 1 => by
    have s := box_dec K O h1 h10 Q hQ0 hQne hQ1 h19 q (i + m)
    rw [show 2 * (q + 1) + 1 + (i + m) + 1 = 2 * (q + 1) + 1 + i + (m + 1) by lib_nat,
      show 2 * (q + 1) + 1 + (i + m) = 2 * (q + 1) + 1 + i + m by lib_nat] at s
    exact O.le_trans _ _ _ s (box_dec_all h1 h10 Q hQ0 hQne hQ1 h19 q i m)

end DiagBox

#print axioms DiagBox.wgt_ff
#print axioms DiagBox.pos_step
#print axioms DiagBox.neg_step
#print axioms DiagBox.sumN_negmul
#print axioms DiagBox.box_step
#print axioms DiagBox.box_dec
#print axioms DiagBox.box_dec_all
