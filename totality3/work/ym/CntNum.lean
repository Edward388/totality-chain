/-
  ym/CntNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15fr): **the numbers of links, plaquettes and classes are below W**.
    The box has the sides 2^(k+1), 2^(k+2), 2^(k+2), 2^(k+2); X = (2^k)^4 ≥ 4096 and X³ ≤ W.
    cnt       links, plaquettes, sites, the constants of the torus and of the commutators
    dln       the order of the weights on the group:  2 ((P² + 2)²)^b ≤ 2^(W^4) for P = E^4 W^13
    wm        2 (W³ + 2)² ≤ W^7
    sq6 cm5   the same with the powers of y
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CstPow

namespace CntNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open TreeAll AxOne
open SU2Char (cN)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm)
open PeakSum (cn)
open OneRat (cm)
open MonNum (m m_mul nn mono)
open LamPick (pw_mono)

theorem cx {X W : Nat} (h : 4096 ≤ X) (hw : X * (X * X) ≤ W) (c : Nat) (hc : c ≤ 4096) : c * X ≤ W := by
  refine Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hc h) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one X).symm) (Nat.mul_le_mul (Nat.le_refl X) (Nat.le_trans (by decide : 1 ≤ 4096) h)))) hw

theorem cx2 {X W : Nat} (h : 4096 ≤ X) (hw : X * (X * X) ≤ W) (c : Nat) (hc : c ≤ 4096) : c * (X * X) ≤ W :=
  Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hc h) (Nat.le_refl _)) hw

theorem one_x {X : Nat} (h : 4096 ≤ X) (c : Nat) (hc : c ≤ 4096) : c ≤ X := Nat.le_trans hc h

theorem asc (a b X : Nat) : a * (b * X) = (a * b) * X := by lib_nat
theorem dst (a b X : Nat) : a * X + b * X = (a + b) * X := by lib_nat
theorem ds3 (a X : Nat) : a * X + a * X + a * X = (a + a + a) * X := by lib_nat
theorem h3 (a b X : Nat) : X + a * X * b = (1 + a * b) * X := by lib_nat
theorem c3 (a X : Nat) : X * (a * X) = a * (X * X) := by lib_nat
theorem nt4 (a b c X : Nat) : a * X * (b * X) + (b * (X * X) + c * (X * X)) + a * X * (b * X) = (a * b + (b + c) + a * b) * (X * X) := by lib_nat
theorem q1 (c x : Nat) : x * c * (x * c * c * (x * c * c * (x * c * c))) = (c * (c * c * (c * c * (c * c)))) * (x * (x * (x * x))) := by lib_nat
theorem q2 (c x : Nat) : x * c * c * (x * c * c * (x * c * c * (x * c * c))) = (c * c * (c * c * (c * c * (c * c)))) * (x * (x * (x * x))) := by lib_nat
theorem as2 (x a b : Nat) : x * a * b = x * (a * b) := by lib_nat

/-- **the counts** -/
theorem cnt (k W : Nat) (T : Trs (k + 1) (k + 1 + 1)) (T2 : Trs (k + 1 + 1) (k + 1 + 1)) (S : Sg T) (S2 : Sg T2) (hx : 8 ≤ 2 ^ k)
    (hw : (2 ^ k * (2 ^ k * (2 ^ k * 2 ^ k))) * ((2 ^ k * (2 ^ k * (2 ^ k * 2 ^ k))) * (2 ^ k * (2 ^ k * (2 ^ k * 2 ^ k)))) ≤ W) :
    (T.b + S.b ≤ W ∧ T2.b + S2.b ≤ W) ∧ (S.b + S2.b ≤ W ∧ 280 * (S.b + S2.b) ≤ W) ∧ T2.v + T2.v ≤ W ∧
    (6 * (2 ^ (k + 1) * (2 ^ (k + 1 + 1) * (2 ^ (k + 1 + 1) * 2 ^ (k + 1 + 1)))) ≤ W ∧ 6 * (2 ^ (k + 1 + 1) * (2 ^ (k + 1 + 1) * (2 ^ (k + 1 + 1) * 2 ^ (k + 1 + 1)))) ≤ W) ∧
    TorFlat.Nt T.v (2 ^ (k + 1 + 1)) ≤ W ∧ 16 * (2 ^ (k + 1 + 1) * 2 ^ (k + 1 + 1)) ≤ W := by
  have v1 := LatExp.v_e T
  have v2 := LatExp.v_e T2
  have b1 := LatExp.b_e S
  have b2 := LatExp.b_e S2
  have tb1 := Sg.two S
  have tb2 := Sg.two S2
  change T.v + 1 = 2 ^ k * 2 * (2 ^ k * 2 * 2 * (2 ^ k * 2 * 2 * (2 ^ k * 2 * 2))) at v1
  change T2.v + 1 = 2 ^ k * 2 * 2 * (2 ^ k * 2 * 2 * (2 ^ k * 2 * 2 * (2 ^ k * 2 * 2))) at v2
  change _ ∧ _ ∧ _ ∧ (6 * (2 ^ k * 2 * (2 ^ k * 2 * 2 * (2 ^ k * 2 * 2 * (2 ^ k * 2 * 2)))) ≤ W ∧ 6 * (2 ^ k * 2 * 2 * (2 ^ k * 2 * 2 * (2 ^ k * 2 * 2 * (2 ^ k * 2 * 2)))) ≤ W) ∧ TorFlat.Nt T.v (2 ^ k * 2 * 2) ≤ W ∧ 16 * (2 ^ k * 2 * 2 * (2 ^ k * 2 * 2)) ≤ W
  generalize 2 ^ k = x at hx hw v1 v2 ⊢
  have e1 : x * 2 * (x * 2 * 2 * (x * 2 * 2 * (x * 2 * 2))) = 128 * (x * (x * (x * x))) := q1 2 x
  have e2 : x * 2 * 2 * (x * 2 * 2 * (x * 2 * 2 * (x * 2 * 2))) = 256 * (x * (x * (x * x))) := q2 2 x
  have hX : 4096 ≤ x * (x * (x * x)) := Nat.mul_le_mul hx (Nat.mul_le_mul hx (Nat.mul_le_mul hx hx))
  have hL : x * 2 * 2 ≤ x * (x * (x * x)) := by
    refine Nat.le_trans (Nat.le_of_eq (as2 x 2 2)) (Nat.mul_le_mul (Nat.le_refl x) ?_)
    exact Nat.le_trans (by decide : 2 * 2 ≤ 8 * (8 * 8)) (Nat.mul_le_mul hx (Nat.mul_le_mul hx hx))
  rw [e1] at v1 ⊢
  rw [e2] at v2 ⊢
  generalize x * (x * (x * x)) = X at hw v1 v2 hX hL ⊢
  generalize x * 2 * 2 = L at hL ⊢
  have w1 : T.v ≤ 128 * X := Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq v1)
  have w2 : T2.v ≤ 256 * X := Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq v2)
  have x4 : 4 ≤ X := one_x hX 4 (by decide)
  have s1 : S.b ≤ 385 * X := by
    rw [b1]
    refine Nat.le_trans (Nat.add_le_add x4 (Nat.mul_le_mul w1 (Nat.le_refl 3))) (Nat.le_of_eq (h3 128 3 X))
  have s2 : S2.b ≤ 769 * X := by
    rw [b2]
    refine Nat.le_trans (Nat.add_le_add x4 (Nat.mul_le_mul w2 (Nat.le_refl 3))) (Nat.le_of_eq (h3 256 3 X))
  have n1 : S.b + S2.b ≤ 1154 * X := Nat.le_trans (Nat.add_le_add s1 s2) (Nat.le_of_eq (dst 385 769 X))
  refine ⟨⟨?_, ?_⟩, ⟨Nat.le_trans n1 (cx hX hw _ (by decide)), ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [tb1]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add s1 s1) s1) (Nat.le_trans (Nat.le_of_eq (ds3 385 X : 385 * X + 385 * X + 385 * X = 1155 * X)) (cx hX hw _ (by decide)))
  · rw [tb2]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add s2 s2) s2) (Nat.le_trans (Nat.le_of_eq (ds3 769 X : 769 * X + 769 * X + 769 * X = 2307 * X)) (cx hX hw _ (by decide)))
  · refine Nat.le_trans (Nat.mul_le_mul (one_x hX 280 (by decide)) n1) (Nat.le_trans (Nat.le_of_eq (c3 1154 X)) (cx2 hX hw 1154 (by decide)))
  · exact Nat.le_trans (Nat.add_le_add w2 w2) (Nat.le_trans (Nat.le_of_eq (dst 256 256 X : 256 * X + 256 * X = 512 * X)) (cx hX hw _ (by decide)))
  · exact Nat.le_trans (Nat.le_of_eq (asc 6 128 X : 6 * (128 * X) = 768 * X)) (cx hX hw _ (by decide))
  · exact Nat.le_trans (Nat.le_of_eq (asc 6 256 X : 6 * (256 * X) = 1536 * X)) (cx hX hw _ (by decide))
  · unfold TorFlat.Nt
    have a := Nat.mul_le_mul w1 (Nat.mul_le_mul (Nat.le_refl 3) hL)
    have b := Nat.mul_le_mul (Nat.le_refl 32) (Nat.mul_le_mul hL hL)
    have c : 3 * L ≤ 3 * (X * X) := Nat.mul_le_mul (Nat.le_refl 3) (Nat.le_trans hL (Nat.le_trans (Nat.le_of_eq (Nat.one_mul X).symm) (Nat.mul_le_mul (one_x hX 1 (by decide)) (Nat.le_refl X))))
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add a (Nat.add_le_add c b)) a) (Nat.le_trans (Nat.le_of_eq (nt4 128 3 32 X)) (cx2 hX hw 803 (by decide)))
  · exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 16) (Nat.mul_le_mul hL hL)) (cx2 hX hw 16 (by decide))

theorem pwm (a b : Nat) : ∀ r, (a ^ b) ^ r = a ^ (b * r)
  | 0 => rfl
  | r + 1 => by
    show (a ^ b) ^ r * a ^ b = a ^ (b * r + b)
    rw [pwm a b r, WidNum.pwa]

theorem p2 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) h

/-- **the order of the weights on the group** -/
theorem dln (W E t b : Nat) (hW : 65536 ≤ W) (h1 : W ≤ 2 ^ t) (h2 : E ≤ 2 ^ t) (t1 : 16 ≤ t) (ht : t ≤ W) (hb : b ≤ W) :
    2 * ((E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + 2) * (E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + 2)) ^ b ≤ 2 ^ (W ^ 4) := by
  have a : E ^ 4 * W ^ 13 ≤ 2 ^ (17 * t) := by
    refine Nat.le_trans (Nat.mul_le_mul (pw_mono _ _ h2 4) (pw_mono _ _ h1 13)) (Nat.le_of_eq ?_)
    rw [pwm, pwm, ← WidNum.pwa]
    exact congrArg (fun u => 2 ^ u) (by lib_nat)
  have b' : E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) + 2 ≤ 2 ^ (34 * t + 1) := by
    have c := Nat.mul_le_mul a a
    rw [← WidNum.pwa, show 17 * t + 17 * t = 34 * t by lib_nat] at c
    have d : 2 ≤ 2 ^ (34 * t) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (p2 (Nat.mul_le_mul (by decide : 1 ≤ 34) (Nat.le_trans (by decide : 1 ≤ 16) t1)))
    refine Nat.le_trans (Nat.add_le_add c d) (Nat.le_of_eq ?_)
    show _ = 2 ^ (34 * t) * 2
    generalize 2 ^ (34 * t) = u
    lib_nat
  have c := Nat.mul_le_mul b' b'
  rw [← WidNum.pwa] at c
  have d := Nat.mul_le_mul (Nat.le_refl 2) (pw_mono _ _ c b)
  rw [pwm] at d
  refine Nat.le_trans d (Nat.le_trans (Nat.le_of_eq (?_ : _ = 2 ^ ((34 * t + 1 + (34 * t + 1)) * b + 1))) (p2 ?_))
  · show _ = 2 ^ ((34 * t + 1 + (34 * t + 1)) * b) * 2
    exact Nat.mul_comm _ _
  · have w1 : 1 ≤ W := Nat.le_trans (by decide) hW
    have e1 : 34 * t + 1 + (34 * t + 1) ≤ 70 * W := Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl 34) ht) w1) (Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl 34) ht) w1)) (Nat.le_of_eq (by lib_nat))
    have e2 := Nat.add_le_add (Nat.mul_le_mul e1 hb) (Nat.mul_le_mul w1 w1)
    refine Nat.le_trans e2 (Nat.le_trans (Nat.le_of_eq (by lib_nat : 70 * W * W + W * W = 71 * (W * W))) ?_)
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (Nat.le_trans (by decide : 71 ≤ 65536) hW) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one W).symm) (Nat.mul_le_mul (Nat.le_refl W) w1))) (Nat.le_refl (W * W))) (Nat.le_of_eq ?_)
    show _ = 1 * W * W * W * W
    lib_nat

theorem wm (W : Nat) (hW : 65536 ≤ W) : 2 * ((W ^ 3 + 2) * (W ^ 3 + 2)) ≤ W ^ 7 := by
  have w1 : 1 ≤ W := Nat.le_trans (by decide) hW
  have a : 2 ≤ W ^ 3 := by
    show 2 ≤ 1 * W * W * W
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 1) w1) w1) (Nat.le_trans (by decide : 2 ≤ 65536) hW)
  have b := Nat.add_le_add_left a (W ^ 3)
  refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) (Nat.mul_le_mul b b)) ?_
  rw [show W ^ 7 = W ^ 1 * (W ^ 3 * W ^ 3) by rw [← WidNum.pwa W 3 3, ← WidNum.pwa W 1 6]]
  refine Nat.le_trans (Nat.le_of_eq (?_ : _ = 8 * (W ^ 3 * W ^ 3))) (Nat.mul_le_mul (Nat.le_trans (Nat.le_trans (by decide : 8 ≤ 65536) hW) (Nat.le_of_eq (Nat.one_mul W).symm)) (Nat.le_refl _))
  generalize W ^ 3 = u
  lib_nat

section
variable (W : Nat) (y z : Q) (hy : ratR.mul (cN ratR W) y = ratR.one) (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (z1 : ratO.le z ratR.one) (yb : ratO.le (ratR.mul (cN ratR 65536) y) ratR.one)

include hy y0 in
theorem cy (a : Nat) (h : a ≤ W) : ratO.le (ratR.mul (cN ratR a) y) ratR.one := by
  rw [← hy]
  exact mm _ _ _ _ (cn _) y0 (RatPick.cmo h) (ratO.le_refl _)

include hy y0 in
theorem sq2 (a : Nat) (h : a ≤ W) : ratO.le (ratR.mul (ratR.mul (cN ratR a) (cN ratR a)) (m y z 2 0)) ratR.one := by
  have c := cy W y hy y0 a h
  have d := mm _ _ _ _ (mn (cn a) y0) (ratO.le_trans _ _ _ (mn (cn a) y0) c) c c
  rw [ratR.one_mul] at d
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) d
  show ratR.mul _ (ratR.mul (ratR.mul (ratR.mul ratR.one y) y) ratR.one) = _
  generalize cN ratR a = x
  lib_ring

include hy y0 z0 z1 yb in
theorem sq6 (a : Nat) (h : a ≤ W) : ratO.le (ratR.mul (cN ratR (a * a)) (m y z 6 0)) ratR.one := by
  rw [cm]
  exact ratO.le_trans _ _ _ (mm _ _ _ _ (mn (cn a) (cn a)) (nn y z y0 z0 2 0) (ratO.le_refl _) (mono y z y0 z0 z1 (ErrNum.y4 y y0 yb) 2 0 4 0)) (sq2 W y z hy y0 a h)

include hy y0 z0 z1 yb in
/-- the constant of the masses -/
theorem cm5 (a : Nat) (h : a ≤ W) : ratO.le (ratR.mul (TreeMass.Cm 4 a) (m y z 5 0)) ratR.one := by
  have s := sq2 W y z hy y0 a h
  have p := ErrNum.pay y z y0 z0 yb 34 (by decide) 2 0
  have o00 : m y z 0 0 = ratR.one := by
    show ratR.mul ratR.one ratR.one = ratR.one
    lib_ring
  have k2 := mono y z y0 z0 z1 (ErrNum.y4 y y0 yb) 0 0 2 0
  change ratO.le (m y z 2 0) (m y z 0 0) at k2
  rw [o00] at k2
  have e5 : m y z 5 0 = ratR.mul (m y z 2 0) (m y z 3 0) := (m_mul y z 2 0 3 0).symm
  have c34 : cN ratR 34 = ratR.add (ratR.add ratR.one ratR.one) (ratR.mul (cN ratR 32) ratR.one) := by
    have a4 : cN ratR 34 = ratR.add (cN ratR 2) (cN ratR 32) := SU2Char.cN_add ratR 2 32
    rw [a4, StpPick.c2e]
    generalize cN ratR 32 = w
    lib_ring
  have c32 : cN ratR 32 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (cN ratR 4) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) := by
    rw [← StpPick.c2e, ← cm, ← cm, ← cm]
  rw [e5]
  change ratO.le (ratR.mul (cN ratR 34) (m y z 3 0)) (m y z 2 0) at p
  have q2 := nn y z y0 z0 2 0
  have q3 := nn y z y0 z0 3 0
  rw [c34] at p
  have c0 := cn 32
  have e : TreeMass.Cm 4 a = ratR.add (ratR.add ratR.one ratR.one) (ratR.mul (cN ratR 32) (ratR.mul (cN ratR a) (cN ratR a))) := by
    rw [c32]
    unfold TreeMass.Cm OpHodge.t2
    generalize cN ratR 4 = f
    generalize cN ratR a = x
    lib_ring
  rw [e]
  generalize m y z 2 0 = u at s k2 p q2 ⊢
  generalize m y z 3 0 = v at p q3 ⊢
  generalize cN ratR 32 = f at p c0 ⊢
  generalize ratR.mul (cN ratR a) (cN ratR a) = w at s ⊢
  refine of_cert ratR ratO _ _ _ (an (an (mn (mn c0 q3) (sb s)) (mn (mn (an o1 o1) q3) (sb k2))) (an (sb p) (sb k2))) ?_
  lib_ring
end

end CntNum
#print axioms CntNum.cx
#print axioms CntNum.cx2
#print axioms CntNum.one_x
#print axioms CntNum.cnt
#print axioms CntNum.pwm
#print axioms CntNum.p2
#print axioms CntNum.dln
#print axioms CntNum.wm
#print axioms CntNum.cy
#print axioms CntNum.sq2
#print axioms CntNum.sq6
#print axioms CntNum.cm5
#print axioms CntNum.asc
#print axioms CntNum.dst
#print axioms CntNum.ds3
#print axioms CntNum.h3
#print axioms CntNum.c3
#print axioms CntNum.nt4
#print axioms CntNum.q1
#print axioms CntNum.q2
#print axioms CntNum.as2
