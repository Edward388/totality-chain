/-
  ym/WidNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15fe): **the widths and the grid numbers for ym/LatWt.lat**.
  W and E are natural numbers, y = 1/W, 1/E = y^60 z, K = E^4 W^13; the short grid has 48 W² / K, the long one 48 W^11 / K.
    v_s, v_l     the half widths are 24 y^251 z^4 and 24 y^242 z^4
    near_t       n (4 v)² ≤ (y^250 z^4)² for a count n ≤ W
    cover        the long grid covers Y + s + d with Y = d = y^242 z^4 and s = 2 y^251 z^4
    coup         W ≤ io y^712 z^12, from io (M + 1) = λ, M + 1 ≤ W^7 and 1 ≤ λ y^720 z^12
    far_a        **io μ' a ≤ n implies a ≤ y^484 z^8** for μ' = y^228 z^4
    wid_t        2 y^484 z^8 + 2 s² ≤ (y^241 z^4)²
    big          (4 (48 W^11)²)³ ≤ K K for E ≥ W^60 and W ≥ 2^16
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ErrNum

namespace WidNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open SU2Char (cN)
open LinkIntegral (pwR)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm)
open PeakSum (cn)
open OneRat (cm)
open StpPick (c2e)
open MonNum (m m_mul nn mono)
open ErrNum (c4e c16e c3e pay y4)

theorem cpw (W : Nat) : ∀ n, cN ratR (W ^ n) = pwR ratR (cN ratR W) n
  | 0 => by
    show ratR.add ratR.one ratR.zero = ratR.one
    lib_ring
  | n + 1 => by
    show cN ratR (W ^ n * W) = ratR.mul (pwR ratR (cN ratR W) n) (cN ratR W)
    rw [cm, cpw W n]

theorem pw_m (a b : Q) : ∀ n, pwR ratR (ratR.mul a b) n = ratR.mul (pwR ratR a n) (pwR ratR b n)
  | 0 => by
    show ratR.one = ratR.mul ratR.one ratR.one
    lib_ring
  | n + 1 => by
    show ratR.mul (pwR ratR (ratR.mul a b) n) (ratR.mul a b) = ratR.mul (ratR.mul (pwR ratR a n) a) (ratR.mul (pwR ratR b n) b)
    rw [pw_m a b n]
    lib_ring

section
variable (W E : Nat) (y z : Q) (hy : ratR.mul (cN ratR W) y = ratR.one) (hz : ratR.mul (cN ratR E) (m y z 60 1) = ratR.one)

include hy in
theorem w_pw (n : Nat) : ratR.mul (cN ratR (W ^ n)) (m y z n 0) = ratR.one := by
  rw [cpw]
  show ratR.mul _ (ratR.mul _ ratR.one) = _
  rw [ratR.mul_comm (pwR ratR y n), ratR.one_mul, ← pw_m, hy]
  exact LinkIntegral.pw_one' ratR n

theorem m_pw (a b : Nat) : ∀ n, pwR ratR (m y z a b) n = m y z (a * n) (b * n)
  | 0 => by
    show ratR.one = ratR.mul ratR.one ratR.one
    lib_ring
  | n + 1 => by
    show ratR.mul (pwR ratR (m y z a b) n) (m y z a b) = m y z (a * n + a) (b * n + b)
    rw [m_pw a b n, m_mul]

include hz in
theorem e_pw (n : Nat) : ratR.mul (cN ratR (E ^ n)) (m y z (60 * n) (1 * n)) = ratR.one := by
  rw [cpw, ← m_pw, ← pw_m, hz]
  exact LinkIntegral.pw_one' ratR n

include hy hz in
/-- the number K = E^4 W^13 -/
theorem k_in : ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (m y z 253 4) = ratR.one := by
  have a := e_pw E y z hz 4
  have b := w_pw W y z hy 13
  rw [cm, ← show ratR.mul (m y z 240 4) (m y z 13 0) = m y z 253 4 from m_mul y z 240 4 13 0]
  refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (E ^ 4)) (m y z (60 * 4) (1 * 4))) (ratR.mul (cN ratR (W ^ 13)) (m y z 13 0))) ?_ (by rw [a, b, ratR.one_mul])
  show _ = ratR.mul (ratR.mul (cN ratR (E ^ 4)) (m y z 240 4)) _
  generalize cN ratR (E ^ 4) = p
  generalize cN ratR (W ^ 13) = q
  generalize m y z 240 4 = r
  generalize m y z 13 0 = s
  lib_ring

include hy hz in
/-- a half width -/
theorem v_g (j c : Nat) (e : 13 = j + c) (v : Q) (h : ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (ratR.add v v) = cN ratR (48 * W ^ j)) : v = ratR.mul (cN ratR 24) (m y z (240 + c) 4) := by
  have k := k_in W E y z hy hz
  have b := w_pw W y z hy j
  have e1 : m y z 253 4 = ratR.mul (m y z (240 + c) 4) (m y z j 0) := by
    rw [m_mul, show 253 = 240 + c + j from by rw [Nat.add_assoc, Nat.add_comm c j, ← e]]
  have d : ratR.add v v = ratR.add (ratR.mul (cN ratR 24) (m y z (240 + c) 4)) (ratR.mul (cN ratR 24) (m y z (240 + c) 4)) := by
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (m y z 253 4)) (ratR.add v v)) (by rw [k, ratR.one_mul]) ?_
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (E ^ 4 * W ^ 13)) (ratR.add v v)) (m y z 253 4)) (by
      generalize cN ratR (E ^ 4 * W ^ 13) = p
      generalize m y z 253 4 = q
      lib_ring) ?_
    rw [h, e1, show 48 * W ^ j = 2 * 24 * W ^ j from rfl, cm, cm, c2e]
    refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (cN ratR 24) (m y z (240 + c) 4))) (ratR.mul (cN ratR (W ^ j)) (m y z j 0))) (by
      generalize cN ratR 24 = p
      generalize m y z (240 + c) 4 = q
      generalize cN ratR (W ^ j) = r
      generalize m y z j 0 = s
      lib_ring) ?_
    rw [b]
    lib_ring
  exact ratO.le_antisymm _ _ (ErrNum.hv _ _ (R2aAbs.leq ratR ratO _ _ d)) (ErrNum.hv _ _ (R2aAbs.leq ratR ratO _ _ d.symm))

variable (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (z1 : ratO.le z ratR.one) (yb : ratO.le (ratR.mul (cN ratR 65536) y) ratR.one)

include y0 z0 yb in
/-- **the width of the short grid** -/
theorem near_t (n : Q) (hn : ratO.le (ratR.mul n y) ratR.one) (n0 : ratO.le ratR.zero n) (v X : Q) (hv : v = ratR.mul (cN ratR 24) (m y z 251 4))
    (hX : X = ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v))) :
    ratO.le (ratR.mul n X) (ratR.mul (m y z 250 4) (m y z 250 4)) := by
  have e : X = ratR.mul (cN ratR 9216) (m y z 502 8) := by
    rw [hX, hv, show (9216 : Nat) = 16 * (24 * 24) from rfl, cm, cm, c16e, ← show ratR.mul (m y z 251 4) (m y z 251 4) = m y z 502 8 from m_mul y z 251 4 251 4]
    generalize cN ratR 24 = p
    generalize m y z 251 4 = q
    lib_ring
  rw [e, m_mul]
  have p := pay y z y0 z0 yb 9216 (by decide) 501 8
  have q := nn y z y0 z0 500 8
  refine ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ n0 p) ?_
  refine of_cert ratR ratO _ _ _ (mn q (sb hn)) ?_
  show ratR.add (m y z 500 8) (ratR.neg (ratR.mul n (ratR.mul (ratR.mul (pwR ratR y 500) y) (pwR ratR z 8)))) = _
  unfold m
  generalize pwR ratR y 500 = a
  generalize pwR ratR z 8 = b
  lib_ring

include y0 z0 z1 yb in
/-- **the long grid covers** -/
theorem cover (v : Q) (hv : v = ratR.mul (cN ratR 24) (m y z 242 4)) :
    ratO.le (ratR.add (m y z 242 4) (ratR.add (ratR.add (m y z 251 4) (m y z 251 4)) (m y z 242 4))) (ratR.add (ratR.add v v) v) := by
  have a := mono y z y0 z0 z1 (y4 y y0 yb) 242 4 9 0
  have q := nn y z y0 z0 242 4
  change ratO.le (m y z 251 4) (m y z 242 4) at a
  have w := mn (sb (RatPick.cmo (by decide : 4 ≤ 24))) q
  rw [c4e] at w
  rw [hv]
  generalize m y z 242 4 = r at a q w ⊢
  generalize m y z 251 4 = s at a ⊢
  generalize cN ratR 24 = p at w ⊢
  exact of_cert ratR ratO _ _ _ (an (an w (an w w)) (an (an (sb a) (sb a)) (an (an (an q q) (an q q)) (an (an q q) (an q q))))) (by lib_ring)

include y0 z0 z1 yb in
/-- **the width for the lower bound** -/
theorem wid_t : ratO.le (ratR.add (ratR.add (m y z 484 8) (m y z 484 8)) (ratR.add (ratR.mul (ratR.add (m y z 251 4) (m y z 251 4)) (ratR.add (m y z 251 4) (m y z 251 4))) (ratR.mul (ratR.add (m y z 251 4) (m y z 251 4)) (ratR.add (m y z 251 4) (m y z 251 4)))))
    (ratR.mul (m y z 241 4) (m y z 241 4)) := by
  have h4 := y4 y y0 yb
  have a := MonNum.four y z y0 z0 z1 h4 482 8 1 0
  have b := MonNum.four y z y0 z0 z1 h4 484 8 17 0
  have q := nn y z y0 z0 484 8
  rw [m_mul]
  change ratO.le _ (m y z 482 8)
  change ratO.le (ratR.add (ratR.add (m y z 484 8) (m y z 484 8)) (ratR.add (m y z 484 8) (m y z 484 8))) (m y z 482 8) at a
  change ratO.le (ratR.add (ratR.add (m y z 502 8) (m y z 502 8)) (ratR.add (m y z 502 8) (m y z 502 8))) (m y z 484 8) at b
  rw [show ratR.mul (ratR.add (m y z 251 4) (m y z 251 4)) (ratR.add (m y z 251 4) (m y z 251 4)) = ratR.add (ratR.add (m y z 502 8) (m y z 502 8)) (ratR.add (m y z 502 8) (m y z 502 8)) from by
    rw [← show ratR.mul (m y z 251 4) (m y z 251 4) = m y z 502 8 from m_mul y z 251 4 251 4]
    generalize m y z 251 4 = r
    lib_ring]
  generalize m y z 482 8 = r at a ⊢
  generalize m y z 484 8 = s at a b q ⊢
  generalize m y z 502 8 = t at b ⊢
  exact of_cert ratR ratO _ _ _ (an (sb a) (an (sb b) (sb b))) (by lib_ring)

variable (io l : Q) (M : Nat) (i0 : ratO.le ratR.zero io) (hl : ratR.mul (cN ratR (M + 1)) io = l) (lo : ratO.le ratR.one (ratR.mul l (m y z 720 12))) (hM : M + 1 ≤ W ^ 7)

include hy y0 z0 i0 hl lo hM in
/-- **the coupling of one step is large** -/
theorem coup : ratO.le (cN ratR W) (ratR.mul io (m y z 712 12)) := by
  have a := mm _ _ _ _ (cn (M + 1)) (mn i0 (nn y z y0 z0 720 12)) (RatPick.cmo hM) (ratO.le_refl (ratR.mul io (m y z 720 12)))
  have b := w_pw W y z hy 8
  rw [← hl] at lo
  have w := mn (cn W) (an (sb lo) (sb a))
  refine of_cert ratR ratO _ _ _ w ?_
  have e : ratR.mul io (m y z 712 12) = ratR.mul (ratR.mul (cN ratR (W ^ 8)) (m y z 8 0)) (ratR.mul io (m y z 712 12)) := by rw [b, ratR.one_mul]
  rw [e, ← show ratR.mul (m y z 712 12) (m y z 8 0) = m y z 720 12 from m_mul y z 712 12 8 0, show W ^ 8 = W ^ 7 * W from rfl, cm]
  generalize cN ratR (W ^ 7) = p
  generalize cN ratR W = q
  generalize cN ratR (M + 1) = r
  generalize m y z 712 12 = s
  generalize m y z 8 0 = t
  lib_ring

include hy hz y0 z0 i0 hl lo hM in
/-- **the range of the points of the doubled box** -/
theorem far_a (R n a : Q) (hR : ratR.mul io (ratR.mul R R) = ratR.one) (R0 : ratO.le ratR.zero R) (hn : ratO.le n (cN ratR W)) (h : ratO.le (ratR.mul (ratR.mul io (m y z 228 4)) a) n) :
    ratO.le a (m y z 484 8) := by
  have c := ratO.le_trans _ _ _ h (ratO.le_trans _ _ _ hn (coup W y z hy y0 z0 io l M i0 hl lo hM))
  have g := e_pw E y z hz 4
  have b := w_pw W y z hy 12
  change ratR.mul (cN ratR (E ^ 4)) (m y z 240 4) = ratR.one at g
  rw [← show ratR.mul (m y z 228 4) (m y z 12 0) = m y z 240 4 from m_mul y z 228 4 12 0] at g
  rw [← show ratR.mul (m y z 228 4) (m y z 484 8) = m y z 712 12 from m_mul y z 228 4 484 8] at c
  have w := mn (mn (mn R0 R0) (mn (cn (E ^ 4)) (nn y z y0 z0 12 0))) (sb c)
  refine of_cert ratR ratO _ _ _ w ?_
  generalize m y z 484 8 = X
  generalize cN ratR (E ^ 4) = p at g ⊢
  generalize m y z 228 4 = q at g ⊢
  generalize m y z 12 0 = r at g ⊢
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.mul io (ratR.mul R R)) (ratR.mul p (ratR.mul q r))) (ratR.add X (ratR.neg a))) (by
    rw [hR, g]
    lib_ring) ?_
  lib_ring
end

theorem pos (W : Nat) (h : 1 ≤ W) : ∀ n, 1 ≤ W ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (pos W h n) h

theorem pwa (W a : Nat) : ∀ b, W ^ (a + b) = W ^ a * W ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show W ^ (a + b) * W = W ^ a * (W ^ b * W)
    rw [pwa W a b]
    generalize W ^ a = p
    generalize W ^ b = q
    lib_nat

theorem qq (k x : Nat) : 4 * (k * x * (k * x)) = 4 * (k * k) * (x * x) := by lib_nat

/-- **the condition on the long grid** -/
theorem big (W E : Nat) (hW : 65536 ≤ W) (hE : W ^ 60 ≤ E) :
    4 * (48 * W ^ 11 * (48 * W ^ 11)) * (4 * (48 * W ^ 11 * (48 * W ^ 11))) * (4 * (48 * W ^ 11 * (48 * W ^ 11))) ≤ E ^ 4 * W ^ 13 * (E ^ 4 * W ^ 13) := by
  have W1 : 1 ≤ W := Nat.le_trans (by decide) hW
  have p1 := fun n => pos W W1 n
  have s : 4 * (48 * W ^ 11 * (48 * W ^ 11)) ≤ W * (W ^ 11 * W ^ 11) := by
    refine Nat.le_trans (Nat.le_of_eq (qq 48 (W ^ 11))) (Nat.mul_le_mul (Nat.le_trans (by decide) hW) (Nat.le_refl _))
  have E1 : W ^ 60 ≤ E ^ 4 * W ^ 13 := by
    have E0 : 1 ≤ E := Nat.le_trans (p1 60) hE
    have q := Nat.mul_le_mul (Nat.mul_le_mul (pos E E0 3) (Nat.le_refl E)) (p1 13)
    rw [Nat.one_mul, Nat.mul_one] at q
    exact Nat.le_trans hE q
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul s s) s) (Nat.le_trans ?_ (Nat.mul_le_mul E1 E1))
  have e1 : W * (W ^ 11 * W ^ 11) = W ^ 23 := by
    rw [← pwa W 11 11, Nat.mul_comm]
    rfl
  rw [e1, ← pwa W 23 23, ← pwa W 46 23, ← pwa W 60 60]
  have q := Nat.mul_le_mul (Nat.le_refl (W ^ 69)) (p1 51)
  rw [← pwa W 69 51, Nat.mul_one] at q
  exact q

end WidNum
#print axioms WidNum.cpw
#print axioms WidNum.pw_m
#print axioms WidNum.w_pw
#print axioms WidNum.m_pw
#print axioms WidNum.e_pw
#print axioms WidNum.k_in
#print axioms WidNum.v_g
#print axioms WidNum.near_t
#print axioms WidNum.cover
#print axioms WidNum.wid_t
#print axioms WidNum.coup
#print axioms WidNum.far_a
#print axioms WidNum.pos
#print axioms WidNum.pwa
#print axioms WidNum.big
#print axioms WidNum.qq
