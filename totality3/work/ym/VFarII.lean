/-
  ym/VFarII — T45, W-pos, pair route, step e10 (region II): the far head of the pair tail at m = 10·a³ fits in the
  room xo² + (a·xo + a) left by VHeadIIb.head_IIb.  On region II the Boole data are taken with the crude d = 1
  (1 − U ≤ 1), so the coefficient does not grow with x·(a + xo):
    dat1      Dat(U, Z, 1) for U = Z^(2M+1), Z = 1 − x
    far_abs1  |hsum(G; 10a³)| ≤ hB1 = 1024·cF1·w^(10a³)
    cF1_le    2x ≤ 1, 1 ≤ a  ⇒  cF1 ≤ 16·E²·(xo² + (a·xo + a)),  E = 10a³ + 7
    big       29791 ≤ N  ⇒  163840000·(10N + 7)² ≤ (3N)⁴
    dec_II    10·w ≤ 7, 31 ≤ a  ⇒  16384·E²·w^(10a³) ≤ 1          (Bernoulli: w^n·(1 + n(1 − w)) ≤ 1, n = a³)
    far_II    region II (10·w ≤ 7, 31 ≤ a, 2x ≤ 1)  ⇒  |hsum(G; 10a³)| ≤ xo² + (a·xo + a)
  Lean 4 core only, no axioms.
-/
import ym.VFarI
import ym.VFarHead
import ym.VRemI
import ym.RingZ

namespace VFarII

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## Boole data with d = 1 -/

theorem dat1 (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (M : Nat) :
    VRemP.Dat K O (pwR K (K.add K.one (K.neg x)) (2 * M + 1)) (K.add K.one (K.neg x)) K.one := by
  have z0 := VRemI.z_nn K O x hx1
  have z1 := VRemI.z_le K O x hx
  have u0 := AreaLower.pw_nn K O _ z0 h1 (2 * M + 1)
  refine ⟨u0, HeatClass.pw_le_one K O _ z0 z1 _, z0, z1, ?_⟩
  apply VThetaLo.le_of_sub_nn K O
  have e : K.add K.one (K.neg (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * M + 1))))) =
      pwR K (K.add K.one (K.neg x)) (2 * M + 1) := by
    generalize pwR K (K.add K.one (K.neg x)) (2 * M + 1) = u
    lib_ring
  rw [e]
  exact u0

/-- the coefficient with d = 1 -/
def cF1 (x : R) (a xo : Nat) : R :=
  K.add (VRemP.bP K K.one (K.add K.one (K.neg x)) a xo)
    (K.add (K.mul (K.mul (K.mul (cN K 2) (cN K a)) (VRemP.bB K K.one (K.add K.one (K.neg x)))) (cN K (VFarI.mF a + 7)))
      (K.mul (VRemP.bB K K.one (K.add K.one (K.neg x))) (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7)))))

/-- the bound of the far head with d = 1 -/
def hB1 (x : R) (a xo : Nat) : R :=
  K.mul (cN K 1024) (K.mul (cF1 K x a xo) (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a)))

/-- **|hsum(G; 10a³)| ≤ hB1** -/
theorem far_abs1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (a xo : Nat) :
    VRemP.Ab K O (hB1 K x a xo) (VHead8.hsum K (VPairBoole.Gq K (K.add K.one (K.neg x))
      (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo))
      (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) a) (VFarI.mF a)) := by
  have D := dat1 K O h1 x hx hx1 (a + xo)
  have z0 := VRemI.z_nn K O x hx1
  have z1 := VRemI.z_le K O x hx
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have w1 := HeatClass.pw_le_one K O _ z0 z1 (2 * a)
  rw [VRemI.v_eq K (K.add K.one (K.neg x)) (a + xo)]
  have p0 := VRemP.p0_abs K O h1 h10 _ _ _ D a xo
  have p1 := VRemP.p1_abs K O h1 h10 _ _ _ D a
  have p2 := VRemP.p2_abs K O _ _ _ D
  have nn : ∀ b X : R, VRemP.Ab K O b X → O.le K.zero b := fun b X h => by
    have s := O.le_trans _ _ _ h.1 h.2
    have t := VHPart.le_sub K O _ _ s
    have e : K.add b (K.neg (K.neg b)) = K.mul (cN K 2) b := by
      rw [VRemI.c2]
      lib_ring
    rw [e] at t
    exact B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 1) t
  have term : ∀ r, r ≤ 7 → VRemP.Ab K O (K.mul (cF1 K x a xo) (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a))) _ := fun r hr =>
    VFarHead.gq_abs K O h1 _ _ _ _ _ _ _ _ w0 w1 z0 z1 (nn _ _ p0) (nn _ _ p1) (nn _ _ p2) p0 p1 p2 (VFarI.mF a) r 7 hr
  exact VFarHead.hs_abs8 K O h1 _ (VFarI.mF a) _ (term 0 (by decide)) (term 1 (by decide)) (term 2 (by decide)) (term 3 (by decide))
    (term 4 (by decide)) (term 5 (by decide)) (term 6 (by decide)) (term 7 (by decide))

/-! ## the coefficient -/

/-- a monomial c·p·q·r·s -/
def mo (c : Nat) (p q r s : R) : R := K.mul (cN K c) (K.mul p (K.mul q (K.mul r s)))

theorem mo_nn (h1 : O.le K.zero K.one) (c : Nat) (p q r s : R) (hp : O.le K.zero p) (hq : O.le K.zero q)
    (hr : O.le K.zero r) (hs : O.le K.zero s) : O.le K.zero (mo K c p q r s) :=
  O.mul_nonneg _ _ (B2Box.cN_nn K O h1 c) (O.mul_nonneg _ _ hp (O.mul_nonneg _ _ hq (O.mul_nonneg _ _ hr hs)))

/-- the part of the coefficient that is multiplied by 1 + 2x -/
def hh (A X E : R) : R :=
  K.add (K.mul X X) (K.add (mo K 2 A X K.one K.one) (K.add (mo K 4 A K.one K.one K.one)
    (K.add (mo K 4 X K.one K.one K.one) (K.add (mo K 2 A E K.one K.one) (K.mul E E)))))

/-- 16·E²·Q − cF1 as a sum of nonnegative monomials in α = A − 1, ε = E − 1, X, χ = X² − X, plus (1 − 2x)·h -/
def sq (A X E x : R) : R :=
  K.add (K.mul (K.add K.one (K.neg (K.add x x))) (hh K A X E))
  (K.add (mo K 14 K.one K.one K.one (K.add (K.mul X X) (K.neg X))) (K.add (mo K 18 K.one K.one X K.one) (K.add (mo K 24 K.one (K.add E (K.neg K.one)) K.one K.one) (K.add (mo K 32 K.one (K.add E (K.neg K.one)) K.one (K.add (K.mul X X) (K.neg X))) (K.add (mo K 64 K.one (K.add E (K.neg K.one)) X K.one) (K.add (mo K 14 K.one (K.mul (K.add E (K.neg K.one)) (K.add E (K.neg K.one))) K.one K.one) (K.add (mo K 16 K.one (K.mul (K.add E (K.neg K.one)) (K.add E (K.neg K.one))) K.one (K.add (K.mul X X) (K.neg X))) (K.add (mo K 32 K.one (K.mul (K.add E (K.neg K.one)) (K.add E (K.neg K.one))) X K.one) (K.add (mo K 4 (K.add A (K.neg K.one)) K.one K.one K.one) (K.add (mo K 12 (K.add A (K.neg K.one)) K.one X K.one) (K.add (mo K 28 (K.add A (K.neg K.one)) (K.add E (K.neg K.one)) K.one K.one) (K.add (mo K 32 (K.add A (K.neg K.one)) (K.add E (K.neg K.one)) X K.one) (K.add (mo K 16 (K.add A (K.neg K.one)) (K.mul (K.add E (K.neg K.one)) (K.add E (K.neg K.one))) K.one K.one) (mo K 16 (K.add A (K.neg K.one)) (K.mul (K.add E (K.neg K.one)) (K.add E (K.neg K.one))) X K.one))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sq_eq (x : R) (a xo : Nat) :
    K.add (K.mul (cN K 16) (K.mul (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7))) (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)))))
        (K.neg (cF1 K x a xo)) =
      sq K (cN K a) (cN K xo) (cN K (VFarI.mF a + 7)) x := by
  unfold cF1 VRemP.bP VRemP.bB sq hh mo
  rw [SU2Char.cN_add K a xo]
  generalize cN K (VFarI.mF a + 7) = E
  generalize cN K a = A
  generalize cN K xo = X
  unfold SU2Char.cN
  ring_z

theorem x_sq (h1 : O.le K.zero K.one) (n : Nat) : O.le K.zero (K.add (K.mul (cN K n) (cN K n)) (K.neg (cN K n))) := by
  apply VHPart.le_sub K O
  rw [← SU2CharExp.cN_mul K n n]
  apply SU2CharExp.cN_mono K O h1
  cases n with
  | zero => exact Nat.le_refl 0
  | succ k =>
    have t : (k + 1) * 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    rw [Nat.mul_one] at t
    exact t

/-- **cF1 ≤ 16·E²·(xo² + (a·xo + a))** for 2x ≤ 1 and 1 ≤ a -/
theorem cF1_le (h1 : O.le K.zero K.one) (x : R) (a xo : Nat) (ha : 1 ≤ a) (hx2 : O.le (K.add x x) K.one) :
    O.le (cF1 K x a xo)
      (K.mul (cN K 16) (K.mul (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7))) (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))))) := by
  apply VThetaLo.le_of_sub_nn K O
  rw [sq_eq]
  have nc := x_sq K O h1 xo
  have na := VHPart.le_sub K O _ _ (SU2CharExp.cN_mono K O h1 1 a ha)
  rw [VRemI.c1] at na
  have ne := VHPart.le_sub K O _ _ (SU2CharExp.cN_mono K O h1 1 (VFarI.mF a + 7) (Nat.succ_le_succ (Nat.zero_le _)))
  rw [VRemI.c1] at ne
  have nx := B2Box.cN_nn K O h1 xo
  have nA := B2Box.cN_nn K O h1 a
  have nE := B2Box.cN_nn K O h1 (VFarI.mF a + 7)
  have nt := VHPart.le_sub K O _ _ hx2
  generalize cN K (VFarI.mF a + 7) = E at ne nE ⊢
  generalize cN K a = A at na nA ⊢
  generalize cN K xo = X at nc nx ⊢
  have hn : O.le K.zero (hh K A X E) :=
    HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ nx nx) (HeatGoodL.add_nn K O _ _ (mo_nn K O h1 2 _ _ _ _ nA nx h1 h1)
      (HeatGoodL.add_nn K O _ _ (mo_nn K O h1 4 _ _ _ _ nA h1 h1 h1) (HeatGoodL.add_nn K O _ _ (mo_nn K O h1 4 _ _ _ _ nx h1 h1 h1)
        (HeatGoodL.add_nn K O _ _ (mo_nn K O h1 2 _ _ _ _ nA nE h1 h1) (O.mul_nonneg _ _ nE nE)))))
  have mo_nn := mo_nn K O h1
  unfold sq
  exact HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ nt hn)
    (HeatGoodL.add_nn K O _ _ (mo_nn 14 _ _ _ _ h1 h1 h1 nc) (HeatGoodL.add_nn K O _ _ (mo_nn 18 _ _ _ _ h1 h1 nx h1) (HeatGoodL.add_nn K O _ _ (mo_nn 24 _ _ _ _ h1 ne h1 h1) (HeatGoodL.add_nn K O _ _ (mo_nn 32 _ _ _ _ h1 ne h1 nc) (HeatGoodL.add_nn K O _ _ (mo_nn 64 _ _ _ _ h1 ne nx h1) (HeatGoodL.add_nn K O _ _ (mo_nn 14 _ _ _ _ h1 (O.mul_nonneg _ _ ne ne) h1 h1) (HeatGoodL.add_nn K O _ _ (mo_nn 16 _ _ _ _ h1 (O.mul_nonneg _ _ ne ne) h1 nc) (HeatGoodL.add_nn K O _ _ (mo_nn 32 _ _ _ _ h1 (O.mul_nonneg _ _ ne ne) nx h1) (HeatGoodL.add_nn K O _ _ (mo_nn 4 _ _ _ _ na h1 h1 h1) (HeatGoodL.add_nn K O _ _ (mo_nn 12 _ _ _ _ na h1 nx h1) (HeatGoodL.add_nn K O _ _ (mo_nn 28 _ _ _ _ na ne h1 h1) (HeatGoodL.add_nn K O _ _ (mo_nn 32 _ _ _ _ na ne nx h1) (HeatGoodL.add_nn K O _ _ (mo_nn 16 _ _ _ _ na (O.mul_nonneg _ _ ne ne) h1 h1) (mo_nn 16 _ _ _ _ na (O.mul_nonneg _ _ ne ne) nx h1))))))))))))))

/-! ## decay -/

/-- 163840000·(10N + 7)² ≤ (3N)⁴ for N ≥ 29791 (expansion at N = 29791 + δ has nonnegative coefficients) -/
theorem big (h1 : O.le K.zero K.one) (N : R) (hN : O.le (cN K 29791) N) :
    O.le (K.mul (cN K 163840000) (K.mul (K.add (K.mul N (cN K 10)) (cN K 7)) (K.add (K.mul N (cN K 10)) (cN K 7))))
      (K.mul (K.mul (K.mul (cN K 3) N) (K.mul (cN K 3) N)) (K.mul (K.mul (cN K 3) N) (K.mul (cN K 3) N))) := by
  apply VThetaLo.le_of_sub_nn K O
  have d0 := VHPart.le_sub K O _ _ hN
  have e : K.add (K.mul (K.mul (K.mul (cN K 3) N) (K.mul (cN K 3) N)) (K.mul (K.mul (cN K 3) N) (K.mul (cN K 3) N)))
      (K.neg (K.mul (cN K 163840000) (K.mul (K.add (K.mul N (cN K 10)) (cN K 7)) (K.add (K.mul N (cN K 10)) (cN K 7))))) =
      K.add (mo K 49259141835298770641 K.one K.one K.one K.one)
        (K.add (mo K 7590223154457404 (K.add N (K.neg (cN K 29791))) K.one K.one K.one)
          (K.add (mo K 414942788966 (K.add N (K.neg (cN K 29791))) (K.add N (K.neg (cN K 29791))) K.one K.one)
            (K.add (mo K 9652284 (K.add N (K.neg (cN K 29791))) (K.add N (K.neg (cN K 29791))) (K.add N (K.neg (cN K 29791))) K.one)
              (mo K 81 (K.add N (K.neg (cN K 29791))) (K.add N (K.neg (cN K 29791))) (K.add N (K.neg (cN K 29791))) (K.add N (K.neg (cN K 29791))))))) := by
    unfold mo SU2Char.cN
    ring_z
  rw [e]
  generalize K.add N (K.neg (cN K 29791)) = d at d0
  exact HeatGoodL.add_nn K O _ _ (mo_nn K O h1 _ _ _ _ _ h1 h1 h1 h1) (HeatGoodL.add_nn K O _ _ (mo_nn K O h1 _ _ _ _ _ d0 h1 h1 h1)
    (HeatGoodL.add_nn K O _ _ (mo_nn K O h1 _ _ _ _ _ d0 d0 h1 h1) (HeatGoodL.add_nn K O _ _ (mo_nn K O h1 _ _ _ _ _ d0 d0 d0 h1)
      (mo_nn K O h1 _ _ _ _ _ d0 d0 d0 d0))))

theorem pw4 (z : R) : pwR K z 4 = K.mul (K.mul z z) (K.mul z z) := by
  show K.mul (K.mul (K.mul (K.mul K.one z) z) z) z = K.mul (K.mul z z) (K.mul z z)
  lib_ring

/-- 0 ≤ 1 − w and 1 − w ≤ 1 from 0 ≤ w, 10·w ≤ 7 -/
theorem one_sub (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w : R) (w0 : O.le K.zero w) (w7 : O.le (K.mul (cN K 10) w) (cN K 7)) :
    O.le K.zero (K.add K.one (K.neg w)) ∧ O.le (K.add K.one (K.neg w)) K.one := by
  have v0 := VHPart.le_sub K O _ _ w7
  have e2 : K.mul (cN K 10) (K.add K.one (K.neg w)) = K.add (cN K 3) (K.add (cN K 7) (K.neg (K.mul (cN K 10) w))) := by
    unfold SU2Char.cN
    ring_z
  have s : O.le K.zero (K.mul (cN K 10) (K.add K.one (K.neg w))) := by
    rw [e2]
    exact HeatGoodL.add_nn K O _ _ (B2Box.cN_nn K O h1 3) v0
  have p10 : Pos K O (cN K 10) := B2Box.pos_succ K O h1 h10 9
  refine ⟨B2Box.nn_cancel K O _ _ p10 s, ?_⟩
  apply VThetaLo.le_of_sub_nn K O
  have e : K.add K.one (K.neg (K.add K.one (K.neg w))) = w := by lib_ring
  rw [e]
  exact w0

/-- **P·(3n) ≤ 10** for P = w^n, 0 ≤ w, 10·w ≤ 7 (Bernoulli) -/
theorem p3n (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w : R) (w0 : O.le K.zero w) (w7 : O.le (K.mul (cN K 10) w) (cN K 7)) (n : Nat) :
    O.le (K.mul (pwR K w n) (K.mul (cN K 3) (cN K n))) (cN K 10) := by
  have v0 := VHPart.le_sub K O _ _ w7
  have q := one_sub K O h1 h10 w w0 w7
  have b := VFarHead.bern1 K O h1 _ q.1 q.2 n
  have e : K.add K.one (K.neg (K.add K.one (K.neg w))) = w := by lib_ring
  rw [e] at b
  have P0 := AreaLower.pw_nn K O w w0 h1 n
  have Nn := B2Box.cN_nn K O h1 n
  have b10 := PolyMono.mul_le_left K O (cN K 10) _ _ (B2Box.cN_nn K O h1 10) b
  have e1 : K.mul (cN K 10) K.one = cN K 10 := by
    generalize cN K 10 = c
    lib_ring
  rw [e1] at b10
  refine O.le_trans _ _ _ ?_ b10
  apply VThetaLo.le_of_sub_nn K O
  have e3 : K.add (K.mul (cN K 10) (K.mul (pwR K w n) (K.add K.one (K.mul (cN K n) (K.add K.one (K.neg w))))))
      (K.neg (K.mul (pwR K w n) (K.mul (cN K 3) (cN K n)))) =
      K.add (K.mul (cN K 10) (pwR K w n)) (K.mul (K.mul (pwR K w n) (cN K n)) (K.add (cN K 7) (K.neg (K.mul (cN K 10) w)))) := by
    generalize pwR K w n = P
    generalize cN K n = N
    unfold SU2Char.cN
    ring_z
  rw [e3]
  exact HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 10) P0) (O.mul_nonneg _ _ (O.mul_nonneg _ _ P0 Nn) v0)

theorem pos_le (p q : R) (hp : Pos K O p) (h : O.le p q) : Pos K O q :=
  ⟨O.le_trans _ _ _ hp.1 h, fun e => by
    rw [e] at h
    exact hp.2 (O.le_antisymm _ _ h hp.1)⟩

/-- **16384·E²·w^(10a³) ≤ 1** for 0 ≤ w, 10·w ≤ 7, 31 ≤ a, E = 10a³ + 7 -/
theorem dec_II (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w : R) (w0 : O.le K.zero w) (w7 : O.le (K.mul (cN K 10) w) (cN K 7))
    (a : Nat) (ha : 31 ≤ a) :
    O.le (K.mul (cN K 16384) (K.mul (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7))) (pwR K w (VFarI.mF a)))) K.one := by
  have q := one_sub K O h1 h10 w w0 w7
  have w1 : O.le w K.one := by
    apply VThetaLo.le_of_sub_nn K O
    exact q.1
  have P0 := AreaLower.pw_nn K O w w0 h1 (a * a * a)
  have P1 := HeatClass.pw_le_one K O w w0 w1 (a * a * a)
  have hP := p3n K O h1 h10 w w0 w7 (a * a * a)
  have hn : 31 * 31 * 31 ≤ a * a * a := Nat.mul_le_mul (Nat.mul_le_mul ha ha) ha
  have hN : O.le (cN K 29791) (cN K (a * a * a)) := SU2CharExp.cN_mono K O h1 _ _ hn
  have p29 : Pos K O (cN K 29791) := B2Box.pos_succ K O h1 h10 29790
  have pN := pos_le K O _ _ p29 hN
  have pc : Pos K O (K.mul (cN K 3) (cN K (a * a * a))) := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 2) pN
  have c4 := R2aPos.pw_pos K O h1 h10 _ pc 4
  -- (P·c)^4 ≤ 10^4
  have P4 := VFarHead.pwR_le K O h1 _ _ (O.mul_nonneg _ _ P0 pc.1) hP 4
  rw [GKS2.pwR_mul K (pwR K w (a * a * a)) _ 4] at P4
  -- w^(10a³) ≤ P^4
  have W4 : O.le (pwR K w (VFarI.mF a)) (pwR K (pwR K w (a * a * a)) 4) := by
    have t := VFarHead.pw_anti K O h1 _ P0 P1 4 6
    have e : pwR K w (VFarI.mF a) = pwR K (pwR K w (a * a * a)) (4 + 6) := VFarHead.pw_mulexp K w (a * a * a) 10
    rw [e]
    exact t
  have E0 := B2Box.cN_nn K O h1 (VFarI.mF a + 7)
  have k0 : O.le K.zero (K.mul (cN K 16384) (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7)))) :=
    O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (O.mul_nonneg _ _ E0 E0)
  have s1 : O.le (K.mul (cN K 16384) (K.mul (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7))) (pwR K w (VFarI.mF a))))
      (K.mul (K.mul (cN K 16384) (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7)))) (pwR K (pwR K w (a * a * a)) 4)) := by
    have t := PolyMono.mul_le_left K O _ _ _ k0 W4
    have e : K.mul (K.mul (cN K 16384) (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7)))) (pwR K w (VFarI.mF a)) =
        K.mul (cN K 16384) (K.mul (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7))) (pwR K w (VFarI.mF a))) := by
      generalize cN K 16384 = c
      generalize cN K (VFarI.mF a + 7) = E
      generalize pwR K w (VFarI.mF a) = W
      lib_ring
    rw [e] at t
    exact t
  refine O.le_trans _ _ _ s1 ?_
  apply O.pos_cancel _ _ _ c4.1 c4.2
  rw [K.one_mul]
  -- left side times c⁴ ≤ 16384·E²·10⁴ = 163840000·E² ≤ c⁴
  have s2 := PolyMono.mul_le_left K O _ _ _ k0 P4
  have e2 : K.mul (K.mul (K.mul (cN K 16384) (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7)))) (pwR K (pwR K w (a * a * a)) 4))
      (pwR K (K.mul (cN K 3) (cN K (a * a * a))) 4) =
      K.mul (K.mul (cN K 16384) (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7))))
        (K.mul (pwR K (pwR K w (a * a * a)) 4) (pwR K (K.mul (cN K 3) (cN K (a * a * a))) 4)) := by
    generalize K.mul (cN K 16384) (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7))) = k
    generalize pwR K (pwR K w (a * a * a)) 4 = p
    generalize pwR K (K.mul (cN K 3) (cN K (a * a * a))) 4 = r
    lib_ring
  rw [e2]
  refine O.le_trans _ _ _ s2 ?_
  have bg := big K O h1 _ hN
  have eE : cN K (VFarI.mF a + 7) = K.add (K.mul (cN K (a * a * a)) (cN K 10)) (cN K 7) := by
    unfold VFarI.mF
    rw [SU2Char.cN_add K (a * a * a * 10) 7, SU2CharExp.cN_mul K (a * a * a) 10]
  rw [pw4 K (K.mul (cN K 3) (cN K (a * a * a))), pw4 K (cN K 10), eE]
  have e3 : K.mul (K.mul (cN K 16384) (K.mul (K.add (K.mul (cN K (a * a * a)) (cN K 10)) (cN K 7)) (K.add (K.mul (cN K (a * a * a)) (cN K 10)) (cN K 7))))
      (K.mul (K.mul (cN K 10) (cN K 10)) (K.mul (cN K 10) (cN K 10))) =
      K.mul (cN K 163840000) (K.mul (K.add (K.mul (cN K (a * a * a)) (cN K 10)) (cN K 7)) (K.add (K.mul (cN K (a * a * a)) (cN K 10)) (cN K 7))) := by
    generalize cN K (a * a * a) = N
    unfold SU2Char.cN
    ring_z
  rw [e3]
  exact bg

/-- **the far head fits in the room of region II**: |hsum(G; 10a³)| ≤ xo² + (a·xo + a) -/
theorem far_II (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx2 : O.le (K.add x x) K.one) (a xo : Nat) (ha : 31 ≤ a)
    (w7 : O.le (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 7)) :
    VRemP.Ab K O (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)))
      (VHead8.hsum K (VPairBoole.Gq K (K.add K.one (K.neg x))
      (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo))
      (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) a) (VFarI.mF a)) := by
  refine VFarHead.ab_mono K O _ _ _ (far_abs1 K O h1 h10 x hx hx1 a xo) ?_
  have z0 := VRemI.z_nn K O x hx1
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have W0 := AreaLower.pw_nn K O _ w0 h1 (VFarI.mF a)
  have c := cF1_le K O h1 x a xo (Nat.le_trans (by decide) ha) hx2
  have d := dec_II K O h1 h10 _ w0 w7 a ha
  have s1 := PolyMono.mul_le_left K O (cN K 1024) _ _ (B2Box.cN_nn K O h1 1024) (O.mul_le_mul_right _ _ _ c W0)
  unfold hB1
  refine O.le_trans _ _ _ s1 ?_
  have Q0 : O.le K.zero (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))) := by
    have nx := B2Box.cN_nn K O h1 xo
    have na := B2Box.cN_nn K O h1 a
    exact HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ nx nx) (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ na nx) na)
  have s2 := PolyMono.mul_le_left K O _ _ _ Q0 d
  have e : K.mul (cN K 1024) (K.mul (K.mul (cN K 16) (K.mul (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7)))
        (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))))) (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a))) =
      K.mul (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)))
        (K.mul (cN K 16384) (K.mul (K.mul (cN K (VFarI.mF a + 7)) (cN K (VFarI.mF a + 7))) (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a)))) := by
    generalize cN K (VFarI.mF a + 7) = E
    generalize pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a) = W
    generalize cN K a = A
    generalize cN K xo = X
    unfold SU2Char.cN
    ring_z
  have e1 : K.mul (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))) K.one =
      K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)) := by
    generalize K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)) = q
    lib_ring
  rw [e1] at s2
  rw [e]
  exact s2

end VFarII

#print axioms VFarII.dat1
#print axioms VFarII.far_abs1
#print axioms VFarII.sq_eq
#print axioms VFarII.x_sq
#print axioms VFarII.cF1_le
#print axioms VFarII.big
#print axioms VFarII.pw4
#print axioms VFarII.one_sub
#print axioms VFarII.p3n
#print axioms VFarII.pos_le
#print axioms VFarII.dec_II
#print axioms VFarII.far_II
