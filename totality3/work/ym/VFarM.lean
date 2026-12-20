/-
  ym/VFarM — T45, W-pos, pair route: the far head of the pair tail for every truncation m ≥ 10a³ (Z = 1 − x,
  w = Z^(2a), E = m + 7):
    step     1 ≤ E, 3 ≤ E·t, w·(1 + 2t) ≤ 1  ⇒  w·(E + 1) ≤ E  and  w·(E + 1)² ≤ E²
    hb_mono  3 ≤ a·(a·x)  ⇒  (c₀ + c₁E + c₂E²)·w^m does not increase in m for m ≥ a
    far_gen  |hsum(G; 10a³ + k)| ≤ 1024·C(10a³)·w^(10a³) for every k
    far_II, far_s   the bounds of VFarII.far_II and VFarIs.far_s at m = 10a³ + k
  Lean 4 core only, no axioms.
-/
import ym.VFarIs

namespace VFarM

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- one step of m -/
theorem step (h1 : O.le K.zero K.one) (E t w : R) (hE : O.le K.one E) (w0 : O.le K.zero w) (ht : O.le (cN K 3) (K.mul E t))
    (hw : O.le (K.mul w (K.add K.one (K.add t t))) K.one) :
    O.le (K.mul w (K.add E K.one)) E ∧ O.le (K.mul w (K.mul (K.add E K.one) (K.add E K.one))) (K.mul E E) := by
  have E0 := O.le_trans _ _ _ h1 hE
  have d := VHPart.le_sub K O _ _ ht
  have e := VHPart.le_sub K O _ _ hE
  have a1 : O.le (K.add E K.one) (K.mul E (K.add K.one (K.add t t))) := by
    apply VThetaLo.le_of_sub_nn K O
    have q : K.add (K.mul E (K.add K.one (K.add t t))) (K.neg (K.add E K.one)) =
        K.add (K.mul (cN K 2) (K.add (K.mul E t) (K.neg (cN K 3)))) (cN K 5) := by
      unfold SU2Char.cN
      ring_z
    rw [q]
    exact HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) d) (B2Box.cN_nn K O h1 5)
  have a2 : O.le (K.mul (K.add E K.one) (K.add E K.one)) (K.mul (K.mul E E) (K.add K.one (K.add t t))) := by
    apply VThetaLo.le_of_sub_nn K O
    have q : K.add (K.mul (K.mul E E) (K.add K.one (K.add t t))) (K.neg (K.mul (K.add E K.one) (K.add E K.one))) =
        K.add (K.mul (K.mul (cN K 2) E) (K.add (K.mul E t) (K.neg (cN K 3)))) (K.add (K.mul (cN K 4) (K.add E (K.neg K.one))) (cN K 3)) := by
      unfold SU2Char.cN
      ring_z
    rw [q]
    exact HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) E0) d)
      (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) e) (B2Box.cN_nn K O h1 3))
  have fin : ∀ X Y : R, O.le K.zero Y → O.le X (K.mul Y (K.add K.one (K.add t t))) → O.le (K.mul w X) Y := by
    intro X Y Y0 h
    have s1 := PolyMono.mul_le_left K O w _ _ w0 h
    have s2 := PolyMono.mul_le_left K O Y _ _ Y0 hw
    have q1 : K.mul w (K.mul Y (K.add K.one (K.add t t))) = K.mul Y (K.mul w (K.add K.one (K.add t t))) := by lib_ring
    have q2 : K.mul Y K.one = Y := by lib_ring
    rw [q1] at s1
    rw [q2] at s2
    exact O.le_trans _ _ _ s1 s2
  exact ⟨fin _ _ E0 a1, fin _ _ (O.mul_nonneg _ _ E0 E0) a2⟩

/-- a ≤ 10a³ -/
theorem a_le (a : Nat) (ha : 1 ≤ a) : a ≤ VFarI.mF a := by
  have h : 1 * 1 ≤ a * a := Nat.mul_le_mul ha ha
  have h2 : (1 * 1) * a ≤ (a * a) * a := Nat.mul_le_mul h (Nat.le_refl a)
  have h3 : ((1 * 1) * a) * 1 ≤ ((a * a) * a) * 10 := Nat.mul_le_mul h2 (by decide)
  have e : ((1 * 1) * a) * 1 = a := by lib_nat
  rw [e] at h3
  exact h3

/-- **(c₀ + c₁E + c₂E²)·w^m does not increase in m** -/
theorem hb_mono (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (a F : Nat) (hF : a ≤ F)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) (c0 c1 c2 : R) (n0 : O.le K.zero c0) (n1 : O.le K.zero c1)
    (n2 : O.le K.zero c2) : ∀ k,
    O.le (K.mul (K.add c0 (K.add (K.mul c1 (cN K (F + k + 7))) (K.mul c2 (K.mul (cN K (F + k + 7)) (cN K (F + k + 7))))))
        (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (F + k)))
      (K.mul (K.add c0 (K.add (K.mul c1 (cN K (F + 7))) (K.mul c2 (K.mul (cN K (F + 7)) (cN K (F + 7))))))
        (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) F))
  | 0 => O.le_refl _
  | k + 1 => by
    refine O.le_trans _ _ _ ?_ (hb_mono h1 x hx hx1 a F hF hv c0 c1 c2 n0 n1 n2 k)
    have z0 := VRemI.z_nn K O x hx1
    have z1 := VRemI.z_le K O x hx
    have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
    have w1 := HeatClass.pw_le_one K O _ z0 z1 (2 * a)
    have W0 := AreaLower.pw_nn K O _ w0 h1 (F + k)
    have b := VFarHead.bern1 K O h1 x hx hx1 (2 * a)
    have hA : K.mul (cN K (2 * a)) x = K.add (K.mul (cN K a) x) (K.mul (cN K a) x) := by
      rw [SU2CharExp.cN_mul K 2 a, VRemI.c2]
      generalize cN K a = A
      lib_ring
    rw [hA] at b
    have hE : O.le K.one (cN K (F + k + 7)) := by
      have t := SU2CharExp.cN_mono K O h1 1 (F + k + 7) (Nat.succ_le_succ (Nat.zero_le _))
      rw [VRemI.c1] at t
      exact t
    have ht : O.le (cN K 3) (K.mul (cN K (F + k + 7)) (K.mul (cN K a) x)) :=
      O.le_trans _ _ _ hv (O.mul_le_mul_right _ _ _
        (SU2CharExp.cN_mono K O h1 a (F + k + 7) (Nat.le_trans hF (Nat.le_trans (Nat.le_add_right F k) (Nat.le_add_right (F + k) 7))))
        (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 a) hx))
    have s := step K O h1 (cN K (F + k + 7)) (K.mul (cN K a) x) _ hE w0 ht b
    have eE : cN K (F + (k + 1) + 7) = K.add (cN K (F + k + 7)) K.one := by
      rw [show F + (k + 1) + 7 = F + k + 7 + 1 from rfl, SU2Char.cN_add K (F + k + 7) 1, VRemI.c1]
    have eW : pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (F + (k + 1)) =
        K.mul (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (F + k)) (pwR K (K.add K.one (K.neg x)) (2 * a)) := rfl
    rw [eE, eW]
    generalize cN K (F + k + 7) = E at s ⊢
    generalize pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (F + k) = W at W0 ⊢
    generalize pwR K (K.add K.one (K.neg x)) (2 * a) = w at w1 s ⊢
    have t0 : O.le (K.mul c0 w) c0 := by
      have t := PolyMono.mul_le_left K O c0 _ _ n0 w1
      have q : K.mul c0 K.one = c0 := by lib_ring
      rw [q] at t
      exact t
    have t1 := PolyMono.mul_le_left K O c1 _ _ n1 s.1
    have t2 := PolyMono.mul_le_left K O c2 _ _ n2 s.2
    have t := O.mul_le_mul_right _ _ W (O.add_le_add _ _ _ _ t0 (O.add_le_add _ _ _ _ t1 t2)) W0
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) t
    lib_ring

/-- the far-head coefficient c₀ + (c₁E + c₂E²), E = m + 7, for the Boole datum d -/
def C (d x : R) (a xo m : Nat) : R :=
  (K.add (VRemP.bP K d (K.add K.one (K.neg x)) a xo)
    (K.add (K.mul (K.mul (K.mul (cN K 2) (cN K a)) (VRemP.bB K d (K.add K.one (K.neg x)))) (cN K (m + 7)))
      (K.mul (VRemP.bB K d (K.add K.one (K.neg x))) (K.mul (cN K (m + 7)) (cN K (m + 7))))))

/-- **the far head at m = 10a³ + k is at most its bound at 10a³** -/
theorem far_gen (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (d x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (a xo k : Nat) (ha : 1 ≤ a)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x)))
    (D : VRemP.Dat K O (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (K.add K.one (K.neg x)) d) :
    VRemP.Ab K O (K.mul (cN K 1024) (K.mul (C K d x a xo (VFarI.mF a)) (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a))))
      (VHead8.hsum K (VPairBoole.Gq K (K.add K.one (K.neg x))
      (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo))
      (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) a) (VFarI.mF a + k)) := by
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
  -- the eight terms have indices m + r with r ≤ 7
  have term : ∀ r, r ≤ 7 → VRemP.Ab K O (K.mul (C K d x a xo (VFarI.mF a + k)) (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (VFarI.mF a + k))) _ := fun r hr =>
    VFarHead.gq_abs K O h1 _ _ _ _ _ _ _ _ w0 w1 z0 z1 (nn _ _ p0) (nn _ _ p1) (nn _ _ p2) p0 p1 p2 (VFarI.mF a + k) r 7 hr
  have hs := VFarHead.hs_abs8 K O h1 _ (VFarI.mF a + k) _ (term 0 (by decide)) (term 1 (by decide)) (term 2 (by decide)) (term 3 (by decide))
    (term 4 (by decide)) (term 5 (by decide)) (term 6 (by decide)) (term 7 (by decide))
  refine VFarHead.ab_mono K O _ _ _ hs (PolyMono.mul_le_left K O _ _ _ (B2Box.cN_nn K O h1 1024) ?_)
  exact hb_mono K O h1 x hx hx1 a (VFarI.mF a) (a_le a ha) hv _ _ _ (nn _ _ p0) (nn _ _ p1) (nn _ _ p2) k

set_option maxHeartbeats 0 in
/-- **the far head in region II at m = 10a³ + k** -/
theorem far_II (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx2 : O.le (K.add x x) K.one) (a xo k : Nat) (ha : 31 ≤ a)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x)))
    (w7 : O.le (K.mul (cN K 10) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 7)) :
    VRemP.Ab K O (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)))
      (VHead8.hsum K (VPairBoole.Gq K (K.add K.one (K.neg x))
      (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo))
      (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) a) (VFarI.mF a + k)) := by
  refine VFarHead.ab_mono K O _ _ _ (far_gen K O h1 h10 K.one x hx hx1 a xo k (Nat.le_trans (by decide) ha) hv (VFarII.dat1 K O h1 x hx hx1 (a + xo))) ?_
  change O.le (VFarII.hB1 K x a xo) _
  have z0 := VRemI.z_nn K O x hx1
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have W0 := AreaLower.pw_nn K O _ w0 h1 (VFarI.mF a)
  have c := VFarII.cF1_le K O h1 x a xo (Nat.le_trans (by decide) ha) hx2
  have d := VFarII.dec_II K O h1 h10 _ w0 w7 a ha
  have s1 := PolyMono.mul_le_left K O (cN K 1024) _ _ (B2Box.cN_nn K O h1 1024) (O.mul_le_mul_right _ _ _ c W0)
  unfold VFarII.hB1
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

set_option maxHeartbeats 0 in
/-- **the far head in region I-b at m = 10a³ + k** -/
theorem far_s (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x s : R) (hx : O.le K.zero x) (hx1 : O.le x K.one)
    (hx2 : O.le (K.add x x) K.one) (a xo k : Nat) (ha : 1 ≤ a)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) (has : O.le K.one (K.mul (cN K a) s)) :
    VRemP.Ab K O (K.mul s (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))))
      (VHead8.hsum K (VPairBoole.Gq K (K.add K.one (K.neg x))
      (VPairTheta2.cA K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4)) (a + xo))
      (VPairTheta2.cB K (pwR K (K.add K.one (K.neg x)) (2 * (a + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (a + xo) + 4))) a) (VFarI.mF a + k)) := by
  refine VFarHead.ab_mono K O _ _ _ (far_gen K O h1 h10 K.one x hx hx1 a xo k ha hv (VFarII.dat1 K O h1 x hx hx1 (a + xo))) ?_
  change O.le (VFarII.hB1 K x a xo) _
  have z0 := VRemI.z_nn K O x hx1
  have w0 := AreaLower.pw_nn K O _ z0 h1 (2 * a)
  have W0 := AreaLower.pw_nn K O _ w0 h1 (VFarI.mF a)
  have c := VFarII.cF1_le K O h1 x a xo ha hx2
  have d := VFarIs.dec_s K O h1 h10 x s hx hx1 a ha hv has
  have s1 := PolyMono.mul_le_left K O (cN K 1024) _ _ (B2Box.cN_nn K O h1 1024) (O.mul_le_mul_right _ _ _ c W0)
  unfold VFarII.hB1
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
  have e1 : K.mul (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))) s =
      K.mul s (K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a))) := by
    generalize K.add (K.mul (cN K xo) (cN K xo)) (K.add (K.mul (cN K a) (cN K xo)) (cN K a)) = q
    lib_ring
  rw [e1] at s2
  rw [e]
  exact s2

end VFarM

#print axioms VFarM.step
#print axioms VFarM.a_le
#print axioms VFarM.hb_mono
#print axioms VFarM.far_gen
#print axioms VFarM.far_II
#print axioms VFarM.far_s
