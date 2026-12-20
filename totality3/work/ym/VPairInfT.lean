/-
  ym/VPairInfT — T45, W-pos, pair route for large L, the upper antidiagonals: the pair (L, L − 1), L = l + 1 even,
  dominates the pair (L, L + 1) of VPairInf, so it is nonnegative too.
  With a = L + 1, F_m(d) = (m² − d²)·Z^{d²} and D2_m = F_m(a − 1) − 2F_m(a) + F_m(a + 1):
    sumA     A_l(m) + A_{l+1}(m) = F_m(l + 1) − F_m(l + 2)                              (VPairFin.AL_fin, AL_fin1)
    diffE    E(L, L − 1) = E(L, L + 1) + (U·D2_{M+1} − V·D2_{M+2})
    Z_D2     Z·D2_m = Z^{L²}·G(m),  G(m) = G₀ + (m² − (a+1)²)·p,  p = Z − 2r + Z·r²,  r = Z^{2a}
    key      x·G₀ − p = 2ax(u − 2x) + u(2ax − u) + x·u² ≥ 0,   u = 1 − r, 2x ≤ u ≤ 2ax
    Et_nn    **0 ≤ E(L, L − 1)** for L ≥ 30 even, 100x ≤ 1, 3 ≤ a·(a·x)
  Lean 4 core only, no axioms.
-/
import ym.VPairInf

namespace VPairInfT

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sumA (Z : R) (l m : Nat) :
    K.add (VXL.AL K Z l m) (VXL.AL K Z (l + 1) m)
      = K.add (VPairTheta.Ff K Z m (l + 1)) (K.neg (VPairTheta.Ff K Z m (l + 1 + 1))) := by
  rw [VPairFin.AL_fin, VPairFin.AL_fin1]
  generalize K.mul (AltSplit.sgn K l) (AltSplit.Sm K (VPairTheta.Ff K Z m) l) = s
  generalize VPairTheta.Ff K Z m (l + 1) = p
  generalize VPairTheta.Ff K Z m (l + 1 + 1) = q
  lib_ring

def D2 (Z : R) (l m : Nat) : R :=
  K.add (K.add (VPairTheta.Ff K Z m (l + 1)) (K.neg (K.add (VPairTheta.Ff K Z m (l + 1 + 1)) (VPairTheta.Ff K Z m (l + 1 + 1)))))
    (VPairTheta.Ff K Z m (l + 1 + 1 + 1))

theorem A_diff (Z : R) (l m : Nat) : VXL.AL K Z l m = K.add (VXL.AL K Z (l + 1 + 1) m) (D2 K Z l m) := by
  have s1 := sumA K Z l m
  have s2 := sumA K Z (l + 1) m
  unfold D2
  generalize VXL.AL K Z l m = a0 at s1 ⊢
  generalize VXL.AL K Z (l + 1) m = a1 at s1 s2
  generalize VXL.AL K Z (l + 1 + 1) m = a2 at s2 ⊢
  generalize VPairTheta.Ff K Z m (l + 1) = p at s1 ⊢
  generalize VPairTheta.Ff K Z m (l + 1 + 1) = q at s1 s2 ⊢
  generalize VPairTheta.Ff K Z m (l + 1 + 1 + 1) = r at s2 ⊢
  have e : a0 = K.add (K.add (K.add a0 a1) (K.neg (K.add a1 a2))) a2 := by lib_ring
  rw [e, s1, s2]
  lib_ring

/-- **the pair (L, L − 1) against the pair (L, L + 1)** -/
theorem diffE (Z U V : R) (l M : Nat) :
    VPairDec.E K (VXL.alphaL K Z (l + 1)) (VXL.AL K Z (l + 1) 0) (VXL.alphaL K Z l) (VXL.AL K Z l 0) U V M
      = K.add (VPairDec.E K (VXL.alphaL K Z (l + 1)) (VXL.AL K Z (l + 1) 0) (VXL.alphaL K Z (l + 1 + 1)) (VXL.AL K Z (l + 1 + 1) 0) U V M)
          (K.add (K.mul U (D2 K Z l (M + 1))) (K.neg (K.mul V (D2 K Z l (M + 2))))) := by
  unfold VPairDec.E
  rw [← VXLc.AL_split K Z (l + 1) M, ← VXLc.AL_split K Z (l + 1) (M + 1), ← VXLc.AL_split K Z l (M + 1),
    ← VXLc.AL_split K Z l (M + 2), ← VXLc.AL_split K Z (l + 1 + 1) (M + 1), ← VXLc.AL_split K Z (l + 1 + 1) (M + 2),
    A_diff K Z l (M + 1), A_diff K Z l (M + 2)]
  generalize VXL.AL K Z (l + 1) M = a
  generalize VXL.AL K Z (l + 1) (M + 1) = b
  generalize VXL.AL K Z (l + 1 + 1) (M + 1) = c
  generalize VXL.AL K Z (l + 1 + 1) (M + 2) = d
  generalize D2 K Z l (M + 1) = e
  generalize D2 K Z l (M + 2) = f
  lib_ring

/-- p = Z − 2r + Z·r² -/
def Pp (Z r : R) : R := K.add (K.add Z (K.neg (K.add r r))) (K.mul Z (K.mul r r))

/-- G(m) with b = L, c = m -/
def Gg (Z r b c : R) : R :=
  K.add (K.add (K.mul (K.add (K.mul c c) (K.neg (K.mul b b))) Z)
    (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul c c) (K.neg (K.mul (K.add b K.one) (K.add b K.one)))) r))))
    (K.mul (K.add (K.mul c c) (K.neg (K.mul (K.add b (K.add K.one K.one)) (K.add b (K.add K.one K.one))))) (K.mul Z (K.mul r r)))

theorem Z_D2 (Z : R) (l m : Nat) :
    K.mul Z (D2 K Z l m) = K.mul (pwR K Z ((l + 1) * (l + 1))) (Gg K Z (pwR K Z (2 * (l + 1 + 1))) (cN K (l + 1)) (cN K m)) := by
  unfold D2 VPairTheta.Ff VXL.sub
  rw [← N0BandM.pwR_pw, ← N0BandM.pwR_pw, ← N0BandM.pwR_pw]
  have e1 : pwR K Z ((l + 1 + 1) * (l + 1 + 1)) = K.mul (pwR K Z ((l + 1) * (l + 1))) (pwR K Z (2 * (l + 1) + 1)) := by
    rw [← GKS.pwR_add, show (l + 1 + 1) * (l + 1 + 1) = (l + 1) * (l + 1) + (2 * (l + 1) + 1) by lib_nat]
  have e2 : pwR K Z ((l + 1 + 1 + 1) * (l + 1 + 1 + 1))
      = K.mul (pwR K Z ((l + 1) * (l + 1))) (K.mul (pwR K Z (2 * (l + 1 + 1))) (pwR K Z (2 * (l + 1 + 1)))) := by
    rw [← GKS.pwR_add, ← GKS.pwR_add,
      show (l + 1 + 1 + 1) * (l + 1 + 1 + 1) = (l + 1) * (l + 1) + (2 * (l + 1 + 1) + 2 * (l + 1 + 1)) by lib_nat]
  have e3 : pwR K Z (2 * (l + 1 + 1)) = K.mul (pwR K Z (2 * (l + 1) + 1)) Z := by
    rw [show 2 * (l + 1 + 1) = 2 * (l + 1) + 1 + 1 by lib_nat]
    rfl
  have n1 : cN K (l + 1 + 1) = K.add (cN K (l + 1)) K.one := by rw [SU2Char.cN_add K (l + 1) 1, VRemI.c1]
  have n2 : cN K (l + 1 + 1 + 1) = K.add (cN K (l + 1)) (K.add K.one K.one) := by
    rw [SU2Char.cN_add K (l + 1 + 1) 1, VRemI.c1, n1]
    generalize cN K (l + 1) = b
    lib_ring
  rw [e1, e2, e3, SU2CharExp.cN_mul K m m, SU2CharExp.cN_mul K (l + 1) (l + 1), SU2CharExp.cN_mul K (l + 1 + 1) (l + 1 + 1),
    SU2CharExp.cN_mul K (l + 1 + 1 + 1) (l + 1 + 1 + 1), n1, n2]
  unfold Gg
  generalize pwR K Z ((l + 1) * (l + 1)) = A
  generalize pwR K Z (2 * (l + 1) + 1) = t
  generalize cN K (l + 1) = b
  generalize cN K m = c
  lib_ring

/-- Bernoulli: 1 ≤ (1 − x)^n + n·x -/
theorem bern (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) :
    ∀ n, O.le K.one (K.add (pwR K (K.add K.one (K.neg x)) n) (K.mul (cN K n) x))
  | 0 => R2aAbs.leq K O _ _ (by show K.one = K.add K.one (K.mul K.zero x); lib_ring)
  | n + 1 => by
    have z0 := VRemI.z_nn K O x hx1
    have z1 := VRemI.z_le K O x hx
    have ih := bern h1 x hx hx1 n
    have q := O.mul_nonneg _ _ hx (VHPart.le_sub K O _ _ (HeatClass.pw_le_one K O _ z0 z1 n))
    have s := O.add_le_add _ _ _ _ ih q
    have e : K.add K.one K.zero = K.one := by lib_ring
    rw [e] at s
    refine O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_)
    rw [SU2Char.cN_add K n 1, VRemI.c1]
    show _ = K.add (K.mul (pwR K (K.add K.one (K.neg x)) n) (K.add K.one (K.neg x))) _
    generalize pwR K (K.add K.one (K.neg x)) n = p
    generalize cN K n = c
    lib_ring

/-- **x·G₀ − p ≥ 0** (a = b + 1, u = 1 − r) -/
theorem key (x r b : R) (hx : O.le K.zero x) (hb : O.le K.zero (K.add b K.one))
    (u2 : O.le K.zero (K.add (K.add K.one (K.neg r)) (K.neg (K.add x x))))
    (ua : O.le K.zero (K.add (K.mul (K.add K.one K.one) (K.mul (K.add b K.one) x)) (K.neg (K.add K.one (K.neg r)))))
    (u0 : O.le K.zero (K.add K.one (K.neg r))) :
    O.le (Pp K (K.add K.one (K.neg x)) r) (K.mul x (Gg K (K.add K.one (K.neg x)) r b (K.add b (K.add K.one K.one)))) := by
  apply VThetaLo.le_of_sub_nn K O
  have ax := O.mul_nonneg _ _ hb hx
  have t1 := O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ ax ax) u2
  have t2 := O.mul_nonneg _ _ u0 ua
  have t3 := O.mul_nonneg _ _ hx (O.mul_nonneg _ _ u0 u0)
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ t1 t2) t3) (R2aAbs.leq K O _ _ ?_)
  unfold Pp Gg
  lib_ring

theorem Gg_step (Z r b s : R) :
    Gg K Z r b (K.add (K.add b (K.add K.one K.one)) s)
      = K.add (Gg K Z r b (K.add b (K.add K.one K.one)))
          (K.mul (K.mul s (K.add (K.add (K.add b (K.add K.one K.one)) (K.add b (K.add K.one K.one))) s)) (Pp K Z r)) := by
  unfold Gg Pp
  lib_ring

theorem Gg_up (Z r b c : R) :
    Gg K Z r b (K.add c K.one) = K.add (Gg K Z r b c) (K.mul (K.add (K.add c c) K.one) (Pp K Z r)) := by
  unfold Gg Pp
  lib_ring

set_option maxHeartbeats 0 in
/-- **p ≥ 0** from a²x ≥ 3: p = u² − x(1 + r²), with 2·a·x·r ≤ u = 1 − r -/
theorem Pp_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x r a : R) (hx : O.le K.zero x) (ha : O.le K.zero a)
    (hx100 : O.le (K.mul (cN K 100) x) K.one) (r0 : O.le K.zero r) (u0 : O.le K.zero (K.add K.one (K.neg r)))
    (hu : O.le K.zero (K.add (K.add K.one (K.neg r)) (K.neg (K.mul (cN K 2) (K.mul (K.mul a x) r)))))
    (hv : O.le K.zero (K.add (K.mul (K.mul a a) x) (K.neg (cN K 3)))) :
    O.le K.zero (Pp K (K.add K.one (K.neg x)) r) := by
  have c := B2Box.cN_nn K O h1
  have w0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ha hx) r0
  have x100 := VHPart.le_sub K O _ _ hx100
  cases O.le_total (K.mul (cN K 3) r) K.one with
  | inl h =>
    have d := VHPart.le_sub K O _ _ h
    have hp : Pos K O (cN K 900) := B2Box.pos_succ K O h1 h10 899
    apply B2Box.nn_cancel K O _ _ hp
    have s1 := O.mul_nonneg _ _ (c 100) (O.mul_nonneg _ _ d d)
    have s2 := O.mul_nonneg _ _ (c 400) d
    have s3 := O.mul_nonneg _ _ (c 9) (O.mul_nonneg _ _ u0 (HeatGoodL.add_nn K O _ _ h1 r0))
    have s4 := O.mul_nonneg _ _ (c 9) (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ h1 (O.mul_nonneg _ _ r0 r0)) x100)
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (c 382) s2)
      (HeatGoodL.add_nn K O _ _ s1 (HeatGoodL.add_nn K O _ _ s3 s4))) (R2aAbs.leq K O _ _ ?_)
    unfold Pp SU2Char.cN
    ring_z
  | inr h =>
    have d := VHPart.le_sub K O _ _ h
    have hp : Pos K O (cN K 9) := B2Box.pos_succ K O h1 h10 8
    apply B2Box.nn_cancel K O _ _ hp
    have s1 := O.mul_nonneg _ _ (c 9) (O.mul_nonneg _ _ hu hu)
    have s2 := O.mul_nonneg _ _ (c 36) (O.mul_nonneg _ _ hu w0)
    have s3 := O.mul_nonneg _ _ (c 36) (O.mul_nonneg _ _ hv (O.mul_nonneg _ _ hx (O.mul_nonneg _ _ r0 r0)))
    have s4 := O.mul_nonneg _ _ hx (HeatGoodL.add_nn K O _ _ (c 2) (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (c 22) d)
      (O.mul_nonneg _ _ (c 11) (O.mul_nonneg _ _ d d))))
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ s1 s2) (HeatGoodL.add_nn K O _ _ s3 s4))
      (R2aAbs.leq K O _ _ ?_)
    unfold Pp SU2Char.cN
    ring_z

/-- the last step with all quantities atomic: c = m, q = Z^{2m+1} -/
theorem core (h1 : O.le K.zero K.one) (x c q G p : R) (c0 : O.le K.zero c) (q0 : O.le K.zero q) (G0 : O.le K.zero G)
    (hG : O.le p (K.mul x G)) (og : O.le (K.mul (K.mul (K.add (K.add c c) K.one) x) q) (K.add K.one (K.neg q))) :
    O.le K.zero (K.add G (K.neg (K.mul q (K.add G (K.mul (K.add (K.add c c) K.one) p))))) := by
  have c1 := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ c0 c0) h1
  have t1 := O.mul_nonneg _ _ (VHPart.le_sub K O _ _ og) G0
  have t2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ c1 q0) (VHPart.le_sub K O _ _ hG)
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ t1 t2) (R2aAbs.leq K O _ _ ?_)
  lib_ring

/-- the pair (L, L − 1) at L = l + 1, M = L + 1 + xo -/
def ET (x : R) (l xo : Nat) : R :=
  VPairDec.E K (VXL.alphaL K (K.add K.one (K.neg x)) (l + 1)) (VXL.AL K (K.add K.one (K.neg x)) (l + 1) 0)
    (VXL.alphaL K (K.add K.one (K.neg x)) l) (VXL.AL K (K.add K.one (K.neg x)) l 0)
    (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1 + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (4 * (l + 1 + 1 + xo) + 4)) (l + 1 + 1 + xo)

set_option maxHeartbeats 0 in
/-- **the correction term is nonnegative** -/
theorem corr_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (l xo : Nat)
    (hx : O.le K.zero x) (hx1 : O.le x K.one) (hx100 : O.le (K.mul (cN K 100) x) K.one)
    (hv : O.le (cN K 3) (K.mul (cN K (l + 1 + 1)) (K.mul (cN K (l + 1 + 1)) x))) (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero (K.add (K.mul (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1 + xo) + 1)) (D2 K (K.add K.one (K.neg x)) l (l + 1 + 1 + xo + 1)))
      (K.neg (K.mul (pwR K (K.add K.one (K.neg x)) (4 * (l + 1 + 1 + xo) + 4)) (D2 K (K.add K.one (K.neg x)) l (l + 1 + 1 + xo + 2))))) := by
  have z0 := VRemI.z_nn K O x hx1
  have z1 := VRemI.z_le K O x hx
  have a0 := B2Box.cN_nn K O h1 (l + 1 + 1)
  have px := (VTailC.pos_of_v K O h1 h10 _ _ a0 hx hv).2
  have r0 := AreaLower.pw_nn K O _ z0 h1 (2 * (l + 1 + 1))
  have u0 := VHPart.le_sub K O _ _ (HeatClass.pw_le_one K O _ z0 z1 (2 * (l + 1 + 1)))
  have n1 : cN K (l + 1 + 1) = K.add (cN K (l + 1)) K.one := by rw [SU2Char.cN_add K (l + 1) 1, VRemI.c1]
  have n2 : cN K (l + 1 + 1 + xo + 1) = K.add (K.add (cN K (l + 1)) (K.add K.one K.one)) (cN K xo) := by
    rw [show l + 1 + 1 + xo + 1 = l + 1 + 1 + 1 + xo by lib_nat, SU2Char.cN_add K (l + 1 + 1 + 1) xo,
      SU2Char.cN_add K (l + 1 + 1) 1, VRemI.c1, n1]
    generalize cN K (l + 1) = b
    generalize cN K xo = s
    lib_ring
  -- Bernoulli bounds on u = 1 − r
  have ua : O.le K.zero (K.add (K.mul (K.add K.one K.one) (K.mul (K.add (cN K (l + 1)) K.one) x))
      (K.neg (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1))))))) := by
    have b := VHPart.le_sub K O _ _ (bern K O h1 x hx hx1 (2 * (l + 1 + 1)))
    rw [SU2CharExp.cN_mul K 2 (l + 1 + 1), VRemI.c2, n1] at b
    refine O.le_trans _ _ _ b (R2aAbs.leq K O _ _ ?_)
    generalize pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1)) = r
    generalize cN K (l + 1) = b
    lib_ring
  have u2 : O.le K.zero (K.add (K.add K.one (K.neg (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1))))) (K.neg (K.add x x))) := by
    have b := VFarHead.pw_anti K O h1 _ z0 z1 3 (2 * l + 1)
    rw [show 3 + (2 * l + 1) = 2 * (l + 1 + 1) by lib_nat] at b
    have t1 := VHPart.le_sub K O _ _ b
    have t2 := O.mul_nonneg _ _ hx (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ hx100) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 97) hx))
    have t3 := O.mul_nonneg _ _ hx (O.mul_nonneg _ _ hx hx)
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ t1 t2) t3) (R2aAbs.leq K O _ _ ?_)
    have e3 : pwR K (K.add K.one (K.neg x)) 3
        = K.mul (K.mul (K.mul K.one (K.add K.one (K.neg x))) (K.add K.one (K.neg x))) (K.add K.one (K.neg x)) := rfl
    have e100 : cN K 100 = K.add (cN K 97) (K.add K.one (K.add K.one K.one)) := by
      rw [show (100 : Nat) = 97 + 3 from rfl, SU2Char.cN_add K 97 3]
      show K.add (cN K 97) (K.add K.one (K.add K.one (K.add K.one K.zero))) = _
      generalize cN K 97 = c
      lib_ring
    rw [e3, e100]
    generalize pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1)) = r
    generalize cN K 97 = c
    lib_ring
  have p0 : O.le K.zero (Pp K (K.add K.one (K.neg x)) (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1)))) := by
    refine Pp_nn K O h1 h10 x _ (cN K (l + 1 + 1)) hx a0 hx100 r0 u0 ?_ (VHPart.le_sub K O _ _ (VPairInf.hv2 K O _ _ hv))
    have s := VPairB.one_sub_ge K O h1 (K.add K.one (K.neg x)) z0 z1 (2 * (l + 1 + 1))
    rw [← N0BandM.pwR_pw, VRemI.z_x K x, SU2CharExp.cN_mul K 2 (l + 1 + 1)] at s
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ s) (R2aAbs.leq K O _ _ ?_)
    generalize pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1)) = r
    generalize cN K (l + 1 + 1) = a
    generalize cN K 2 = t
    lib_ring
  have b0 := B2Box.cN_nn K O h1 (l + 1)
  have b1 : O.le K.zero (K.add (cN K (l + 1)) K.one) := HeatGoodL.add_nn K O _ _ b0 h1
  have k0 := key K O x (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1))) (cN K (l + 1)) hx b1 u2 ua u0
  have g0 := B2Box.nn_cancel K O _ _ px (O.le_trans _ _ _ p0 k0)
  have s0 := B2Box.cN_nn K O h1 xo
  have b2 := HeatGoodL.add_nn K O _ _ b0 (HeatGoodL.add_nn K O _ _ h1 h1)
  have sp := O.mul_nonneg _ _ (O.mul_nonneg _ _ s0 (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ b2 b2) s0)) p0
  have gm : O.le K.zero (Gg K (K.add K.one (K.neg x)) (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1))) (cN K (l + 1)) (cN K (l + 1 + 1 + xo + 1))) := by
    rw [n2, Gg_step]
    exact HeatGoodL.add_nn K O _ _ g0 sp
  have hG : O.le (Pp K (K.add K.one (K.neg x)) (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1))))
      (K.mul x (Gg K (K.add K.one (K.neg x)) (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1))) (cN K (l + 1)) (cN K (l + 1 + 1 + xo + 1)))) := by
    rw [n2, Gg_step]
    have t := O.add_le_add _ _ _ _ k0 (O.mul_nonneg _ _ hx sp)
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_))
    · generalize Pp K (K.add K.one (K.neg x)) (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1))) = p
      lib_ring
    · generalize Pp K (K.add K.one (K.neg x)) (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1))) = p
      generalize Gg K (K.add K.one (K.neg x)) (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1))) (cN K (l + 1)) (K.add (cN K (l + 1)) (K.add K.one K.one)) = g
      generalize cN K xo = s
      generalize cN K (l + 1) = b
      lib_ring
  have og := VPairB.one_sub_ge K O h1 (K.add K.one (K.neg x)) z0 z1 (2 * (l + 1 + 1 + xo + 1) + 1)
  rw [← N0BandM.pwR_pw, VRemI.z_x K x, SU2Char.cN_add K (2 * (l + 1 + 1 + xo + 1)) 1, SU2CharExp.cN_mul K 2 (l + 1 + 1 + xo + 1), VRemI.c1,
    VRemI.c2] at og
  have q0 := AreaLower.pw_nn K O _ z0 h1 (2 * (l + 1 + 1 + xo + 1) + 1)
  have m0 := B2Box.cN_nn K O h1 (l + 1 + 1 + xo + 1)
  have e2c : K.mul (K.add K.one K.one) (cN K (l + 1 + 1 + xo + 1)) = K.add (cN K (l + 1 + 1 + xo + 1)) (cN K (l + 1 + 1 + xo + 1)) := by
    generalize cN K (l + 1 + 1 + xo + 1) = c
    lib_ring
  rw [e2c] at og
  have cr := core K O h1 x _ _ _ _ m0 q0 gm hG og
  have A0 := AreaLower.pw_nn K O _ z0 h1 ((l + 1) * (l + 1))
  have U0 := AreaLower.pw_nn K O _ z0 h1 (2 * (l + 1 + 1 + xo) + 1)
  have fin := O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 A0) cr
  apply B2Box.nn_cancel K O _ _ hZ
  refine O.le_trans _ _ _ fin (R2aAbs.leq K O _ _ ?_)
  have d1 := Z_D2 K (K.add K.one (K.neg x)) l (l + 1 + 1 + xo + 1)
  have d2 := Z_D2 K (K.add K.one (K.neg x)) l (l + 1 + 1 + xo + 2)
  have n3 : cN K (l + 1 + 1 + xo + 2) = K.add (cN K (l + 1 + 1 + xo + 1)) K.one := by
    rw [show l + 1 + 1 + xo + 2 = l + 1 + 1 + xo + 1 + 1 from rfl, SU2Char.cN_add K (l + 1 + 1 + xo + 1) 1, VRemI.c1]
  rw [n3, Gg_up] at d2
  have eV : pwR K (K.add K.one (K.neg x)) (4 * (l + 1 + 1 + xo) + 4)
      = K.mul (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1 + xo) + 1)) (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1 + xo + 1) + 1)) := by
    rw [← GKS.pwR_add, show 4 * (l + 1 + 1 + xo) + 4 = 2 * (l + 1 + 1 + xo) + 1 + (2 * (l + 1 + 1 + xo + 1) + 1) by lib_nat]
  rw [eV]
  generalize pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1 + xo) + 1) = U
  generalize pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1 + xo + 1) + 1) = q
  generalize D2 K (K.add K.one (K.neg x)) l (l + 1 + 1 + xo + 1) = D at d1 ⊢
  generalize D2 K (K.add K.one (K.neg x)) l (l + 1 + 1 + xo + 2) = D' at d2 ⊢
  have r1 : K.mul (K.add K.one (K.neg x)) (K.add (K.mul U D) (K.neg (K.mul (K.mul U q) D')))
      = K.add (K.mul U (K.mul (K.add K.one (K.neg x)) D)) (K.neg (K.mul (K.mul U q) (K.mul (K.add K.one (K.neg x)) D'))) := by
    generalize K.add K.one (K.neg x) = Z
    lib_ring
  rw [r1, d1, d2]
  generalize pwR K (K.add K.one (K.neg x)) ((l + 1) * (l + 1)) = A
  generalize Gg K (K.add K.one (K.neg x)) (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1))) (cN K (l + 1)) (cN K (l + 1 + 1 + xo + 1)) = G
  generalize Pp K (K.add K.one (K.neg x)) (pwR K (K.add K.one (K.neg x)) (2 * (l + 1 + 1))) = p
  generalize cN K (l + 1 + 1 + xo + 1) = c
  lib_ring

/-- **the pair (L, L − 1) is nonnegative** -/
theorem Et_nn (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (x : R) (l xo : Nat) (hL : 30 ≤ l + 1) (hs : AltSplit.sgn K (l + 1) = K.one)
    (hx : O.le K.zero x) (hx1 : O.le x K.one) (hx100 : O.le (K.mul (cN K 100) x) K.one)
    (hv : O.le (cN K 3) (K.mul (cN K (l + 1 + 1)) (K.mul (cN K (l + 1 + 1)) x))) (hZ : Pos K O (K.add K.one (K.neg x))) :
    O.le K.zero (ET K x l xo) := by
  unfold ET
  rw [diffE]
  exact HeatGoodL.add_nn K O _ _ (VPairInf.E_nn K O F h1 h10 hdec harch x (l + 1) xo hL hs hx hx1 hx100 hv hZ)
    (corr_nn K O h1 h10 x l xo hx hx1 hx100 hv hZ)

end VPairInfT

#print axioms VPairInfT.sumA
#print axioms VPairInfT.diffE
#print axioms VPairInfT.Z_D2
#print axioms VPairInfT.bern
#print axioms VPairInfT.key
#print axioms VPairInfT.Pp_nn
#print axioms VPairInfT.core
#print axioms VPairInfT.corr_nn
#print axioms VPairInfT.Et_nn
