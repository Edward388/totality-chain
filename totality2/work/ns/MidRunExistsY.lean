/-
  ns/MidRunExistsY.lean — T37 goal G795cnR3-S3d-18 (the small-data case of G795cnR3): for a real, divergence-free
  datum L, viscosity nu > 0 and a time T, if the datum is small in the sense
      K1 X0(L) < nu/2  and  K2 X0(L) < nu/2      (X0 L = sum |v|, K1 = 4 c48, K2 = 2 (288 + 288); SmallY)
  then there are B and N0 such that for every N >= N0, N > 0 and every box size R a good approximate Crank-Nicolson
  run from the truncated datum exists (stmt/NSCNR2.CNRunG) with enstrophy <= B up to step T N (small_r3). The bound
  B = (Y0 L + (nu/2) T0 L + T)^2 and N0 do not depend on R or N.
    core       w - k Z >= 0 from Z <= X + h G, w - k X >= 0, n0 (w - k X) >= k G and h n0 <= 1
    pick       an n with n m >= k G for m > 0 (archimedean, ns/CNParam.arch_w)
    h_le       h = 1/N gives h n0 <= 1 for n0 <= N
    steps_h    (T N) h^2 = T h for h = 1/N
    small_r3   the statement G795cnR3small, through ns/MidRunGlueY.run_y_glue with T N steps and ns/Z0Bound
  Lean 4 core plus ns/MidRunGlueY, ns/Z0Bound, ns/Enst2DBound, ns/CNParam, ns/CNOne, ns/GridMap. Proofs by hand.
-/
import ns.MidRunGlueY
import ns.Z0Bound
import ns.Enst2DBound
import ns.CNParam
import ns.CNOne
import ns.GridMap
import hodge.NegKernel
import hodge.QLe

namespace MidRunExistsY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall MidIter MidRun QBle MidRunY Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Small data: K1 X0 < nu/2 and K2 X0 < nu/2, with K1 = 4 c48 and K2 = 2 (288 + 288).** -/
def SmallY (L : List (K3 × V)) (ν : Q) : Prop :=
  0 < (A (M ν GalerkinCN.halfQ) (N (M (M c48 (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (Z0Bound.X0 L)))).num ∧ 0 < (A (M ν GalerkinCN.halfQ) (N (M (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A ratR.one ratR.one)) (Z0Bound.X0 L)))).num

/-- **G795cnR3 for small data.** -/
def G795cnR3small : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), RealField L → DivFree L → 0 < ν.num → SmallY L ν →
    ∃ B : Q, ∃ N0 : Nat, ∀ (Nn R : Nat), N0 ≤ Nn → 0 < Nn →
      ∃ a : Nat → K3 → V, CNRunG R Nn ν L a ∧ ∀ t, t ≤ T * Nn → GalerkinQ.leQ (enstrophy R (a t)) B

/-- **The arithmetic of one condition: w - k Z >= 0.** -/
theorem core (k w X Z h G n0 : Q) (hk : ratPos.nn k) (hh : ratPos.nn h)
    (hZ : ratPos.nn (A (A X (M h G)) (N Z))) (hm : ratPos.nn (A w (N (M k X))))
    (hN : ratPos.nn (A (M n0 (A w (N (M k X)))) (N (M k G)))) (h1 : ratPos.nn (A ratR.one (N (M h n0)))) :
    ratPos.nn (A w (N (M k Z))) :=
  PpLip.nn_eq (show A w (N (M k Z)) = A (A (M (A w (N (M k X))) (A ratR.one (N (M h n0))))
      (M h (A (M n0 (A w (N (M k X)))) (N (M k G))))) (M k (A (A X (M h G)) (N Z))) by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hm h1) (ratPos.nn_mul _ _ hh hN)) (ratPos.nn_mul _ _ hk hZ))

/-- **Archimedes: n m >= k G for some n, when m > 0.** -/
theorem pick (k G m : Q) (hm : 0 < m.num) : ∃ n : Nat, ratPos.nn (A (M (castN ratR n) m) (N (M k G))) := by
  have hne : m ≠ zeroQ := Enst2DBound.nu_ne m hm
  have hmn : ratPos.nn m := CNRunE.nn_of_pos m hm
  obtain ⟨d, hd, he⟩ := CNParam.arch_w (M (M k G) (invQ m))
  refine ⟨absN (M (M k G) (invQ m)).num, ?_⟩
  rw [← he]
  have hi : M m (invQ m) = ratR.one := mul_invQ _ hne
  revert hi
  generalize invQ m = i
  intro hi
  have e : A (M (A (M (M k G) i) d) m) (N (M k G)) = A (M d m) (M (M k G) (A (M m i) (N ratR.one))) := by lib_ring
  rw [e, hi]
  exact PpLip.nn_eq (show A (M d m) (M (M k G) (A ratR.one (N ratR.one))) = M d m by lib_ring) (ratPos.nn_mul _ _ hd hmn)

/-- castN is nonnegative. -/
theorem cast_nn (n : Nat) : ratPos.nn (castN ratR n) := by
  rw [Enst2DBound.castN_qI n]
  exact CxBd.nn_nat n

/-- **h = 1/N gives h n0 <= 1 for n0 <= N.** -/
theorem h_le (N0 Nn : Nat) (hle : N0 ≤ Nn) (hN : 0 < Nn) :
    ratPos.nn (A ratR.one (N (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (castN ratR N0)))) := by
  obtain ⟨k, hk⟩ := NegKernel.le_ex hle
  have hq := Enst2DBound.hq Nn hN
  have e1 : GalerkinQ.qI (Int.ofNat Nn) = A (castN ratR N0) (castN ratR k) := by
    rw [← Enst2DBound.castN_qI Nn, hk, GridMap.castN_add']
  have hb := cast_nn k
  have hh := Enst2DUnif.nn_h Nn
  revert hq hh
  rw [e1]
  generalize invQ (A (castN ratR N0) (castN ratR k)) = h
  revert hb
  generalize castN ratR N0 = a
  generalize castN ratR k = b
  intro hb hq hh
  have e2 : A ratR.one (N (M h a)) = M h b := by
    rw [← hq]
    lib_ring
  rw [e2]
  exact ratPos.nn_mul _ _ hh hb

/-- **(T N) h^2 = T h for h = 1/N.** -/
theorem steps_h (T Nn : Nat) (hN : 0 < Nn) :
    M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn))))
      = M (castN ratR T) (invQ (GalerkinQ.qI (Int.ofNat Nn))) := by
  have hq := Enst2DBound.hq Nn hN
  rw [CNOne.cast_mul, Enst2DBound.castN_qI Nn]
  revert hq
  generalize invQ (GalerkinQ.qI (Int.ofNat Nn)) = h
  generalize GalerkinQ.qI (Int.ofNat Nn) = q
  generalize castN ratR T = c
  intro hq
  rw [show M (M c q) (M h h) = M (M c h) (M q h) by lib_ring, hq]
  lib_ring

/-- castN 1 = 1 + 0. -/
theorem cast_one : castN ratR 1 = A ratR.one ratR.zero := rfl

theorem lin1 (c w S : Q) : A w (N (M c (A (A S S) (A S S)))) = A w (N (M (M c (A (A ratR.one ratR.one) (A ratR.one ratR.one))) S)) := by
  lib_ring

theorem lin2 (P w S : Q) : A w (N (M (A P P) (A S S))) = A w (N (M (M (A P P) (A ratR.one ratR.one)) S)) := by
  lib_ring

theorem zid (X h w D c Z : Q) : A (A X (M h (A (M w D) c))) (N (A Z (M c h))) = A (A X (M (M h w) D)) (N Z) := by
  lib_ring

theorem nid1 (a b m kG : Q) : A (M (A a b) m) (N kG) = A (A (M a m) (N kG)) (M b m) := by
  lib_ring

theorem nid2 (a b m kG : Q) : A (M (A a b) m) (N kG) = A (A (M b m) (N kG)) (M a m) := by
  lib_ring

theorem bid (Y h w T0 Z c : Q) : A (A (A Y (M w T0)) c) (N (A Z (M c h)))
    = A (A (A Y (M (M h w) T0)) (N Z)) (M (A ratR.one (N (M h (A ratR.one ratR.zero)))) (A (M w T0) c)) := by
  lib_ring

theorem fin (b y E : Q) (h1 : ratPos.nn (A (M b b) (N (M y y)))) (h2 : ratPos.nn (A (M y y) (N E))) :
    ratPos.nn (A (M b b) (N E)) :=
  PpLip.nn_eq (show A (M b b) (N E) = A (A (M b b) (N (M y y))) (A (M y y) (N E)) by lib_ring) (ratPos.nn_add _ _ h1 h2)

theorem k1_nn : ratPos.nn (M c48 (A (A ratR.one ratR.one) (A ratR.one ratR.one))) :=
  ratPos.nn_mul _ _ c48_nn' (ratPos.nn_add _ _ (ratPos.nn_add _ _ E0Bound.nn_one E0Bound.nn_one) (ratPos.nn_add _ _ E0Bound.nn_one E0Bound.nn_one))

theorem c6_nn : ratPos.nn (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ E0Bound.nn_one E0Bound.nn_one) E0Bound.nn_one) E0Bound.nn_one) E0Bound.nn_one) E0Bound.nn_one

theorem c2_nn : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ E0Bound.nn_one E0Bound.nn_one

theorem p288_nn : ratPos.nn (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) :=
  ratPos.nn_mul _ _ (ratPos.nn_mul _ _ c6_nn (ratPos.nn_add _ _ E0Bound.nn_one (ratPos.nn_add _ _ c2_nn E0Bound.nn_one)))
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ c2_nn c2_nn) (ratPos.nn_add _ _ (ratPos.nn_add _ _ c2_nn c2_nn) (ratPos.nn_add _ _ c2_nn c2_nn)))

theorem k2_nn : ratPos.nn (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A ratR.one ratR.one)) :=
  ratPos.nn_mul _ _ (ratPos.nn_add _ _ p288_nn p288_nn) c2_nn

set_option maxHeartbeats 0 in
/-- **G795cnR3 for small data.** -/
theorem small_r3 : G795cnR3small := fun L ν T hR hD hν hs => by
  have hnu : ratPos.nn ν := CNRunE.nn_of_pos ν hν
  have hw : ratPos.nn (M ν GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu MidNext.hf_nn
  have m1n : ratPos.nn (A (M ν GalerkinCN.halfQ) (N (M (M c48 (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (Z0Bound.X0 L)))) := CNRunE.nn_of_pos _ hs.1
  have m2n : ratPos.nn (A (M ν GalerkinCN.halfQ) (N (M (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A ratR.one ratR.one)) (Z0Bound.X0 L)))) := CNRunE.nn_of_pos _ hs.2
  obtain ⟨n1, k1⟩ := pick (M c48 (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (A (M (M ν GalerkinCN.halfQ) (Z0Bound.D0 L)) (castN ratR T)) _ hs.1
  obtain ⟨n2, k2⟩ := pick (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A ratR.one ratR.one)) (A (M (M ν GalerkinCN.halfQ) (Z0Bound.D0 L)) (castN ratR T)) _ hs.2
  refine ⟨M (A (A (Y0Bound.Y0 L) (M (M ν GalerkinCN.halfQ) (Z0Bound.T0 L))) (castN ratR T)) (A (A (Y0Bound.Y0 L) (M (M ν GalerkinCN.halfQ) (Z0Bound.T0 L))) (castN ratR T)), n1 + n2, fun Nn R hle hN => ?_⟩
  have hh : ratPos.nn (invQ (GalerkinQ.qI (Int.ofNat Nn))) := Enst2DUnif.nn_h Nn
  have hz : (M ν GalerkinCN.halfQ) ≠ zeroQ := Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne ν hν)
    (Enst2DBound.h_ne 2 (Nat.succ_le_succ (Nat.zero_le 1)))
  have hhz : (invQ (GalerkinQ.qI (Int.ofNat Nn))) ≠ zeroQ := Enst2DBound.h_ne Nn hN
  have eT := steps_h T Nn hN
  have zm := Z0Bound.zm_bound R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν hh hnu L
  have zy := Z0Bound.zy_bound R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν hh hnu L
  have h1 := h_le (n1 + n2) Nn hle hN
  have h1' := h_le 1 Nn hN hN
  rw [cast_one] at h1'
  have cT := cast_nn T
  have hT0 : ratPos.nn (Z0Bound.T0 L) :=
    PpLip.nn_eq (show (Z0Bound.T0 L) = A (A (Z0Bound.T0 L) (N (MidKeepY.wT R (GalerkinCN.trunc R (fieldOf L))))) (MidKeepY.wT R (GalerkinCN.trunc R (fieldOf L))) by lib_ring)
      (ratPos.nn_add _ _ (Z0Bound.t0_bound R L) (MidKeepY.wT_nn R _))
  have hZY := MidRunY.ZY_nn R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν hh hnu (GalerkinCN.trunc R (fieldOf L))
  have hZ : ratPos.nn (A (A (Z0Bound.X0 L) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (A (M (M ν GalerkinCN.halfQ) (Z0Bound.D0 L)) (castN ratR T)))) (N (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (invQ (GalerkinQ.qI (Int.ofNat Nn))))))) := by
    rw [zid]
    exact zm
  have hN1 : ratPos.nn (A (M (castN ratR (n1 + n2)) (A (M ν GalerkinCN.halfQ) (N (M (M c48 (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (Z0Bound.X0 L))))) (N (M (M c48 (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (A (M (M ν GalerkinCN.halfQ) (Z0Bound.D0 L)) (castN ratR T))))) := by
    rw [GridMap.castN_add', nid1]
    exact ratPos.nn_add _ _ k1 (ratPos.nn_mul _ _ (cast_nn n2) m1n)
  have hN2 : ratPos.nn (A (M (castN ratR (n1 + n2)) (A (M ν GalerkinCN.halfQ) (N (M (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A ratR.one ratR.one)) (Z0Bound.X0 L))))) (N (M (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A ratR.one ratR.one)) (A (M (M ν GalerkinCN.halfQ) (Z0Bound.D0 L)) (castN ratR T))))) := by
    rw [GridMap.castN_add', nid2]
    exact ratPos.nn_add _ _ k2 (ratPos.nn_mul _ _ (cast_nn n1) m2n)
  have hS1 := core _ _ _ _ _ _ _ k1_nn hh hZ m1n hN1 h1
  have hS2 := core _ _ _ _ _ _ _ k2_nn hh hZ m2n hN2 h1
  have hBnu : ratPos.nn (A (M ν GalerkinCN.halfQ) (N (M c48 (A (A (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn)))))) (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn))))))) (A (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn)))))) (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn))))))))))) := by
    rw [eT, lin1]
    exact hS1
  have hBW : ratPos.nn (A (M ν GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn)))))) (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn)))))))))) := by
    rw [eT, lin2]
    exact hS2
  obtain ⟨b, hb, hE⟩ := MidRunGlueY.run_y_glue L hR hD R Nn hN (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν rfl hh hnu hz hhz (T * Nn) hBnu hBW
  refine ⟨b, hb, fun t ht => ?_⟩
  have e := hE t ht
  rw [eT] at e
  have hy : ratPos.nn (A (MidOneY.ZY R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (invQ (GalerkinQ.qI (Int.ofNat Nn))))) := ratPos.nn_add _ _ hZY (ratPos.nn_mul _ _ cT hh)
  have hby : ratPos.nn (A (A (A (Y0Bound.Y0 L) (M (M ν GalerkinCN.halfQ) (Z0Bound.T0 L))) (castN ratR T)) (N (A (MidOneY.ZY R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (invQ (GalerkinQ.qI (Int.ofNat Nn))))))) := by
    rw [bid]
    exact ratPos.nn_add _ _ zy (ratPos.nn_mul _ _ h1' (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hw hT0) cT))
  exact QLe.le_of_nn_sub (fin _ _ _ (MidRunEnsY.sq_le _ _ hy hby) e)

end MidRunExistsY

#print axioms MidRunExistsY.SmallY
#print axioms MidRunExistsY.G795cnR3small
#print axioms MidRunExistsY.core
#print axioms MidRunExistsY.pick
#print axioms MidRunExistsY.cast_nn
#print axioms MidRunExistsY.h_le
#print axioms MidRunExistsY.steps_h
#print axioms MidRunExistsY.cast_one
#print axioms MidRunExistsY.lin1
#print axioms MidRunExistsY.lin2
#print axioms MidRunExistsY.zid
#print axioms MidRunExistsY.nid1
#print axioms MidRunExistsY.nid2
#print axioms MidRunExistsY.bid
#print axioms MidRunExistsY.fin
#print axioms MidRunExistsY.k1_nn
#print axioms MidRunExistsY.c6_nn
#print axioms MidRunExistsY.c2_nn
#print axioms MidRunExistsY.p288_nn
#print axioms MidRunExistsY.k2_nn
#print axioms MidRunExistsY.small_r3
