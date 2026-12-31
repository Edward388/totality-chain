/-
  ym/BallEnd — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8c): the value of the power of the slice kernel at a
  point of a block and its squares over the block.
    ball_avg  if u(h) f(y)² ≤ c f(y h) f(y h⁻¹) for every h, then (Σ w u) f(y)² ≤ c Σ_z w(z) f(z)², f a polynomial in every link
    ball_end  **μ_n p(y, y)² ≤ κ^(T+1) Σ_y' w(y') p(y, y')²**, p the power of the slice kernel at the holonomies x, μ_n = Σ_h w(h) un(h) the
              weight of the configurations of the last n links near 1 (ym/TrFloor), from BlockMove.one_end
  This is the hypothesis hb of EndLoss.end_loss for the slice.  All links may move here, so κ depends on the number of links and of
  plaquettes.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BlockMove
import ym.BlockFib
import ym.TrFloor
import ym.SliceCut

namespace BallEnd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss
open SliceEnd (ir)
open SlicePath (smb s1b)
open BlockMove (one_end join_mu join_iv)
open MoveLocal (Off ct rp)
open SU2Char (cN)
open HolMove (kk kk_nn)
open HolLoss (Wp pn_joiny)
open FlatLoss (join)
open SliceCut (pt3)
open TrFloor (un un0 un1 mun)

section
variable (n : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)

include w0 w11 hq in
/-- **the average over the displacements** -/
theorem ball_avg (f u : Cf ratR n → Q) (D : Nat) (hf : PN D n f) (hD : D + D ≤ E) (c : Q) (c0 : ratO.le ratR.zero c) (y : Cf ratR n)
    (h : ∀ g, ratO.le (ratR.mul (u g) (ratR.mul (f y) (f y))) (ratR.mul c (ratR.mul (f ((cfG ratR n).mu y g)) (f ((cfG ratR n).mu y ((cfG ratR n).iv g)))))) :
    ratO.le (ratR.mul (I ratR (wn w1 n) (ln l1 n) u) (ratR.mul (f y) (f y))) (ratR.mul c (I ratR (wn w1 n) (ln l1 n) (fun z => ratR.mul (f z) (f z)))) := by
  have H := conf w1 l1 E hq n
  have F2 : PN (D + D) n (fun z => ratR.mul (f z) (f z)) := pn_mu D D n _ _ hf hf
  have mvp : ∀ φ : Cf ratR n → Cf ratR n, PM 1 n φ → PN E n (fun z => ratR.mul (f (φ z)) (f (φ z))) := fun φ hφ =>
    pn_le ((D + D) * 1) E (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _)) hD) n _ (pn_cmp (D + D) 1 n _ φ hφ F2)
  have e1 : I ratR (wn w1 n) (ln l1 n) (fun g => ratR.mul (f ((cfG ratR n).mu y g)) (f ((cfG ratR n).mu y g))) = I ratR (wn w1 n) (ln l1 n) (fun z => ratR.mul (f z) (f z)) :=
    (H _ (pn_le _ E hD n _ F2)).2 y
  have pG : PN E n (fun z => ratR.mul (f ((cfG ratR n).mu y z)) (f ((cfG ratR n).mu y z))) := mvp _ (cm_mu 0 1 n _ _ (cm_c 0 n y) (cm_id n))
  have e2 : I ratR (wn w1 n) (ln l1 n) (fun g => ratR.mul (f ((cfG ratR n).mu y ((cfG ratR n).iv g))) (f ((cfG ratR n).mu y ((cfG ratR n).iv g)))) = I ratR (wn w1 n) (ln l1 n) (fun z => ratR.mul (f z) (f z)) :=
    (inv_iv (cfG ratR n) (asC n) (wn w1 n) (ln l1 n) (wn_one w1 l1 w11 n) (fun z => ratR.mul (f ((cfG ratR n).mu y z)) (f ((cfG ratR n).mu y z)))
      (fun g => (H _ pG).2 ((cfG ratR n).iv g))
      (fun g => (H _ (mvp (fun z => (cfG ratR n).mu y ((cfG ratR n).mu ((cfG ratR n).iv z) g))
        (cm_mu 0 1 n _ _ (cm_c 0 n y) (cm_mu 1 0 n _ _ (cm_iv 1 n _ (cm_id n)) (cm_c 0 n g))))).2)).trans e1
  refine CurlMove.half ratR ratO _ _ ?_
  have s := sm_mo ratR ratO (fun g => ratR.mul (ratR.add (ratR.mul (f y) (f y)) (ratR.mul (f y) (f y))) (ratR.mul (wn w1 n g) (u g)))
    (fun g => ratR.add (ratR.mul c (ratR.mul (wn w1 n g) (ratR.mul (f ((cfG ratR n).mu y g)) (f ((cfG ratR n).mu y g)))))
      (ratR.mul c (ratR.mul (wn w1 n g) (ratR.mul (f ((cfG ratR n).mu y ((cfG ratR n).iv g))) (f ((cfG ratR n).mu y ((cfG ratR n).iv g))))))) (ln l1 n) (fun g _ => by
      have a := to_sub ratR ratO _ _ (h g)
      have q := ratO.mul_nonneg _ _ c0 (SphPos.sq0 (ratR.add (f ((cfG ratR n).mu y g)) (ratR.neg (f ((cfG ratR n).mu y ((cfG ratR n).iv g))))))
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (wn_nn w1 w0 n g) (nn_add ratR ratO _ _ q (nn_add ratR ratO _ _ a a))) ?_
      generalize f ((cfG ratR n).mu y g) = p
      generalize f ((cfG ratR n).mu y ((cfG ratR n).iv g)) = r
      generalize f y = z
      generalize wn w1 n g = b
      generalize u g = v
      lib_ring)
  rw [sm_sc, sm_ad, sm_sc, sm_sc] at s
  have s' : ratO.le (ratR.mul (ratR.add (ratR.mul (f y) (f y)) (ratR.mul (f y) (f y))) (I ratR (wn w1 n) (ln l1 n) u))
      (ratR.add (ratR.mul c (I ratR (wn w1 n) (ln l1 n) (fun g => ratR.mul (f ((cfG ratR n).mu y g)) (f ((cfG ratR n).mu y g)))))
        (ratR.mul c (I ratR (wn w1 n) (ln l1 n) (fun g => ratR.mul (f ((cfG ratR n).mu y ((cfG ratR n).iv g))) (f ((cfG ratR n).mu y ((cfG ratR n).iv g))))))) := s
  rw [e1, e2] at s'
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) s'
  generalize I ratR (wn w1 n) (ln l1 n) u = i
  generalize ratR.mul (f y) (f y) = z
  lib_ring
end

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E)
variable (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (o1 : s1b θ (qo ratR) = true) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct (fun _ => true) L) (ct (rp (fun _ => true)) P)) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ)) (κ0 : ratO.le ratR.zero κ)

theorem pt3_mu (x : Cf ratR j) (y h : Cf ratR n) : (cfG ratR (n + j + m)).mu (pt3 n j m x y) (pt3 n j m (cfG ratR j).on h) = pt3 n j m x ((cfG ratR n).mu y h) := by
  unfold SliceCut.pt3
  rw [join_mu, join_mu, (cfG ratR m).mu1, (cfG ratR j).mu1]
theorem pt3_iv (h : Cf ratR n) : (cfG ratR (n + j + m)).iv (pt3 n j m (cfG ratR j).on h) = pt3 n j m (cfG ratR j).on ((cfG ratR n).iv h) := by
  unfold SliceCut.pt3
  rw [join_iv, join_iv, (cfG ratR m).iv1, (cfG ratR j).iv1]

include hL hP a0 b0 hN w0 w11 hq hE hE' θ0 o1 τ0 c0 hτ hc hκ κ0 in
/-- **the value at a point of the block and the squares over the block** -/
theorem ball_end (x : Cf ratR j) (y : Cf ratR n) :
    ratO.le (ratR.mul (mun θ w1 l1 n) (ratR.mul ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y)) ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y))))
      (ratR.mul (kk ratR κ (k + k + 1)) (I ratR (wn w1 n) (ln l1 n) (fun y' => ratR.mul ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y')) ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y'))))) := by
  have K0 := kk_nn ratR ratO κ κ0 (k + k + 1)
  have W0 : ∀ p q, ratO.le ratR.zero ((Wp v n j m s t a b L P (N + d) w1 l1 k) p q) := pow_nn ratR ratO _ _ _ (wn_nn w1 w0 _)
    (fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 (N + d) _ _)) (k + k + 1)
  have tV : TK (dgr a b L P (N + d)) (n + j + m) (Wp v n j m s t a b L P (N + d) w1 l1 k) :=
    tk_pow (n + j + m) (wn w1 (n + j + m)) (ln l1 (n + j + m)) (dgr a b L P (N + d)) _
      (SliceTK.tk_W (n + j + m) v s t _ _ (SliceTK.tk_po (n + j + m) 4 _ (SliceTK.tk_ax (n + j + m) a b L P) (cof (Mx a b L P) (N + d))) (wn w1 v) (ln l1 v)) (k + k + 1)
  have pf : PN (dgr a b L P (N + d)) n (fun y' => (Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y')) :=
    pn_joiny _ n j x _ (pn_joiny _ (n + j) m (cfG ratR m).on _ (tk_y _ _ _ (pt3 n j m x y) tV))
  refine ball_avg n w1 l1 w0 w11 E hq (fun y' => (Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y')) (un θ n) _ pf
    (Nat.le_trans (by lib_nat_le) hE) _ K0 y (fun g => ?_)
  show ratO.le (ratR.mul (cond (smb θ n g) ratR.one ratR.zero) _) _
  cases e : smb θ n g with
  | false =>
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.mul_nonneg _ _ K0 (ratO.mul_nonneg _ _ (W0 _ _) (W0 _ _)))
    show ratR.mul ratR.zero _ = ratR.zero
    generalize ratR.mul ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y)) ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y)) = z
    lib_ring
  | true =>
    have hs : smb θ (n + j + m) (pt3 n j m (cfG ratR j).on g) = true :=
      (BlockFib.smb_l θ o1 (n + j) _ m).trans ((BlockFib.smb_l θ o1 n g j).trans e)
    have q := one_end (n + j + m) v s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' (fun _ => true) θ τ c κ θ0 τ0 c0 hτ hc hκ κ0
      (pt3 n j m (cfG ratR j).on g) (fun _ h => Bool.noConfusion h) hs (pt3 n j m x y) (pt3 n j m x y)
    rw [pt3_iv, pt3_mu, pt3_mu] at q
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) q
    exact ratR.one_mul _
end

end BallEnd

#print axioms BallEnd.ball_avg
#print axioms BallEnd.ball_end
