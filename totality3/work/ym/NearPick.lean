/-
  ym/NearPick — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-16s): the numbers in ym/NearGood are chosen.
  m = 2^e, S = BlockPick.Sc the cost of one step for the closing links, C = (48 (M+8)³)^j, μ the weight of the ball of size 1/Q' in the j closing links.
    root     κ = 1 + 1/(4 m): κ^(4 m(m−1)/2) ≤ 2^m and κ² ≤ 2
    slice    **(tr W^T)² ≤ 16 C₀ C Σ Σ W^T(p,q)² from HolMean.GoodHol with C₀ ≥ 1, when M + 7 = 4 Q'² m, 32 m S ≤ Q'², 16 m ≤ 2^(d+1), 4 C ≤ 2^m, 8 C δ ≤ 1,
             ι μ δ ≥ 1 and 2 ι² C₀ ≤ 2^m**
  Neither the number of steps nor the number of links or plaquettes enters M: S counts only the closing links and the plaquettes which touch them.  In
  ym/BlockPick the exponent was at least 2 T λ, λ of the order of the coupling times the volume.  That such an m exists with m of the order of a logarithm
  is a comparison of an exponential with powers and is not carried out here; GoodHol with C₀ uniform in the box is open, and this is not Band0.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.NearGood

namespace NearPick

open LibRing hiding pw
open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss
open GaugeFix (Tree)
open SU2Char (cN)
open HolLoss (Wp)
open HolMean (GoodHol)
open BoxLoss (Cw)
open CellMean (pk)
open SemiConv (pw tri pw_nn pw_ad pw_mu)
open BlockPick (tw tw1 le1 nn1 cN1 inv up pw_pw pw_b pw_e pw_o tri2 far_c step_c Sc c4)

theorem p2 : ∀ e : Nat, 1 ≤ 2 ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => Nat.le_trans (p2 e) (Nat.le_mul_of_pos_right (2 ^ e) (by decide))
theorem pw2 (x : Q) : pw ratR x 2 = ratR.mul x x := by
  show ratR.mul x (ratR.mul x ratR.one) = _
  lib_ring

/-- **the factor 1 + 1/(4 m)** -/
theorem root (m : Nat) (r : Q) (r0 : ratO.le ratR.zero r) (hr : ratR.mul (cN ratR (2 * m)) (ratR.add r r) = ratR.one) (hm : 1 ≤ m) :
    ratO.le (pw ratR (ratR.mul (ratR.mul (ratR.add ratR.one r) (ratR.add ratR.one r)) (ratR.mul (ratR.add ratR.one r) (ratR.add ratR.one r))) (tri m)) (pw ratR tw m) ∧
      ratO.le (ratR.mul (ratR.add ratR.one r) (ratR.add ratR.one r)) tw := by
  have k1 := le1 r r0
  have u := up r r0 (2 * m) (R2aAbs.leq ratR ratO _ _ hr)
  rw [hr] at u
  constructor
  · rw [← pw2 (ratR.add ratR.one r), ← pw_ad, pw_pw]
    have h : (2 + 2) * tri m ≤ 2 * m * m := by
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_left 2 (tri2 m)) (Nat.le_of_eq ?_))
      · generalize tri m = z
        lib_nat
      · lib_nat
    refine ratO.le_trans _ _ _ (pw_e _ k1 _ _ h) ?_
    rw [← pw_pw]
    exact pw_b _ _ (pw_nn ratR ratO one_nn _ (nn1 _ k1) _) u m
  · rw [← pw2 (ratR.add ratR.one r)]
    exact ratO.le_trans _ _ _ (pw_e _ k1 _ _ (Nat.mul_le_mul_left 2 hm)) u

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k : Nat)
variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D M : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
  (hE : M + 11 + 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (T : Tree v m s t)
variable (θ : Q) (θ0 : ratO.le ratR.zero θ) (e Q' : Nat) (eθ : ratR.mul (cN ratR Q') θ = ratR.one)
  (hd : 16 * 2 ^ e ≤ 2 ^ (d + 1))
  (hQ : ratO.le (ratR.mul (cN ratR (32 * 2 ^ e)) (Sc a b (MoveLocal.ct (BlockMove.rk m j) L) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P))) (cN ratR (Q' * Q')))
  (hM : M + 7 = 4 * (Q' * Q') * 2 ^ e)
variable (C0 δ ι : Q) (hC0 : ratO.le ratR.one C0) (δ0 : ratO.le ratR.zero δ) (nι : ratO.le ratR.zero ι)
  (hι : ratO.le ratR.one (ratR.mul ι (ratR.mul (TrFloor.mun θ w1 l1 j) δ)))
  (hC : ratO.le (ratR.mul (cN ratR 4) (pk (Cw M) j)) (pw ratR tw (2 ^ e)))
  (hδ : ratO.le (ratR.mul (cN ratR 8) (ratR.mul (pk (Cw M) j) δ)) ratR.one)
  (hι2 : ratO.le (ratR.mul tw (ratR.mul (ratR.mul ι ι) C0)) (pw ratR tw (2 ^ e)))

include hL hP a0 b0 hN w0 w11 hq hx hE hE' hD T θ0 eθ hd hQ hM hC0 δ0 nι hι hC hδ hι2 in
/-- **the loss of the slice from the good values, with explicit numbers** -/
theorem slice (G : GoodHol v n j m s t a b L P N (d + 1) w1 l1 k (GoodTr.gs v n j m s t a b L P N d w1 l1 k δ) C0) :
    ratO.le (ratR.mul (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p p)) (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p p)))
      (ratR.mul (ratR.mul (ratR.mul (cN ratR 16) C0) (pk (Cw M) j))
        (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun q =>
          ratR.mul (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p q) (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p q))))) := by
  have t0 := nn1 _ tw1
  have m1 : 1 ≤ 2 ^ e := p2 e
  have nC := nn1 _ hC0
  have θ1 : θ ≠ ratR.zero := fun z => one_ne_zero (by
    rw [z] at eθ
    refine eθ.symm.trans ?_
    generalize cN ratR Q' = y
    lib_ring)
  obtain ⟨q, η, q0, hq4, η0, hη, hf⟩ := far_c Q' (2 ^ e) M θ eθ hM
  -- r = 1/(4 m)
  obtain ⟨z, z0, ez⟩ := inv (2 ^ e) m1
  obtain ⟨h, h0, eh⟩ := inv 4 (by decide)
  have r0 := ratO.mul_nonneg _ _ z0 h0
  have e4 : cN ratR 4 = ratR.mul tw tw := c4
  have e2 : cN ratR 2 = tw := by
    show ratR.add ratR.one (ratR.add ratR.one ratR.zero) = ratR.add ratR.one ratR.one
    lib_ring
  have er : ratR.mul (cN ratR (2 * 2 ^ e)) (ratR.add (ratR.mul z h) (ratR.mul z h)) = ratR.one := by
    rw [SU2CharExp.cN_mul ratR, e2]
    rw [e4] at eh
    generalize cN ratR (2 ^ e) = y at *
    have o : ratR.mul (ratR.mul tw y) (ratR.add (ratR.mul z h) (ratR.mul z h)) = ratR.mul (ratR.mul y z) (ratR.mul (ratR.mul tw tw) h) := by
      unfold tw
      lib_ring
    rw [o, ez, eh]
    exact ratR.one_mul _
  generalize ratR.mul z h = r at *
  have er' : ratR.mul (ratR.mul (ratR.mul tw tw) (cN ratR (2 ^ e))) r = ratR.one := by
    refine Eq.trans ?_ er
    rw [SU2CharExp.cN_mul ratR, e2]
    generalize cN ratR (2 ^ e) = y
    unfold tw
    lib_ring
  obtain ⟨R1, R2⟩ := root (2 ^ e) r r0 er m1
  have k1 := le1 r r0
  have r1 : ratO.le r ratR.one := by
    have g := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (cN1 _ (Nat.mul_pos (by decide : 0 < 2) m1))) (nn_add ratR ratO _ _ r0 r0)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ g r0) ?_
    generalize cN ratR (2 * 2 ^ e) = y at *
    have z : ratR.add (ratR.mul (ratR.add y (ratR.neg ratR.one)) (ratR.add r r)) r = ratR.add (ratR.mul y (ratR.add r r)) (ratR.neg r) := by lib_ring
    rw [z, er]
  -- the cost
  have u0 := SphPos.sq0 θ
  have S0 : ratO.le ratR.zero (Sc a b (MoveLocal.ct (BlockMove.rk m j) L) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P)) := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn _) t0))
    (ratO.mul_nonneg _ _ b0 (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn _) (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn _) t0)))
  have ec : FlatStep.cs ratR a b (ratR.mul θ θ) θ (MoveLocal.ct (BlockMove.rk m j) L) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P) =
      ratR.mul (Sc a b (MoveLocal.ct (BlockMove.rk m j) L) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P)) (ratR.mul θ θ) := by
    unfold FlatStep.cs Sc tw
    generalize cN ratR (MoveLocal.ct (BlockMove.rk m j) L) = y1
    generalize cN ratR (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P) = y2
    generalize cN ratR 20 = y3
    lib_ring
  have c0 := ratO.mul_nonneg _ _ S0 u0
  have c8 : ratO.le (ratR.mul (ratR.mul (ratR.mul tw tw) tw) (ratR.mul (Sc a b (MoveLocal.ct (BlockMove.rk m j) L) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P)) (ratR.mul θ θ))) r := by
    have g := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ r0 u0) (to_sub ratR ratO _ _ hQ)
    refine of_cert ratR ratO _ _ _ g ?_
    rw [SU2CharExp.cN_mul ratR 32, SU2CharExp.cN_mul ratR Q' Q', show (32 : Nat) = 4 * 4 * 2 from rfl, SU2CharExp.cN_mul ratR (4 * 4) 2, SU2CharExp.cN_mul ratR 4 4, e4, e2]
    generalize Sc a b (MoveLocal.ct (BlockMove.rk m j) L) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P) = S at *
    generalize cN ratR (2 ^ e) = y at *
    generalize cN ratR Q' = z at *
    have g1 : ratR.mul (ratR.mul r (ratR.mul θ θ)) (ratR.add (ratR.mul z z) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.mul tw tw) (ratR.mul tw tw)) tw) y) S))) =
        ratR.add (ratR.mul r (ratR.mul (ratR.mul z θ) (ratR.mul z θ))) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.mul tw tw) tw) (ratR.mul S (ratR.mul θ θ))) (ratR.mul (ratR.mul (ratR.mul tw tw) y) r))) := by
      generalize tw = o
      lib_ring
    rw [g1, eθ, er']
    generalize ratR.mul (ratR.mul (ratR.mul tw tw) tw) (ratR.mul S (ratR.mul θ θ)) = o
    lib_ring
  have d4 : ratO.le (ratR.mul tw tw) (ratR.mul r (cN ratR (2 ^ (d + 1)))) := by
    have g := ratO.mul_nonneg _ _ r0 (to_sub ratR ratO _ _ (GaussMom.cN_mono ratR ratO one_nn _ _ hd))
    refine of_cert ratR ratO _ _ _ g ?_
    rw [SU2CharExp.cN_mul ratR 16, show (16 : Nat) = 4 * 4 from rfl, SU2CharExp.cN_mul ratR 4 4, e4]
    generalize cN ratR (2 ^ (d + 1)) = A
    generalize cN ratR (2 ^ e) = y at *
    have g1 : ratR.mul r (ratR.add A (ratR.neg (ratR.mul (ratR.mul (ratR.mul tw tw) (ratR.mul tw tw)) y))) = ratR.add (ratR.mul r A) (ratR.neg (ratR.mul (ratR.mul tw tw) (ratR.mul (ratR.mul (ratR.mul tw tw) y) r))) := by
      generalize tw = o
      lib_ring
    rw [g1, er']
    generalize ratR.mul tw tw = o
    lib_ring
  have hκ : ratO.le (ratR.mul (cN ratR (2 ^ (d + 1) + 1)) (ExpGain.ex (N + (d + 1) + (N + (d + 1))) (ratR.mul (Sc a b (MoveLocal.ct (BlockMove.rk m j) L) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P)) (ratR.mul θ θ))))
      (ratR.mul (cN ratR (2 ^ (d + 1))) (ratR.add ratR.one r)) := by
    rw [show N + (d + 1) + (N + (d + 1)) = 1 + (N + d + (N + (d + 1))) by lib_nat]
    exact step_c (d + 1) _ _ r c0 r1 c8 d4
  have κ0 := nn1 _ k1
  have p0 := pw_nn ratR ratO one_nn _ t0 (2 ^ e)
  have pC : ratO.le ratR.zero (pk (Cw M) j) := (BoxLoss.pk_p _ (HomPos.pos_ge _ (cN1 _ (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)))))) j).1
  -- the pairs which are not near and the values which are not good
  have hδ' : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (pk (Cw M) j)) (ratR.add η (ratR.add δ δ))) ratR.one := by
    refine CurlMove.half ratR ratO _ _ ?_
    have g1 := ratO.mul_nonneg _ _ η0 (to_sub ratR ratO _ _ hC)
    rw [e4] at g1
    rw [show (8 : Nat) = 4 * 2 from rfl, SU2CharExp.cN_mul ratR 4 2, e4, e2] at hδ
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ g1 (to_sub ratR ratO _ _ hf)) (to_sub ratR ratO _ _ hδ)) ?_
    generalize pk (Cw M) j = C
    generalize pw ratR tw (2 ^ e) = y
    unfold tw
    lib_ring
  have fin := NearGood.slice v n j m s t a b L P N d w1 l1 k hL hP a0 b0 hN w0 w11 E D M hq hx hE hE' hD T θ (ratR.mul θ θ) _ (ratR.add ratR.one r) θ0 (BlockFib.s1_on θ θ0 θ1) u0 c0
    (of_cert ratR ratO _ _ _ u0 (by lib_ring)) (R2aAbs.leq ratR ratO _ _ ec) hκ κ0 q η q0 hq4 η0 hη C0 δ ι (ratR.mul tw tw) nC δ0 nι (ratO.mul_nonneg _ _ t0 t0) hι hδ' e (by
      rw [pw_mu ratR tw tw]
      refine PlaqMove.mul_sq ratR ratO _ _ _ _ (pw_nn ratR ratO one_nn _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ κ0 κ0) (ratO.mul_nonneg _ _ κ0 κ0)) _) p0 R1 (ratO.le_trans _ _ _ ?_ hι2)
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 ι) nC) (to_sub ratR ratO _ _ R2)) ?_
      generalize ratR.mul (ratR.add ratR.one r) (ratR.add ratR.one r) = y
      generalize tw = o
      lib_ring) G
  have H0 : ratO.le ratR.zero (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun q =>
      ratR.mul (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p q) (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p q)))) :=
    I_nn ratR ratO _ _ (wn_nn w1 w0 _) _ (fun p => I_nn ratR ratO _ _ (wn_nn w1 w0 _) _ (fun q => TwistGap.sq0 ratR ratO _))
  refine ratO.le_trans _ _ _ fin (ratO.mul_le_mul_right _ _ _ (ratO.mul_le_mul_right _ _ _ ?_ pC) H0)
  rw [show (16 : Nat) = 4 * 4 from rfl, SU2CharExp.cN_mul ratR 4 4, e4]
  have g := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ nC (ratO.mul_nonneg _ _ t0 t0)) (to_sub ratR ratO _ _ R2)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ g g) ?_
  generalize ratR.mul (ratR.add ratR.one r) (ratR.add ratR.one r) = y
  unfold tw
  lib_ring
end

end NearPick
#print axioms NearPick.p2
#print axioms NearPick.pw2
#print axioms NearPick.root
#print axioms NearPick.slice
