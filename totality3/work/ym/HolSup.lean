/-
  ym/HolSup — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-16q): the blocks of the slice are bounded by the mean, not by
  the exponential of the action.
  t(z) is the trace of the block at the holonomies z, S = Σ_z t(z) (weights of sum 1), D(z) = h(z,z) as in ym/BlockMove; κ is the constant of
  ym/EndHop, which does not contain the number of steps, and μ the weight of the small displacements of the j closing links (ym/TrFloor).
    avg       if 2 u(g) f(y) ≤ c (f(y g) + f(y g⁻¹)) for every g then (Σ u) f(y) ≤ c Σ f
    move      t(z)² ≤ κ² t(z g) t(z g⁻¹)
    sup       **μ t(z) ≤ κ S for every z**
    sq        D(z) ≤ t(z)²
    comp      **D(z) ≤ (ι² κ² C₀) D(x) for every z when t(x) ≥ δ S, t(x)² ≤ C₀ D(x) and ι μ δ ≥ 1**
    rho       D(x g) ≤ ρ D(x) at such an x when κ^(4 m(m−1)/2) ι² κ² C₀ ≤ ρ^m, m = 2^e
  In ym/BlockEnds the ratio of two blocks was bounded by K₀^(2T), an exponential of the coupling times the volume times the number of steps.  Here it is
  a power of 1/μ, 1/δ and C₀; μ is a power of the size of the displacements because j is the number of the closing links, not of all links.
  The inequality t(x)² ≤ C₀ D(x) with C₀ uniform in the box (HolMean.GoodHol) stays open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.EndHop

namespace HolSup

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss BlockMove BlockFib
open SlicePath (smb s1b)
open MoveLocal (ct rp)
open SU2Char (cN)
open FlatLoss (join V' pn_dg)
open HolLoss (Wp V0 pn_joiny)
open TrFloor (un mun)
open EndHop (wc wp_nn)

/-! ## an average over displacements -/

section
variable (n : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)

include w0 w11 hq in
theorem avg (f u : Cf ratR n → Q) (D : Nat) (hf : PN D n f) (hD : D ≤ E) (c : Q) (y : Cf ratR n)
    (h : ∀ g, ratO.le (ratR.mul (u g) (ratR.add (f y) (f y))) (ratR.mul c (ratR.add (f ((cfG ratR n).mu y g)) (f ((cfG ratR n).mu y ((cfG ratR n).iv g)))))) :
    ratO.le (ratR.mul (I ratR (wn w1 n) (ln l1 n) u) (f y)) (ratR.mul c (I ratR (wn w1 n) (ln l1 n) f)) := by
  have H := conf w1 l1 E hq n
  have mvp : ∀ φ : Cf ratR n → Cf ratR n, PM 1 n φ → PN E n (fun z => f (φ z)) := fun φ hφ =>
    pn_le (D * 1) E (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _)) hD) n _ (pn_cmp D 1 n _ φ hφ hf)
  have e1 : I ratR (wn w1 n) (ln l1 n) (fun g => f ((cfG ratR n).mu y g)) = I ratR (wn w1 n) (ln l1 n) f := (H _ (pn_le _ E hD n _ hf)).2 y
  have pG : PN E n (fun z => f ((cfG ratR n).mu y z)) := mvp _ (cm_mu 0 1 n _ _ (cm_c 0 n y) (cm_id n))
  have e2 : I ratR (wn w1 n) (ln l1 n) (fun g => f ((cfG ratR n).mu y ((cfG ratR n).iv g))) = I ratR (wn w1 n) (ln l1 n) f :=
    (inv_iv (cfG ratR n) (asC n) (wn w1 n) (ln l1 n) (wn_one w1 l1 w11 n) (fun z => f ((cfG ratR n).mu y z))
      (fun g => (H _ pG).2 ((cfG ratR n).iv g))
      (fun g => (H _ (mvp (fun z => (cfG ratR n).mu y ((cfG ratR n).mu ((cfG ratR n).iv z) g))
        (cm_mu 0 1 n _ _ (cm_c 0 n y) (cm_mu 1 0 n _ _ (cm_iv 1 n _ (cm_id n)) (cm_c 0 n g))))).2)).trans e1
  refine CurlMove.half ratR ratO _ _ ?_
  have s := sm_mo ratR ratO (fun g => ratR.mul (ratR.add (f y) (f y)) (ratR.mul (wn w1 n g) (u g)))
    (fun g => ratR.add (ratR.mul c (ratR.mul (wn w1 n g) (f ((cfG ratR n).mu y g)))) (ratR.mul c (ratR.mul (wn w1 n g) (f ((cfG ratR n).mu y ((cfG ratR n).iv g)))))) (ln l1 n) (fun g _ => by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (wn_nn w1 w0 n g) (to_sub ratR ratO _ _ (h g))) ?_
      generalize f ((cfG ratR n).mu y g) = p
      generalize f ((cfG ratR n).mu y ((cfG ratR n).iv g)) = r
      generalize f y = z
      generalize wn w1 n g = b
      generalize u g = v
      lib_ring)
  rw [sm_sc, sm_ad, sm_sc, sm_sc] at s
  have s' : ratO.le (ratR.mul (ratR.add (f y) (f y)) (I ratR (wn w1 n) (ln l1 n) u))
      (ratR.add (ratR.mul c (I ratR (wn w1 n) (ln l1 n) (fun g => f ((cfG ratR n).mu y g)))) (ratR.mul c (I ratR (wn w1 n) (ln l1 n) (fun g => f ((cfG ratR n).mu y ((cfG ratR n).iv g)))))) := s
  rw [e1, e2] at s'
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) s'
  generalize I ratR (wn w1 n) (ln l1 n) u = i
  generalize f y = z
  lib_ring
end

/-- twice the geometric mean -/
theorem gm (t a b κ : Q) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (κ0 : ratO.le ratR.zero κ) (h : ratO.le (ratR.mul t t) (ratR.mul (ratR.mul κ κ) (ratR.mul a b))) :
    ratO.le (ratR.add t t) (ratR.mul κ (ratR.add a b)) := by
  refine rtQ _ _ (ratO.mul_nonneg _ _ κ0 (nn_add ratR ratO _ _ a0 b0)) ?_
  have x := to_sub ratR ratO _ _ h
  have y := ratO.mul_nonneg _ _ (SphPos.sq0 κ) (SphPos.sq0 (ratR.add a (ratR.neg b)))
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ x x) (nn_add ratR ratO _ _ x x)) y) (by lib_ring)

/-! ## the blocks -/

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E)
variable (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (o1 : s1b θ (qo ratR) = true) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul θ θ) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct (rk m j) L) (ct (rp (rk m j)) P)) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ)) (κ0 : ratO.le ratR.zero κ)

/-- the sum of the traces of the blocks -/
def Sb : Q := I ratR (wn w1 j) (ln l1 j) (tb v n j m s t a b L P N d w1 l1 k)

include a0 b0 w0 in
theorem tb_nn (z : Cf ratR j) : ratO.le ratR.zero (tb v n j m s t a b L P N d w1 l1 k z) :=
  I_nn ratR ratO _ _ (wn_nn w1 w0 n) _ (fun _ => wp_nn v n j m s t a b L P a0 b0 N d w1 l1 w0 k _ _)

include a0 b0 hN w0 θ0 τ0 c0 hτ hc hκ κ0 in
/-- **the trace of a block, both ends moved** -/
theorem move (g : Cf ratR j) (hs : smb θ (n + j + m) (gj n j m g) = true) (z : Cf ratR j) :
    ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k z) (tb v n j m s t a b L P N d w1 l1 k z))
      (ratR.mul (ratR.mul κ κ) (ratR.mul (tb v n j m s t a b L P N d w1 l1 k ((cfG ratR j).mu z g)) (tb v n j m s t a b L P N d w1 l1 k ((cfG ratR j).mu z ((cfG ratR j).iv g))))) := by
  have W0 := wp_nn v n j m s t a b L P a0 b0 N d w1 l1 w0 k
  refine wc (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) (ratR.mul κ κ) (ratO.mul_nonneg _ _ κ0 κ0)
    (fun y => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) (z, y) (z, y))
    (fun y => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) ((cfG ratR j).mu z g, y) ((cfG ratR j).mu z g, y))
    (fun y => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) ((cfG ratR j).mu z ((cfG ratR j).iv g), y) ((cfG ratR j).mu z ((cfG ratR j).iv g), y))
    (fun _ => W0 _ _) (fun _ => W0 _ _) (fun _ => W0 _ _) (fun y => ?_)
  have e := EndHop.two (n + j + m) v s t a b L P a0 b0 N d hN w1 l1 w0 (rk m j) θ τ c κ θ0 τ0 c0 hτ hc hκ κ0 (gj n j m g) (off_gj n j g m) hs (k + k)
    (join (n + j) m (cfG ratR m).on (join n j z y)) (join (n + j) m (cfG ratR m).on (join n j z y))
  rw [gj_iv, gj_mu, gj_mu] at e
  exact e

include a0 b0 hN w0 w11 hq hE θ0 o1 τ0 c0 hτ hc hκ κ0 in
/-- **the trace of a block is at most the mean divided by the weight of a small ball** -/
theorem sup (z : Cf ratR j) : ratO.le (ratR.mul (mun θ w1 l1 j) (tb v n j m s t a b L P N d w1 l1 k z)) (ratR.mul κ (Sb v n j m s t a b L P N d w1 l1 k)) := by
  have T0 := tb_nn v n j m s t a b L P a0 b0 N d w1 l1 w0 k
  have tV : TK (dgr a b L P (N + d)) (n + j + m) (Wp v n j m s t a b L P (N + d) w1 l1 k) :=
    tk_pow (n + j + m) (wn w1 (n + j + m)) (ln l1 (n + j + m)) (dgr a b L P (N + d)) _
      (SliceTK.tk_W (n + j + m) v s t _ _ (SliceTK.tk_po (n + j + m) 4 _ (SliceTK.tk_ax (n + j + m) a b L P) (cof (Mx a b L P) (N + d))) (wn w1 v) (ln l1 v)) (k + k + 1)
  have dV := PolyLoss.tk_d (dgr a b L P (N + d)) (n + j + m) _ tV
  have pf : PN (dgr a b L P (N + d) + dgr a b L P (N + d)) j (tb v n j m s t a b L P N d w1 l1 k) :=
    pn_dg w1 l1 n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) _ (pn_joiny _ (n + j) m (cfG ratR m).on _ dV)
  refine avg j w1 l1 w0 w11 E hq (tb v n j m s t a b L P N d w1 l1 k) (un θ j) _ pf (Nat.le_trans (by lib_nat_le) hE) κ z (fun g => ?_)
  show ratO.le (ratR.mul (cond (smb θ j g) ratR.one ratR.zero) _) _
  cases e : smb θ j g with
  | false =>
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.mul_nonneg _ _ κ0 (nn_add ratR ratO _ _ (T0 _) (T0 _)))
    show ratR.mul ratR.zero _ = ratR.zero
    generalize ratR.add (tb v n j m s t a b L P N d w1 l1 k z) (tb v n j m s t a b L P N d w1 l1 k z) = y
    lib_ring
  | true =>
    have q := move v n j m s t a b L P a0 b0 N d hN w1 l1 w0 k θ τ c κ θ0 τ0 c0 hτ hc hκ κ0 g ((smb_gj θ o1 n j m g).trans e) z
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (gm _ _ _ κ (T0 _) (T0 _) κ0 q)
    exact ratR.one_mul _

include hL hP a0 b0 w0 w11 hq hE hE' in
/-- the squares of a block and its trace -/
theorem sq (z : Cf ratR j) : ratO.le (hb v n j m s t a b L P N d w1 l1 k z z) (ratR.mul (tb v n j m s t a b L P N d w1 l1 k z) (tb v n j m s t a b L P N d w1 l1 k z)) := by
  have S := (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + d) w1 l1 w0 w11 E hq hE hE' k).2
  refine ratO.le_trans _ _ _ (I_mo ratR ratO _ _ (wn_nn w1 w0 n) _ _ (fun y => I_mo ratR ratO _ _ (wn_nn w1 w0 n) _ _ (fun y' => S _ _))) (R2aAbs.leq ratR ratO _ _ ?_)
  exact (BlockCS.sq ratR (wn w1 n) (ln l1 n) _ _).symm

variable (C0 δ ι : Q) (nC : ratO.le ratR.zero C0) (nδ : ratO.le ratR.zero δ) (nι : ratO.le ratR.zero ι) (hι : ratO.le ratR.one (ratR.mul ι (ratR.mul (mun θ w1 l1 j) δ)))

include hL hP a0 b0 hN w0 w11 hq hE hE' θ0 o1 τ0 c0 hτ hc hκ κ0 nδ nι hι in
/-- **two blocks, one of them good** -/
theorem comp (x : Cf ratR j) (hx : ratO.le (ratR.mul δ (Sb v n j m s t a b L P N d w1 l1 k)) (tb v n j m s t a b L P N d w1 l1 k x))
    (F : ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) (tb v n j m s t a b L P N d w1 l1 k x)) (ratR.mul C0 (hb v n j m s t a b L P N d w1 l1 k x x))) (z : Cf ratR j) :
    ratO.le (hb v n j m s t a b L P N d w1 l1 k z z) (ratR.mul (ratR.mul (ratR.mul ι ι) (ratR.mul (ratR.mul κ κ) C0)) (hb v n j m s t a b L P N d w1 l1 k x x)) := by
  have T0 := tb_nn v n j m s t a b L P a0 b0 N d w1 l1 w0 k
  have S0 : ratO.le ratR.zero (Sb v n j m s t a b L P N d w1 l1 k) := I_nn ratR ratO _ _ (wn_nn w1 w0 j) _ T0
  have M0 : ratO.le ratR.zero (mun θ w1 l1 j) := I_nn ratR ratO _ _ (wn_nn w1 w0 j) _ (TrFloor.un0 θ j)
  have u := sup v n j m s t a b L P a0 b0 N d hN w1 l1 w0 w11 E hq k hE θ τ c κ θ0 o1 τ0 c0 hτ hc hκ κ0 z
  have q := sq v n j m s t a b L P hL hP a0 b0 N d w1 l1 w0 w11 E hq k hE hE' z
  refine ratO.le_trans _ _ _ q ?_
  -- t(z) ≤ ι δ κ S ≤ ι κ t(x)
  have r1 : ratO.le (tb v n j m s t a b L P N d w1 l1 k z) (ratR.mul (ratR.mul ι κ) (tb v n j m s t a b L P N d w1 l1 k x)) := by
    have p1 := ratO.mul_nonneg _ _ (T0 z) (to_sub ratR ratO _ _ hι)
    have p2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ nι nδ) (to_sub ratR ratO _ _ u)
    have p3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ nι κ0) (to_sub ratR ratO _ _ hx)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ p1 p2) p3) ?_
    generalize tb v n j m s t a b L P N d w1 l1 k z = y1
    generalize tb v n j m s t a b L P N d w1 l1 k x = y2
    generalize Sb v n j m s t a b L P N d w1 l1 k = y3
    generalize mun θ w1 l1 j = y4
    lib_ring
  have r2 := PlaqMove.mul_sq ratR ratO _ _ _ _ (T0 z) (ratO.le_trans _ _ _ (T0 z) r1) r1 r1
  refine ratO.le_trans _ _ _ r2 (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 (ratR.mul ι κ)) (to_sub ratR ratO _ _ F)) ?_)
  generalize tb v n j m s t a b L P N d w1 l1 k x = y2
  generalize hb v n j m s t a b L P N d w1 l1 k x x = y5
  lib_ring

include hL hP a0 b0 hN w0 w11 hq hE hE' θ0 o1 τ0 c0 hτ hc hκ κ0 nδ nι hι in
/-- **neighbouring blocks at a good value, without the volume and without the number of steps** -/
theorem rho (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (e : Nat)
    (hρ : ratO.le (ratR.mul (SemiConv.pw ratR (ratR.mul (ratR.mul κ κ) (ratR.mul κ κ)) (SemiConv.tri (2 ^ e))) (ratR.mul (ratR.mul ι ι) (ratR.mul (ratR.mul κ κ) C0))) (SemiConv.pw ratR ρ (2 ^ e)))
    (x : Cf ratR j) (hx : ratO.le (ratR.mul δ (Sb v n j m s t a b L P N d w1 l1 k)) (tb v n j m s t a b L P N d w1 l1 k x))
    (F : ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) (tb v n j m s t a b L P N d w1 l1 k x)) (ratR.mul C0 (hb v n j m s t a b L P N d w1 l1 k x x)))
    (g : Cf ratR j) (hs : smb θ j g = true) :
    ratO.le (hb v n j m s t a b L P N d w1 l1 k ((cfG ratR j).mu x g) ((cfG ratR j).mu x g)) (ratR.mul ρ (hb v n j m s t a b L P N d w1 l1 k x x)) := by
  have B := BlockEnds.bd v n j m s t a b L P a0 b0 N d w1 l1 w0 w11 k _ (ratO.le_refl _)
  have kn := ratO.mul_nonneg _ _ κ0 κ0
  refine SemiConv.main ratR ratO (fun i => hb v n j m s t a b L P N d w1 l1 k (BlockEnds.pg j x g i) (BlockEnds.pg j x g i)) (ratR.mul (ratR.mul κ κ) (ratR.mul κ κ))
    (fun i => HomPos.pos_ge _ (B _ _).1) (ratO.mul_nonneg _ _ kn kn) (fun i => ?_) rtQ IntBox.one_nn' _ ρ ρ0 e
    (comp v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' θ τ c κ θ0 o1 τ0 c0 hτ hc hκ κ0 C0 δ ι nδ nι hι x hx F _) hρ
  have q := EndHop.diag v n j m s t a b L P a0 b0 N d hN w1 l1 w0 k θ τ c κ θ0 τ0 c0 hτ hκ κ0 hc g ((smb_gj θ o1 n j m g).trans hs) (BlockEnds.pg j x g (i + 1))
  have back : (cfG ratR j).mu (BlockEnds.pg j x g (i + 1)) ((cfG ratR j).iv g) = BlockEnds.pg j x g i := by
    show (cfG ratR j).mu ((cfG ratR j).mu (BlockEnds.pg j x g i) g) ((cfG ratR j).iv g) = _
    rw [(asC j).as, (asC j).ir, (cfG ratR j).mu1]
  rw [back] at q
  exact q

include hL hP a0 b0 hN w0 w11 hq hE hE' θ0 o1 τ0 c0 hτ hc hκ κ0 nC nδ nι hι in
/-- **the traces of two near blocks, both good** -/
theorem near (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (e : Nat)
    (hρ : ratO.le (ratR.mul (SemiConv.pw ratR (ratR.mul (ratR.mul κ κ) (ratR.mul κ κ)) (SemiConv.tri (2 ^ e))) (ratR.mul (ratR.mul ι ι) (ratR.mul (ratR.mul κ κ) C0))) (SemiConv.pw ratR ρ (2 ^ e)))
    (x x' : Cf ratR j) (hx : ratO.le (ratR.mul δ (Sb v n j m s t a b L P N d w1 l1 k)) (tb v n j m s t a b L P N d w1 l1 k x))
    (F : ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) (tb v n j m s t a b L P N d w1 l1 k x)) (ratR.mul C0 (hb v n j m s t a b L P N d w1 l1 k x x)))
    (F' : ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x') (tb v n j m s t a b L P N d w1 l1 k x')) (ratR.mul C0 (hb v n j m s t a b L P N d w1 l1 k x' x')))
    (hs : smb θ j ((cfG ratR j).mu x ((cfG ratR j).iv x')) = true) :
    ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) (tb v n j m s t a b L P N d w1 l1 k x')) (ratR.mul (ratR.mul C0 (ratR.mul ρ (ratR.mul κ κ))) (hb v n j m s t a b L P N d w1 l1 k x x')) := by
  have Bd := BlockEnds.bd v n j m s t a b L P a0 b0 N d w1 l1 w0 w11 k _ (ratO.le_refl _)
  have hn : ∀ y y', ratO.le ratR.zero (hb v n j m s t a b L P N d w1 l1 k y y') := fun y y' => ratO.le_trans _ _ _ one_nn (Bd y y').1
  have g1 : smb θ j ((cfG ratR j).mu ((cfG ratR j).iv x) x') = true := (SliceEnd.sm_1 θ j x x').trans hs
  have g2 : smb θ j ((cfG ratR j).iv ((cfG ratR j).mu ((cfG ratR j).iv x) x')) = true := (smb_iv θ j _).trans g1
  have mv := EndHop.blocks v n j m s t a b L P a0 b0 N d hN w1 l1 w0 k θ τ c κ θ0 τ0 c0 hτ hκ κ0 hc _ ((smb_gj θ o1 n j m _).trans g1) x
  have r1 := rho v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' θ τ c κ θ0 o1 τ0 c0 hτ hc hκ κ0 C0 δ ι nδ nι hι ρ ρ0 e hρ x hx F _ g1
  have r2 := rho v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' θ τ c κ θ0 o1 τ0 c0 hτ hc hκ κ0 C0 δ ι nδ nι hι ρ ρ0 e hρ x hx F _ g2
  rw [(cfG ratR j).can] at mv r1
  exact FibMove.three ratR ratO rtQ HaarGenS.q_dec _ _ _ _ _ _ _ _ _ _ (hn x x) (hn x' x') (hn x x') (hn x _) (ratO.mul_nonneg _ _ κ0 κ0) ρ0 nC mv
    (cs v n j m s t a b L P hL hP a0 b0 N d w1 l1 w0 w11 E hq k hE hE' x _) r1 r2 F F'
end

end HolSup
#print axioms HolSup.avg
#print axioms HolSup.gm
#print axioms HolSup.tb_nn
#print axioms HolSup.move
#print axioms HolSup.sup
#print axioms HolSup.sq
#print axioms HolSup.comp
#print axioms HolSup.rho
#print axioms HolSup.near
