/-
  ym/BoxConv — T45C-g5 step g5-9c (iv): convergence of the Wilson expectations along the periodic boxes, without any
  choice.  For a family of observables X_H (the same observable in every box of half size H ≥ h₀, ym/BoxComp) put
      S(N) = the product expectation of X in the box of half size h₀ + N with weights truncated at order N.
  This is an explicit sequence of rationals.  Since the comparison of two boxes is uniform in the truncation order,
      ∀ e > 0  ∃ K  ∀ H ≥ K  ∃ N₀  ∀ N ≥ N₀   |Z_N(X_H)/Z_N(1) − S(N)| ≤ e,
  which is the convergence clause of T45C, and S is a Cauchy sequence.
    decay        r < 1 ⇒ C r^k ≤ e for some k
    Cst_mono, Bk_le   the constants uniformly in the truncation order
    ew_close     the product expectations of two boxes are e-close, uniformly in the order and in the larger box
    box_conv     **convergence of the Wilson expectations along the boxes**
    s_cauchy     the limit sequence is Cauchy
  Lean 4 core only, no axioms.
-/
import ym.LatRatio
import ym.LatSeqCauchy
import lib.CRealGeom
import lib.RatArch

namespace BoxConv

open YMChain hiding Site sites up planes tsh
open LinkIntegral Closure Factor Seeds Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat LibRing Open.YangMills
  Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing TorusDeg WilsonMatch GapWilson BoxProd BoxComp CauchyTorus
  GapWilsonLim

theorem le0 {x : Q} (h : ratPos.nn x) : ratO.le ratR.zero x := nn_of_eq (by unfold sub; lib_ring) h
theorem nn0 {x : Q} (h : ratO.le ratR.zero x) : ratPos.nn x := nn_of_eq (by unfold sub; lib_ring) h

theorem close_of_abs (e a b : Q) (h : TMZ.AbsLe ratR ratO e (ratR.add a (ratR.neg b))) : qclose e a b :=
  ⟨nn_of_eq (by unfold sub; lib_ring) h.2, nn_of_eq (by unfold sub; lib_ring) h.1⟩

theorem pw_eq (q : Q) : ∀ n, LibGeomCauchy.pw ratR q n = pwR ratR q n
  | 0 => rfl
  | n + 1 => congrArg (fun t => ratR.mul t q) (pw_eq q n)

/-- **geometric decay** -/
theorem decay (r C e : Q) (hr : ratO.le ratR.zero r) (hr1 : qpos (sub ratR ratR.one r)) (hC : ratO.le ratR.zero C) (he : qpos e) :
    ∃ k, ratO.le (ratR.mul C (pwR ratR r k)) e := by
  obtain ⟨u, eu⟩ : ∃ u : Q, u = sub ratR ratR.one r := ⟨_, rfl⟩
  rw [← eu] at hr1
  have hiu := ratOF.mul_inv u hr1.2
  have hie := ratOF.mul_inv e he.2
  have hu0 := le0 hr1.1
  have he0 := le0 he.1
  have hr1' : LibGron.le ratR ratPos r ratR.one := by
    show ratPos.nn (sub ratR ratR.one r)
    rw [← eu]
    exact hr1.1
  obtain ⟨N, hN⟩ := LibRatArch.rat_arch (ratR.mul C (ratR.mul (ratOF.inv u) (ratOF.inv e)))
  have m2 := LibCRealGeom.cast_pw_u ratR ratPos (nn0 hr) hr1' N
  rw [← eu, pw_eq] at m2
  have hp := pw_nnG ratR ratO one_nn r hr N
  generalize ratOF.inv u = iu at hiu hN
  generalize ratOF.inv e = ie at hie hN
  generalize castN ratR N = n at hN m2
  refine ⟨N, ?_⟩
  generalize pwR ratR r N = t at m2 hp ⊢
  have a1 := ratPos.nn_mul _ _ (nn0 (ratO.mul_nonneg _ _ hp (ratO.mul_nonneg _ _ hu0 he0))) hN
  have a2 := ratPos.nn_mul _ _ he.1 m2
  have a3 := ratPos.nn_add _ _ a1 a2
  show ratPos.nn (sub ratR e (ratR.mul C t))
  refine nn_of_eq ?_ a3
  have ex : ratR.mul C t = ratR.mul (ratR.mul C t) (ratR.mul (ratR.mul u iu) (ratR.mul e ie)) := by
    rw [hiu, hie]
    lib_ring
  rw [ex]
  unfold sub
  lib_ring

section gen
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem Cst_mono (h1 : O.le K.zero K.one) (hv0 K1 K2 κ κ' y : R) (D : Nat) (hv : O.le K.zero hv0) (hK1 : O.le K.zero K1)
    (hK : O.le K1 K2) (hκ : O.le K.zero κ) (hκ' : O.le κ κ') (hy : O.le K.zero y) :
    O.le (Cst K hv0 K1 κ y D) (Cst K hv0 K2 κ' y D) := by
  have k2 := TMZ.nn_add K O _ _ hK1 hK1
  have kk := O.add_le_add _ _ _ _ hK hK
  have qq := O.mul_nonneg _ _ hκ hκ
  have pq := pw_nnG K O h1 _ qq D
  have py := pw_nnG K O h1 _ (TMZ.nn_add K O _ _ h1 hy) D
  exact mul_mono K O _ _ _ _ hv (O.le_refl _)
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ k2 k2) pq) py)
    (mul_mono K O _ _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ k2 k2) pq)
      (mul_mono K O _ _ _ _ (O.mul_nonneg _ _ k2 k2) (mul_mono K O _ _ _ _ k2 kk k2 kk) pq
        (pw_mono' K O h1 _ _ qq (mul_mono K O _ _ _ _ hκ hκ' hκ hκ') D)) py (O.le_refl _))

end gen

/-- the constant of the comparison, uniform in the truncation order -/
def Bs (Ds : Nat) (κs y : Q) (s : Nat) : Q :=
  ratR.mul (ratR.mul κs (Cst ratR WSplit.hq (ratR.add ratR.one ratR.one) κs y (Ds + 4 * 24))) (natR ratR s)

theorem hq_nn : ratO.le ratR.zero WSplit.hq := PlaqW.inv_nn _ (TMZ.nn_add ratR ratO _ _ one_nn one_nn) HaarGenE.two_ne'

theorem eA_nn (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat) : ratO.le ratR.zero (eA β N) :=
  TruncGap.sumA_nn ratR ratO (ProdBridgeE.aT ratR ExpRat.cfQ β) (aT_nn β hβ) (N + 1)

theorem Bs_nn (Ds : Nat) (κs y : Q) (s : Nat) (hκ : ratO.le ratR.zero κs) (hy : ratO.le ratR.zero y) : ratO.le ratR.zero (Bs Ds κs y s) :=
  ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hκ (Cst_nn ratR ratO one_nn _ _ _ _ _ hq_nn (TMZ.nn_add ratR ratO _ _ one_nn one_nn) hκ hy))
    (Geom.natR_nn ratR ratO one_nn s)

theorem Bk_le (Ds : Nat) (β : Q) (N : Nat) (m κ κs u x y : Q) (sc : SC β N m κ u x y) (hκs : ratO.le κ κs) (b s k : Nat) :
    ratO.le (Bk Ds β N κ u y b s k) (ratR.mul (Bs Ds κs y s) (pwR ratR (ratR.mul u (natR ratR b)) k)) := by
  have κ0 := ratO.le_trans _ _ _ one_nn sc.hκ1
  have ε0 := eA_nn β sc.hβ N
  have ε1 : ratO.le (eA β N) ratR.one := by
    have q := sc.hmε
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by rw [← q]; lib_ring) sc.hm)
  have K10 := TMZ.nn_add ratR ratO _ _ one_nn ε0
  have hn := Geom.natR_nn ratR ratO one_nn s
  have hb := Geom.natR_nn ratR ratO one_nn b
  have hC := Cst_mono ratR ratO one_nn WSplit.hq _ (ratR.add ratR.one ratR.one) κ κs y (Ds + 4 * 24) hq_nn K10
    (ratO.add_le_add _ _ _ _ (ratO.le_refl _) ε1) κ0 hκs sc.hy
  have hC0 := Cst_nn ratR ratO one_nn WSplit.hq _ κ y (Ds + 4 * 24) hq_nn K10 κ0 sc.hy
  exact mul_mono ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ κ0 hC0) hn)
    (mul_mono ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ κ0 hC0) (mul_mono ratR ratO _ _ _ _ κ0 hκs hC0 hC) hn (ratO.le_refl _))
    (pw_nnG ratR ratO one_nn _ (ratO.mul_nonneg _ _ sc.hu0 hb) k) (ratO.le_refl _)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- the same observable in every box of half size at least h₀ -/
structure Fam (Ds h0 mo : Nat) (p : Nat → List Nat) (X : Nat → MP) : Prop where
  ob : ∀ H, h0 ≤ H → Ob G h hh Ds H mo (p H) (X H)
  vars : ∀ H, h0 ≤ H → BlockDep.VarsIn (2 * G.N * G.N) (AreaUpper.tr (nLinks H)) (X H)
  same : ∀ H d, h0 ≤ H → Same G H d (X H) (X (H + d))

include hh in
/-- **the product expectations of two boxes are close** -/
theorem ew_close (hN : 0 < G.N) (β : Q) (mf κf : Nat → Q) (κs u x y : Q) (sc : ∀ N, SC β N (mf N) (κf N) u x y)
    (hκs : ∀ N, ratO.le (κf N) κs) {Ds : Nat} (b s : Nat) (hb : b = 4 * 24 + 2) (hs : s = Ds * (b * b) + 1)
    (hr1 : qpos (sub ratR ratR.one (ratR.mul u (natR ratR b)))) (h0 mo : Nat) (p : Nat → List Nat) (X : Nat → MP)
    (fam : Fam G h hh Ds h0 mo p X) (e : Q) (he : qpos e) :
    ∃ K, h0 ≤ K ∧ ∀ H, K ≤ H → ∀ d N, TMZ.AbsLe ratR ratO e
      (ratR.add (Ew G h hh (H + d) β N (full (H + d)) (X (H + d))) (ratR.neg (Ew G h hh H β N (full H) (X H)))) := by
  obtain ⟨r, er⟩ : ∃ r : Q, r = ratR.mul u (natR ratR b) := ⟨_, rfl⟩
  rw [← er] at hr1
  have hu0 := (sc 0).hu0
  have hy := (sc 0).hy
  have hr0 : ratO.le ratR.zero r := by rw [er]; exact ratO.mul_nonneg _ _ hu0 (Geom.natR_nn ratR ratO one_nn b)
  have κs0 : ratO.le ratR.zero κs := ratO.le_trans _ _ _ one_nn (ratO.le_trans _ _ _ (sc 0).hκ1 (hκs 0))
  obtain ⟨v, ev⟩ : ∃ v : Q, v = ratOF.inv (sub ratR ratR.one r) := ⟨_, rfl⟩
  have hv : ratR.mul (sub ratR ratR.one r) v = ratR.one := by rw [ev]; exact ratOF.mul_inv _ hr1.2
  have hv0 : ratO.le ratR.zero v := by rw [ev]; exact le0 (LibOF.nn_inv ratR ratPos ratOF _ hr1.1 hr1.2)
  have hB0 := Bs_nn Ds κs y s κs0 hy
  obtain ⟨k, hk⟩ := decay r (ratR.mul v (ratR.add (Bs Ds κs y s) (Bs Ds κs y s))) e hr0 hr1
    (ratO.mul_nonneg _ _ hv0 (TMZ.nn_add ratR ratO _ _ hB0 hB0)) he
  refine ⟨h0 + (mo + 2 * (k + 1) + 2), Nat.le_add_right _ _, fun H hH d N => ?_⟩
  have h0H : h0 ≤ H := Nat.le_trans (Nat.le_add_right _ _) hH
  have hKk : mo + 2 * (k + 1) + 1 < H := Nat.le_trans (Nat.le_add_left _ h0) hH
  have hr1' : ratO.le (ratR.mul u (natR ratR b)) ratR.one := by rw [← er]; exact hr1.1
  have c := box_comp G h hh hN H d β N (mf N) (κf N) u x y (sc N) mo (p H) (p (H + d)) (X H) (X (H + d)) (fam.ob H h0H)
    (fam.ob (H + d) (Nat.le_trans h0H (Nat.le_add_right _ _))) (fam.vars H h0H) (fam.same H d h0H) k hKk b s hb hs hr1'
  have bk := Bk_le Ds β N (mf N) (κf N) κs u x y (sc N) (hκs N) b s k
  rw [← er] at bk
  have c1 := GapWilsonZ.abs_of_bd _ _ c
  rw [← er] at c1
  generalize ratR.add (Ew G h hh (H + d) β N (full (H + d)) (X (H + d))) (ratR.neg (Ew G h hh H β N (full H) (X H))) = D at c1 ⊢
  generalize Bk Ds β N (κf N) u y b s k = B at bk c1
  have c2 := TMZ.abs_mono ratR ratO _ _ _ c1 (TMZ.nn_sub_of_le ratR ratO _ _ (ratO.add_le_add _ _ _ _ bk bk))
  have hpk := pw_nnG ratR ratO one_nn _ hr0 k
  have c3 := TMZ.abs_mul ratR ratO _ _ _ _ (LatRatio.abs_pos v v hv0 (ratO.le_refl v)) c2
    (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hB0 hpk) (ratO.mul_nonneg _ _ hB0 hpk))
  have eD : ratR.mul v (ratR.mul (ratR.add ratR.one (ratR.neg r)) D) = D := by
    have t : ratR.mul v (ratR.mul (ratR.add ratR.one (ratR.neg r)) D) = ratR.mul (ratR.mul (sub ratR ratR.one r) v) D := by
      unfold sub
      lib_ring
    rw [t, hv]
    lib_ring
  rw [eD] at c3
  refine TMZ.abs_mono ratR ratO _ e _ c3 (TMZ.nn_sub_of_le ratR ratO _ _ ?_)
  have eB : ratR.mul v (ratR.add (ratR.mul (Bs Ds κs y s) (pwR ratR r k)) (ratR.mul (Bs Ds κs y s) (pwR ratR r k))) =
      ratR.mul (ratR.mul v (ratR.add (Bs Ds κs y s) (Bs Ds κs y s))) (pwR ratR r k) := by
    generalize Bs Ds κs y s = t
    generalize pwR ratR r k = w
    lib_ring
  rw [eB]
  exact hk

/-- **the limit along the boxes, as an explicit sequence** -/
def Slim (β : Q) (h0 : Nat) (X : Nat → MP) : RS := fun N => Ew G h hh (h0 + N) β N (full (h0 + N)) (X (h0 + N))

/-- a lower bound of the partition functions, box by box -/
def ZPos (ms : Q) (H : Nat) : Prop := ∃ c τ, ratO.le ratR.zero c ∧ c ≠ ratR.zero ∧ ratPos.nn τ ∧ τ ≠ ratR.zero ∧
  ratO.le (ratR.add c τ) (pwR ratR ms (plaqL H).length)

include hh in
/-- **convergence of the Wilson expectations along the boxes** -/
theorem box_conv (hN : 0 < G.N) (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sc : ∀ N, SC β N (mf N) (κf N) u x y)
    (hκs : ∀ N, ratO.le (κf N) κs) (hms : ratO.le ratR.zero ms) (hmsN : ∀ N, ratO.le ms (mf N))
    {Ds : Nat} (b s : Nat) (hb : b = 4 * 24 + 2) (hs : s = Ds * (b * b) + 1)
    (hr1 : qpos (sub ratR ratR.one (ratR.mul u (natR ratR b)))) (h0 mo : Nat) (p : Nat → List Nat) (X : Nat → MP)
    (fam : Fam G h hh Ds h0 mo p X) (hL : ∀ H, h0 ≤ H → 0 < nLinks H) (hP : ∀ H, h0 ≤ H → ∃ P, (plaqL H).length = P + 1)
    (hZ : ∀ H, ZPos ms H) (e : Q) (he : qpos e) :
    ∃ K, ∀ H, K ≤ H → ∃ N0, ∀ N, N0 ≤ N → qclose e (latSeqG G h H β (X H) N) (Slim G h hh β h0 X N) := by
  have hd := LibCauchy.half_pos ratR ratPos ratOF he
  have ed := LibCauchy.half_add ratR ratPos ratOF he
  generalize LibCauchy.half ratR ratPos ratOF e = q at hd ed
  obtain ⟨K, hK0, hK⟩ := ew_close G h hh hN β mf κf κs u x y sc hκs b s hb hs hr1 h0 mo p X fam q hd
  refine ⟨K, fun H hH => ?_⟩
  have h0H := Nat.le_trans hK0 hH
  obtain ⟨P, hP'⟩ := hP H h0H
  obtain ⟨c, τ, hc, hc0, hτ, hτ0, hcτ⟩ := hZ H
  obtain ⟨N1, hN1⟩ := LatRatio.lat_Ew G h hh hN H (hL H h0H) P hP' β (nn0 (sc 0).hβ) mf ms (fun N => (sc N).hmε) hms hmsN
    c τ hc hc0 hτ hτ0 hcτ (X H) (fam.ob H h0H).bd q hd.1 hd.2
  refine ⟨N1 + H, fun N hNN => ?_⟩
  have a1 := hN1 N (Nat.le_trans (Nat.le_add_right _ _) hNN)
  have hle : H ≤ h0 + N := Nat.le_trans (Nat.le_trans (Nat.le_add_left H N1) hNN) (Nat.le_add_left N h0)
  obtain ⟨d, hdd⟩ := ZNGCauchy.le_dest hle
  have a2 := hK H hH d N
  rw [hdd] at a2
  apply close_of_abs
  have a3 := TMZ.abs_add ratR ratO _ _ _ _ a1 (GapWilsonZ.neg_swap _ _ _ a2)
  refine CombineGap.abs_eq ratR ratO _ _ _ _ ed ?_ a3
  show _ = ratR.add (latSeqG G h H β (X H) N) (ratR.neg (Ew G h hh (h0 + N) β N (full (h0 + N)) (X (h0 + N))))
  generalize latSeqG G h H β (X H) N = v1
  generalize Ew G h hh H β N (full H) (X H) = v2
  generalize Ew G h hh (h0 + N) β N (full (h0 + N)) (X (h0 + N)) = v3
  lib_ring

/-- **the limit sequence is Cauchy** -/
theorem s_cauchy (β : Q) (h0 : Nat) (X : Nat → MP) (S : RS)
    (hconv : ∀ e, qpos e → ∃ K, ∀ H, K ≤ H → ∃ N0, ∀ N, N0 ≤ N → qclose e (latSeqG G h H β (X H) N) (S N))
    (hlat : ∀ H, h0 ≤ H → RCauchy (latSeqG G h H β (X H))) : RCauchy S := by
  intro e he
  have hd := LibCauchy.half_pos ratR ratPos ratOF he
  have ed := LibCauchy.half_add ratR ratPos ratOF he
  generalize LibCauchy.half ratR ratPos ratOF e = d at hd ed
  have hq := LibCauchy.half_pos ratR ratPos ratOF hd
  have eq := LibCauchy.half_add ratR ratPos ratOF hd
  generalize LibCauchy.half ratR ratPos ratOF d = q at hq eq
  obtain ⟨K, hK⟩ := hconv q hq
  obtain ⟨N1, h1⟩ := hK (h0 + K) (Nat.le_add_left _ _)
  obtain ⟨N2, h2⟩ := hlat (h0 + K) (Nat.le_add_right _ _) d hd
  refine ⟨N1 + N2, fun m n hm hn => ?_⟩
  have a := LibCauchy.close_symm ratR ratPos (h1 m (Nat.le_trans (Nat.le_add_right _ _) hm))
  have c := h1 n (Nat.le_trans (Nat.le_add_right _ _) hn)
  have l := h2 m n (Nat.le_trans (Nat.le_add_left _ _) hm) (Nat.le_trans (Nat.le_add_left _ _) hn)
  have t' := LibCauchy.close_tri ratR ratPos (LibCauchy.close_tri ratR ratPos a l) c
  have ee : ratR.add (ratR.add q d) q = e := by
    rw [← ed, ← eq]
    lib_ring
  rw [ee] at t'
  exact t'

end

end BoxConv

#print axioms BoxConv.decay
#print axioms BoxConv.Bk_le
#print axioms BoxConv.ew_close
#print axioms BoxConv.box_conv
#print axioms BoxConv.s_cauchy
