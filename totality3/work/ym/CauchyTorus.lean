/-
  ym/CauchyTorus — T45C-g5 step g5-9c (iii): in one periodic box, adding any number of plaquettes outside the touch
  ball of radius Kk + 1 around the observable changes its normalised expectation by at most T with
  (1 − r) T ≤ κ C s r^Kk, r = u β, β = 98, C and s fixed numbers.  The weights are the truncated Wilson weights; the
  bound holds for every gauge group, every box size, every truncation order and every starting mask.  The support p of
  the observable is arbitrary, with at most Ds plaquettes touching it (one_deg, pair_deg: one or two plaquettes).
  The shells are those of ym/BallExit, the single step is VolTorus.vol_step_T, the sum is Lad5Cauchy.uniform_cauchy.
    glue          the constant of one step with the number of touching plaquettes replaced by its bound D
    one_deg, pair_deg   the degree hypothesis for one and for two plaquettes
    cauchy_T      **the Cauchy estimate in one periodic box**
  Lean 4 core only, no axioms.
-/
import ym.WSplit
import ym.VolTorus
import ym.BallExit
import ym.Lad5Cauchy
import ym.WilsonCauchy
import ym.TouchCount
import ym.GPerm

namespace CauchyTorus

open YMChain hiding Site sites up planes tsh
open LinkIntegral Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat
  Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing TorusIdx TorusSh TorusSites TorusDeg TorusFar WilsonMatch
  GapWilson

section gen
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the constant of one volume step -/
def Cst (hv0 K1 κ y : R) (D : Nat) : R :=
  K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) D)) (pwR K (K.add K.one y) D))

theorem Cst_nn (h1 : O.le K.zero K.one) (hv0 K1 κ y : R) (D : Nat) (hvn : O.le K.zero hv0) (hK1 : O.le K.zero K1)
    (hκ : O.le K.zero κ) (hy : O.le K.zero y) : O.le K.zero (Cst K hv0 K1 κ y D) := by
  have k2 := TMZ.nn_add K O _ _ hK1 hK1
  have yy := TMZ.nn_add K O _ _ h1 hy
  exact O.mul_nonneg _ _ hvn (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ k2 k2)
    (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ hκ hκ) h1 _)) (AreaLower.pw_nn K O _ yy h1 _))

theorem glue (h1 : O.le K.zero K.one) (hv0 K1 κ y u X : R) (hvn : O.le K.zero hv0) (hK1 : O.le K.zero K1)
    (hκ1 : O.le K.one κ) (hy : O.le K.zero y) (hu0 : O.le K.zero u) (sc D Rr : Nat) (hsc : sc ≤ D)
    (hX : O.le (K.neg (K.mul (K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
          (K.mul (pwR K (K.add K.one y) sc) (pwR K u Rr)))) κ)) X ∧
      O.le X (K.mul (K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
          (K.mul (pwR K (K.add K.one y) sc) (pwR K u Rr)))) κ)) :
    O.le (K.neg (K.mul (K.mul κ (Cst K hv0 K1 κ y D)) (pwR K u Rr))) X ∧
      O.le X (K.mul (K.mul κ (Cst K hv0 K1 κ y D)) (pwR K u Rr)) := by
  have κ0 := O.le_trans _ _ _ h1 hκ1
  have bl := WilsonCauchy.B_le K O h1 K1 κ y u hK1 hκ1 hy hu0 sc D Rr hsc
  have mb := O.mul_le_mul_right _ _ κ (O.mul_le_mul_right _ _ hv0 bl hvn |> fun z => by
    rw [K.mul_comm _ hv0, K.mul_comm _ hv0] at z; exact z) κ0
  have eq : K.mul (K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) D))
      (K.mul (pwR K (K.add K.one y) D) (pwR K u Rr)))) κ = K.mul (K.mul κ (Cst K hv0 K1 κ y D)) (pwR K u Rr) := by
    show _ = K.mul (K.mul κ (K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) D))
      (pwR K (K.add K.one y) D)))) (pwR K u Rr)
    generalize pwR K (K.mul κ κ) D = a
    generalize pwR K (K.add K.one y) D = b
    generalize pwR K u Rr = c
    lib_ring
  rw [eq] at mb
  exact ⟨O.le_trans _ _ _ (ChiBound.neg_le K O _ _ mb) hX.1, O.le_trans _ _ _ hX.2 mb⟩

end gen

/-- the support of one plaquette -/
theorem one_deg (H0 : Nat) (p : List Nat) (hp : memL p (PV H0)) :
    cnt ((PV H0).map (fun r => touch r p)) ≤ 4 * 24 + 4 * 24 := by
  have hdegT := deg_T H0 (nLinks H0)
  rw [← PV_eq] at hdegT
  exact Nat.le_trans (hdegT p hp) (Nat.le_add_right _ _)

/-- the support of two plaquettes -/
theorem pair_deg (H0 : Nat) (p q : List Nat) (hp : memL p (PV H0)) (hq : memL q (PV H0)) :
    cnt ((PV H0).map (fun r => touch r (GKS.zadd p q))) ≤ 4 * 24 + 4 * 24 := by
  have hdegT := deg_T H0 (nLinks H0)
  rw [← PV_eq] at hdegT
  rw [ZdDegree.cnt_map_eq _ _ (fun r => TouchCount.touch_zadd r p q)]
  exact Nat.le_trans (TouchCount.cnt_or _ _ _) (Nat.add_le_add (hdegT p hp) (hdegT q hq))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
set_option maxHeartbeats 2000000 in
/-- **the Cauchy estimate in one periodic box** -/
theorem cauchy_T (hN : 0 < G.N) (H0 : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat)
    (Ds : Nat) (p : List Nat) (hp : cnt ((PV H0).map (fun r => touch r p)) ≤ Ds) (hpL : p.length = nLinks H0)
    (Up : MP) (bp : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one Up)
    (hUp : depOn (p.map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev Up))
    (m κ u x y : Q)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (hmne : m ≠ ratR.zero) (hm1 : ratO.le m ratR.one)
    (hκ1 : ratO.le ratR.one κ) (hκm : ratR.mul κ m = ratR.one)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (pwR ratR (ratR.mul κ κ) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (n : Nat) (yv : Nat → Nat) (Ms : Nat → List Bool) (hM0 : (Ms 0).length = (PV H0).length)
    (hMs : ∀ i, Ms (i + 1) = Seeds.upd (Ms i) (yv i) true)
    (hyM : ∀ i, i < n → nthB (Ms i) (yv i) = false)
    (hyl : ∀ i, i < n → yv i < (PV H0).length) (hnd : InjCount.nodupL ((ShellSum.rng n).map yv))
    (Kk : Nat) (hout : ∀ i, i < n → nthB (ball (fun r => touch r p) (PV H0) (Kk + 1)) (yv i) = false)
    (b s : Nat) (hb : b = 4 * 24 + 2) (hs : s = Ds * (b * b) + 1)
    (hr1 : ratO.le (ratR.mul u (natR ratR b)) ratR.one) :
    let HW := HaarGenE.haarGen G h hh (nLinks H0)
    let w : Nat → HW.A := wC ratR ratO HW
      (fun i => PowCertE.sumC ratR ratO HW (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1)) ratR.one
    let a : Nat → Q := fun i => OField.E ratR ratO WilsonZdE.ratF (ZxE ratR ratO HW w (Ms i) Up)
      (ZxE ratR ratO HW w (Ms i) (HW.const ratR.one))
    let K1 := ratR.add ratR.one (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
    let C := Cst ratR WSplit.hq K1 κ y (Ds + 4 * 24)
    let r := ratR.mul u (natR ratR b)
    let T := ratR.mul (ratR.mul (ratR.mul κ C) (natR ratR s)) (Geom.tail ratR r Kk ((PV H0).length + Kk + 1))
    ratO.le (ratR.neg T) (ratR.add (a n) (ratR.neg (a 0))) ∧ ratO.le (ratR.add (a n) (ratR.neg (a 0))) T ∧
      ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg r)) T)
        (ratR.mul (ratR.mul (ratR.mul κ C) (natR ratR s)) (pwR ratR r Kk)) := by
  intro HW w a K1 C r T
  have hdegT := deg_T H0 (nLinks H0)
  rw [← PV_eq] at hdegT
  have κ0 := ratO.le_trans _ _ _ one_nn hκ1
  have hε := TruncGap.sumA_nn ratR ratO (ProdBridgeE.aT ratR ExpRat.cfQ β) (aT_nn β hβ) (N + 1)
  have hK1 : ratO.le ratR.zero K1 := TMZ.nn_add ratR ratO _ _ one_nn hε
  have hq0 : ratO.le ratR.zero WSplit.hq :=
    PlaqW.inv_nn _ (TMZ.nn_add ratR ratO _ _ one_nn one_nn) HaarGenE.two_ne'
  have C0 : ratO.le ratR.zero C := Cst_nn ratR ratO one_nn _ _ _ _ _ hq0 hK1 κ0 hy
  have hlen : ∀ i, (Ms i).length = (PV H0).length := fun i => by
    induction i with
    | zero => exact hM0
    | succ i ih => rw [hMs i, Seeds.len_upd]; exact ih
  let σ : List Nat → Bool := fun r => touch r p
  have hcnt : ∀ j, ShellSum.ccount (BallExit.shR σ (PV H0) Kk) j ((ShellSum.rng n).map yv) ≤ s * b ^ j := by
    intro j
    rw [hs, hb]
    exact BallExit.sh_count σ (PV H0) (4 * 24) Ds hdegT hp Kk _ hnd (fun z hz => by
      obtain ⟨k, hk, e⟩ := HaarFin.memL_map' yv z (ShellSum.rng n) hz
      rw [e]
      exact hyl k (ShellSum.mem_rng n k hk)) j
  refine Lad5Cauchy.uniform_cauchy ratR ratO one_nn a yv n κ C u κ0 C0 hu0 (BallExit.shR σ (PV H0) Kk) Kk
    ((PV H0).length + Kk + 1) s b ?_ (fun i hi => ⟨BallExit.sh_ge σ (PV H0) Kk (yv i) (hout i hi),
      BallExit.sh_lt σ (PV H0) Kk (yv i)⟩) hcnt hr1
  intro i hi
  have hpq : disjN p (nthL (PV H0) (yv i)) := by
    refine disj_of_touch _ _ ?_
    rw [LinePath.touch_symm]
    exact (BallExit.out_step σ (PV H0) Kk (yv i) (hyl i hi) (hout i hi)).1
  have vs := VolTorus.vol_step_T G h hh hN H0 β hβ N p hpL (yv i) (hyl i hi) hpq Up bp hUp m κ u x y
    (BallExit.shR σ (PV H0) Kk (yv i)) hmε hm hmne hm1 hκ1 hκm hu0 hu1 hx hy hsmall hxy
    (BallExit.sh_far σ (PV H0) Kk (yv i) (hyl i hi) (hout i hi)) (Ms i) (hlen i) (hyM i hi)
  have hsc : cnt ((PV H0).map (fun r => touch r (GKS.zadd p (nthL (PV H0) (yv i))))) ≤ Ds + 4 * 24 := by
    rw [ZdDegree.cnt_map_eq _ _ (fun r => TouchCount.touch_zadd r p (nthL (PV H0) (yv i)))]
    exact Nat.le_trans (TouchCount.cnt_or _ _ _) (Nat.add_le_add hp (hdegT _ (GPerm.memL_nthL _ _ (hyl i hi))))
  have key : ∀ M' : List Bool, M' = Seeds.upd (Ms i) (yv i) true →
      ratO.le (ratR.neg (ratR.mul (ratR.mul κ C) (pwR ratR u (BallExit.shR σ (PV H0) Kk (yv i)))))
        (ratR.add (OField.E ratR ratO WilsonZdE.ratF (ZxE ratR ratO HW w M' Up) (ZxE ratR ratO HW w M' (HW.const ratR.one)))
          (ratR.neg (a i))) ∧
      ratO.le (ratR.add (OField.E ratR ratO WilsonZdE.ratF (ZxE ratR ratO HW w M' Up) (ZxE ratR ratO HW w M' (HW.const ratR.one)))
          (ratR.neg (a i))) (ratR.mul (ratR.mul κ C) (pwR ratR u (BallExit.shR σ (PV H0) Kk (yv i)))) := fun M' e => by
    rw [e]
    exact glue ratR ratO one_nn WSplit.hq K1 κ y u _ hq0 hK1 hκ1 hy hu0 _ _ _ hsc vs
  exact key (Ms (i + 1)) (hMs i)

end

end CauchyTorus

#print axioms CauchyTorus.glue
#print axioms CauchyTorus.one_deg
#print axioms CauchyTorus.pair_deg
#print axioms CauchyTorus.cauchy_T
