/-
  ym/WilsonZdE — T45C-g6 step 2: strong-coupling clustering on Z^d, uniform in the volume, for the truncated Wilson
  weights 1 + Σ_{k<n} a_k w_p^k of every gauge group G of T45C (Haar integral h, HaarOK G h), in the polynomial model
  haarGen over a duplicate-free link list LL.  The plaquette variable of p = (x, μ, ν) is
      w_p = Re tr(U_{l1} U_{l2} U_{l3}^* U_{l4}^*) / N   (links of ym/ZdPlaq at their positions in LL).
    ratF           the rationals as an ordered field (inverse invQ)
    getP_mem       a listed plaquette is in the list
    wqZ, wpZ       the plaquette variable of p, and of the i-th plaquette (0 beyond the list)
    bd_wqZ, bd_wpZ certified |w_p| ≤ 1 (PlaqW.cert_w)
    dep_wpZ        the weights depend only on their plaquette's links (hfd); dep_obsZ the same for observables
    cluster_wilsonZd   |⟨w_p w_q⟩_M − ⟨w_p⟩_M ⟨w_q⟩_M| ≤ C u^R for every volume M (TruncZdE.cluster_truncZd)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.TruncZdE
import ym.ZdPlaq
import ym.GapWilson

namespace WilsonZdE

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat
  Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing

/-- the rationals as an ordered field -/
def ratF : OField.OF ratR ratO where
  inv := invQ
  mul_inv := fun a h => mul_invQ a h
  inv_pos := fun a h0 h => PlaqW.inv_nn a h0 h

theorem getP_mem : ∀ (Pn : List ZdLinks.Pq) (i : Nat), i < Pn.length → memL (ZdDist.getP Pn i) Pn
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => Or.inl rfl
  | _ :: Pn, i + 1, h => Or.inr (getP_mem Pn i (Nat.lt_of_succ_lt_succ h))

/-- all four links of p are in LL -/
def LinksIn (LL : List ZdLinks.Lk) (p : ZdLinks.Pq) : Prop :=
  memL (ZdPlaq.lk1 p) LL ∧ memL (ZdPlaq.lk2 p) LL ∧ memL (ZdPlaq.lk3 p) LL ∧ memL (ZdPlaq.lk4 p) LL

/-- w_p = Re tr U_p / N -/
def wqZ (N : Nat) (LL : List ZdLinks.Lk) (p : ZdLinks.Pq) : MP :=
  PlaqW.wM N (ZdPlaq.idxL LL (ZdPlaq.lk1 p)) (ZdPlaq.idxL LL (ZdPlaq.lk2 p)) (ZdPlaq.idxL LL (ZdPlaq.lk3 p))
    (ZdPlaq.idxL LL (ZdPlaq.lk4 p))

/-- the plaquette variables indexed by the position in Pn (0 beyond) -/
def wpZ (N : Nat) (LL : List ZdLinks.Lk) (Pn : List ZdLinks.Pq) (i : Nat) : MP :=
  cond (Nat.blt i Pn.length) (wqZ N LL (ZdDist.getP Pn i)) (mpC ratR.zero)

theorem wpZ_lt (N : Nat) (LL : List ZdLinks.Lk) (Pn : List ZdLinks.Pq) (i : Nat) (hi : i < Pn.length) :
    wpZ N LL Pn i = wqZ N LL (ZdDist.getP Pn i) := by
  unfold wpZ
  rw [show Nat.blt i Pn.length = true from Nat.ble_eq_true_of_le hi]
  rfl

/-- a link of LL lying in p is marked in (vec LL p).map nzb -/
theorem obs_mask (LL : List ZdLinks.Lk) (p : ZdLinks.Pq) (l : ZdLinks.Lk) (hl : memL l LL)
    (hin : ZdLinks.linkIn l p = true) : nthB ((ZdDegree.vec LL p).map nzb) (ZdPlaq.idxL LL l) = true := by
  rw [ZdPlaq.nthB_mapN, ZdDegree.nthN_vec, ZdPlaq.getO_idx LL l hl]
  exact hin

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem bd_wqZ (hN : 0 < G.N) (LL : List ZdLinks.Lk) (p : ZdLinks.Pq) (hp : LinksIn LL p) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh LL.length) ratR.one (wqZ G.N LL p) :=
  PlaqW.cert_w G h hh LL.length _ _ _ _ hN (ZdPlaq.idx_lt LL _ hp.1) (ZdPlaq.idx_lt LL _ hp.2.1)
    (ZdPlaq.idx_lt LL _ hp.2.2.1) (ZdPlaq.idx_lt LL _ hp.2.2.2)

include hh in
theorem bd_wpZ (hN : 0 < G.N) (LL : List ZdLinks.Lk) (Pn : List ZdLinks.Pq) (hP : ∀ p, memL p Pn → LinksIn LL p)
    (i : Nat) : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh LL.length) ratR.one (wpZ G.N LL Pn i) := by
  cases e : Nat.blt i Pn.length with
  | true =>
    have hi : i < Pn.length := Nat.le_of_ble_eq_true e
    rw [wpZ_lt G.N LL Pn i hi]
    exact bd_wqZ G h hh hN LL _ (hP _ (getP_mem Pn i hi))
  | false =>
    show BoundE.Bd _ _ _ _ (cond (Nat.blt i Pn.length) _ _)
    rw [e]
    exact GapWilson.bd_zero G h hh _

include hh in
/-- **the truncated weights depend only on their plaquette's links** -/
theorem dep_wpZ (LL : List ZdLinks.Lk) (Pn : List ZdLinks.Pq) (hP : ∀ p, memL p Pn → LinksIn LL p)
    (a : Nat → Q) (n : Nat) (i : Nat) :
    depOn (spP LL.length (Pn.map (ZdDegree.vec LL)) i)
      ((HaarGenE.haarGen G h hh LL.length).ev (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh LL.length) a (wpZ G.N LL Pn i) n)) := by
  apply BlockDep.dep_blocks G.N
  apply GapWilson.vi_sumC G h hh
  cases e : Nat.blt i Pn.length with
  | true =>
    have hi : i < Pn.length := Nat.le_of_ble_eq_true e
    have hl := hP _ (getP_mem Pn i hi)
    rw [wpZ_lt G.N LL Pn i hi]
    exact BlockDep.vi_wM G.N _ _ _ _ _
      (ZdPlaq.mask_link LL _ rfl Pn i hi _ hl.1 (ZdPlaq.lk1_in _))
      (ZdPlaq.mask_link LL _ rfl Pn i hi _ hl.2.1 (ZdPlaq.lk2_in _))
      (ZdPlaq.mask_link LL _ rfl Pn i hi _ hl.2.2.1 (ZdPlaq.lk3_in _))
      (ZdPlaq.mask_link LL _ rfl Pn i hi _ hl.2.2.2 (ZdPlaq.lk4_in _))
  | false =>
    show BlockDep.VarsIn _ _ (cond (Nat.blt i Pn.length) _ _)
    rw [e]
    exact BlockDep.vi_C _ _ _

include hh in
theorem dep_obsZ (LL : List ZdLinks.Lk) (p : ZdLinks.Pq) (hp : LinksIn LL p) :
    depOn ((ZdDegree.vec LL p).map nzb) ((HaarGenE.haarGen G h hh LL.length).ev (wqZ G.N LL p)) := by
  apply BlockDep.dep_blocks G.N
  exact BlockDep.vi_wM G.N _ _ _ _ _ (obs_mask LL p _ hp.1 (ZdPlaq.lk1_in p)) (obs_mask LL p _ hp.2.1 (ZdPlaq.lk2_in p))
    (obs_mask LL p _ hp.2.2.1 (ZdPlaq.lk3_in p)) (obs_mask LL p _ hp.2.2.2 (ZdPlaq.lk4_in p))

/-- **strong-coupling clustering on Z^d, uniform in the volume, for the truncated Wilson weights of every gauge group** -/
theorem cluster_wilsonZd (hN : 0 < G.N) (hv0 : Q) (hhv : ratR.add hv0 hv0 = ratR.one) (hvn : ratO.le ratR.zero hv0)
    (d : Nat) (LL : List ZdLinks.Lk) (hLL : InjCount.nodupL LL) (Pn : List ZdLinks.Pq) (hnd : InjCount.nodupL Pn)
    (hv : ∀ p, memL p Pn → ZdLinks.valid d p) (hP : ∀ p, memL p Pn → LinksIn LL p) (p0 q0 : ZdLinks.Pq)
    (hp0 : LinksIn LL p0) (hq0 : LinksIn LL q0)
    (hpq : disjN (ZdDegree.vec LL p0) (ZdDegree.vec LL q0))
    (a : Nat → Q) (n : Nat) (m κ u x y : Q) (Rr : Nat)
    (ha : ∀ k, ratO.le ratR.zero (a k)) (hmε : ratR.add m (PowCertE.sumA ratR a n) = ratR.one)
    (hm : ratO.le ratR.zero m) (hmne : m ≠ ratR.zero) (hm1 : ratO.le m ratR.one)
    (hκ1 : ratO.le ratR.one κ) (hκm : ratR.mul κ m = ratR.one)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR a n) (PowCertE.sumA ratR a n))
      (ratR.mul (PowCertE.sumA ratR a n) (PowCertE.sumA ratR a n))) (LinkIntegral.pwR ratR (ratR.mul κ κ) (4 * (2 * d) + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * (2 * d)))) y)
    (hdist : ¬ ZdDist.dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length) :
    let HW := HaarGenE.haarGen G h hh LL.length
    let w : Nat → HW.A := wC ratR ratO HW (fun i => PowCertE.sumC ratR ratO HW a (wpZ G.N LL Pn i) n) ratR.one
    let Up := wqZ G.N LL p0
    let Uq := wqZ G.N LL q0
    let Z := ZxE ratR ratO HW w M (HW.const ratR.one)
    let c := ratR.add (OField.E ratR ratO ratF (ZxE ratR ratO HW w M (HW.mul Up Uq)) Z)
      (ratR.neg (ratR.mul (OField.E ratR ratO ratF (ZxE ratR ratO HW w M Up) Z) (OField.E ratR ratO ratF (ZxE ratR ratO HW w M Uq) Z)))
    let C := ratR.mul hv0 (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
      (LinkIntegral.pwR ratR (ratR.mul κ κ) (4 * (2 * d) + 4 * (2 * d)))) (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * (2 * d) + 4 * (2 * d))))
    ratO.le (ratR.neg (ratR.mul C (LinkIntegral.pwR ratR u Rr))) c ∧ ratO.le c (ratR.mul C (LinkIntegral.pwR ratR u Rr)) := by
  intro HW w Up Uq Z c C
  have bp := bd_wqZ G h hh hN LL p0 hp0
  have bq := bd_wqZ G h hh hN LL q0 hq0
  exact TruncZdE.cluster_truncZd ratR ratO HW ratF (DupGenM.dupGen G h hh LL.length) one_nn ExpRat.one_ne
    hv0 hhv hvn d LL hLL rfl Pn hnd hv p0 q0 hpq (wpZ G.N LL Pn) a n Up Uq m κ ratR.one u x y Rr
    (dep_wpZ G h hh LL Pn hP a n) (dep_obsZ G h hh LL p0 hp0) (dep_obsZ G h hh LL q0 hq0)
    (fun i => (bd_wpZ G h hh hN LL Pn hP i).1) (fun i => (bd_wpZ G h hh hN LL Pn hP i).2)
    ha hmε hm hmne hm1 hκ1 hκm one_nn bp.1 bp.2 bq.1 bq.2 hu0 hu1 hx hy hsmall hxy hdist M hM

end

end WilsonZdE

#print axioms WilsonZdE.getP_mem
#print axioms WilsonZdE.wpZ_lt
#print axioms WilsonZdE.obs_mask
#print axioms WilsonZdE.bd_wqZ
#print axioms WilsonZdE.bd_wpZ
#print axioms WilsonZdE.dep_wpZ
#print axioms WilsonZdE.dep_obsZ
#print axioms WilsonZdE.cluster_wilsonZd
