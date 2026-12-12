/-
  ym/ClusterZdE — T45C-g4: exponential clustering on Z^d, uniform in the volume, for every gauge group with a Haar
  integral given on codes (ym/HaarE), and its passage to the infinite-volume limit.
    cluster_ZdE   for every volume M:  |⟨U_pU_q⟩_M − ⟨U_p⟩_M ⟨U_q⟩_M| ≤ C u^R,
                  C = h (2K₁)² (κ²)^{16d} (1+y)^{16d}  (GapZdE.gap_ZdE + OField.cov_bound + WilsonCauchy.B_le)
    limit_ZdE     the same bound for any limit of the covariances along volumes M_n (GapLimit.gap_limit)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GapZdE
import ym.GapVolE
import ym.WilsonCauchy
import ym.GapLimit

namespace ClusterZdE

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarE HaarPolyE ProdSOSE AreaE DupHE DupAlgHE GapG GapHE InjCount ZdLinks ZdDegree ZdDist
  OField

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L) (F : OF K O)

/-- **clustering on Z^d uniform in the volume, every gauge group** -/
theorem cluster_ZdE (DH : DupHaarE K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (hv0 : R) (hh : K.add hv0 hv0 = K.one) (hvn : O.le K.zero hv0)
    (d : Nat) (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (f : Nat → H.A) (Up Uq : H.A) (c0 m κ ε K1 u x y : R) (Rr : Nat)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (H.ev (f i))) (hUp : depOn ((vec LL p0).map nzb) (H.ev Up))
    (hUq : depOn ((vec LL q0).map nzb) (H.ev Uq))
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hmne : m ≠ K.zero) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i, H.Cert (H.add (H.add (H.const c0) (f i)) (H.neg (H.const m))))
    (he : O.le K.zero ε) (hf1 : ∀ i, H.Cert (H.add (H.const ε) (H.neg (f i))))
    (hf2 : ∀ i, H.Cert (H.add (H.const ε) (f i)))
    (hK1 : O.le K.zero K1)
    (hUp1 : H.Cert (H.add (H.const K1) (H.neg Up))) (hUp2 : H.Cert (H.add (H.const K1) Up))
    (hUq1 : H.Cert (H.add (H.const K1) (H.neg Uq))) (hUq2 : H.Cert (H.add (H.const K1) Uq))
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hsmall : O.le (K.mul (K.add (K.add ε ε) (K.mul ε ε)) (pwR K (K.mul κ κ) (4 * (2 * d) + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) (4 * (2 * d)))) y)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length) :
    let w : Nat → H.A := wC K O H f c0
    let Z := ZxE K O H w M (H.const K.one)
    let c := K.add (E K O F (ZxE K O H w M (H.mul Up Uq)) Z) (K.neg (K.mul (E K O F (ZxE K O H w M Up) Z) (E K O F (ZxE K O H w M Uq) Z)))
    let C := K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one y) (4 * (2 * d) + 4 * (2 * d))))
    O.le (K.neg (K.mul C (pwR K u Rr))) c ∧ O.le c (K.mul C (pwR K u Rr)) := by
  intro w Z c C
  have g := GapZdE.gap_ZdE K O H DH h1 h10 d LL hLL hL Pn hnd hv p0 q0 hpq f Up Uq c0 m κ ε K1 u x y Rr
    hfd hUp hUq hc0 hc1 hm hm1 hκ1 hκm hw he hf1 hf2 hK1 hUp1 hUp2 hUq1 hUq2 hu0 hu1 hx hy hsmall hxy hdist M hM
  have zp := GapVolE.z_pos K O H h1 h10 w m hm hmne hw M
  have cb := cov_bound K O F _ _ _ _ _ zp.1 zp.2 h10 g
  have hb := GapVolE.half_bnd K O hv0 _ _ hh hvn cb
  have bl := WilsonCauchy.B_le K O h1 K1 κ y u hK1 hκ1 hy hu0 _ _ Rr
    (TouchCount.sc_le d LL hLL Pn hnd hv p0 q0)
  have mb := O.mul_le_mul_right _ _ hv0 bl hvn
  rw [K.mul_comm _ hv0, K.mul_comm _ hv0] at mb
  have eq : K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (K.mul (pwR K (K.add K.one y) (4 * (2 * d) + 4 * (2 * d))) (pwR K u Rr))) = K.mul C (pwR K u Rr) := by
    show _ = K.mul (K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one y) (4 * (2 * d) + 4 * (2 * d))))) (pwR K u Rr)
    lib_ring
  rw [eq] at mb
  exact ⟨O.le_trans _ _ _ (ChiBound.neg_le K O _ _ mb) hb.1, O.le_trans _ _ _ hb.2 mb⟩

/-- **clustering in the infinite-volume limit, every gauge group**: if the covariances along volumes M_n come
  ε-near covInf for every ε > 0, covInf obeys the same bound. -/
theorem limit_ZdE [DecidableEq R] (DH : DupHaarE K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (hv0 : R) (hh : K.add hv0 hv0 = K.one) (hvn : O.le K.zero hv0) (hne : hv0 ≠ K.zero)
    (d : Nat) (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (f : Nat → H.A) (Up Uq : H.A) (c0 m κ ε K1 u x y : R) (Rr : Nat)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (H.ev (f i))) (hUp : depOn ((vec LL p0).map nzb) (H.ev Up))
    (hUq : depOn ((vec LL q0).map nzb) (H.ev Uq))
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hmne : m ≠ K.zero) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i, H.Cert (H.add (H.add (H.const c0) (f i)) (H.neg (H.const m))))
    (he : O.le K.zero ε) (hf1 : ∀ i, H.Cert (H.add (H.const ε) (H.neg (f i))))
    (hf2 : ∀ i, H.Cert (H.add (H.const ε) (f i)))
    (hK1 : O.le K.zero K1)
    (hUp1 : H.Cert (H.add (H.const K1) (H.neg Up))) (hUp2 : H.Cert (H.add (H.const K1) Up))
    (hUq1 : H.Cert (H.add (H.const K1) (H.neg Uq))) (hUq2 : H.Cert (H.add (H.const K1) Uq))
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hsmall : O.le (K.mul (K.add (K.add ε ε) (K.mul ε ε)) (pwR K (K.mul κ κ) (4 * (2 * d) + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) (4 * (2 * d)))) y)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (Ms : Nat → List Bool) (hM : ∀ n, (Ms n).length = Pn.length) (covInf : R)
    (hlim : ∀ δ, SymLimit.Pos K O δ → ∃ n, SymLimit.Near K O
      (K.add (E K O F (ZxE K O H (wC K O H f c0) (Ms n) (H.mul Up Uq)) (ZxE K O H (wC K O H f c0) (Ms n) (H.const K.one)))
        (K.neg (K.mul (E K O F (ZxE K O H (wC K O H f c0) (Ms n) Up) (ZxE K O H (wC K O H f c0) (Ms n) (H.const K.one)))
          (E K O F (ZxE K O H (wC K O H f c0) (Ms n) Uq) (ZxE K O H (wC K O H f c0) (Ms n) (H.const K.one)))))) covInf δ) :
    let C := K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one y) (4 * (2 * d) + 4 * (2 * d))))
    O.le (K.neg (K.mul C (pwR K u Rr))) covInf ∧ O.le covInf (K.mul C (pwR K u Rr)) := by
  intro C
  exact GapLimit.gap_limit K O hv0 hh hvn hne _ covInf C u Rr
    (fun n => cluster_ZdE K O H F DH h1 h10 hv0 hh hvn d LL hLL hL Pn hnd hv p0 q0 hpq f Up Uq c0 m κ ε K1 u x y Rr
      hfd hUp hUq hc0 hc1 hm hmne hm1 hκ1 hκm hw he hf1 hf2 hK1 hUp1 hUp2 hUq1 hUq2 hu0 hu1 hx hy hsmall hxy hdist
      (Ms n) (hM n)) hlim

end ClusterZdE

#print axioms ClusterZdE.cluster_ZdE
#print axioms ClusterZdE.limit_ZdE
