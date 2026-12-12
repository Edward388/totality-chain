/-
  ym/TruncZdE — T45C-g6 step 1: clustering on Z^d uniform in the volume and in the infinite-volume limit, and the
  uniform Cauchy estimate, for the truncated exponential plaquette weights 1 + Σ_{k<n} a_k w_p^k of every gauge group
  with a Haar integral on codes (certified |w_p| ≤ 1, a_k ≥ 0, c0 = 1, ε = Σ a_k, m = 1 − ε; as in ym/TruncGap).
    w_lowT, w_bndT   certified w ≥ m and |1 + f| ≤ 1 + ε
    cluster_truncZd  ClusterZdE.cluster_ZdE for these weights
    cauchy_truncZd   CauchyZdE.cauchy_ZdE for these weights
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.ClusterZdE
import ym.CauchyZdE
import ym.TruncGap

namespace TruncZdE

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarE HaarPolyE ProdSOSE AreaE DupHE DupAlgHE GapG GapHE InjCount ZdLinks ZdDegree ZdDist
  OField

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L) (F : OF K O)

theorem w_lowT (h1 : O.le K.zero K.one) (wp : Nat → H.A) (a : Nat → R) (n : Nat) (m : R)
    (hwm : ∀ i, H.Cert (H.add (H.const K.one) (H.neg (wp i)))) (hwp : ∀ i, H.Cert (H.add (H.const K.one) (wp i)))
    (ha : ∀ k, O.le K.zero (a k)) (hmε : K.add m (PowCertE.sumA K a n) = K.one) (i : Nat) :
    H.Cert (H.add (H.add (H.const K.one) (PowCertE.sumC K O H a (wp i) n)) (H.neg (H.const m))) :=
  H.cert_ext _ _ (fun c => by
    ev_norm
    generalize H.ev (PowCertE.sumC K O H a (wp i) n) c = z
    rw [← hmε]
    lib_ring) (PowCertE.cert_sumC K O H h1 (wp i) (hwm i) (hwp i) a ha n).2

theorem w_bndT (h1 : O.le K.zero K.one) (wp : Nat → H.A) (a : Nat → R) (n : Nat)
    (hwm : ∀ i, H.Cert (H.add (H.const K.one) (H.neg (wp i)))) (hwp : ∀ i, H.Cert (H.add (H.const K.one) (wp i)))
    (ha : ∀ k, O.le K.zero (a k)) (i : Nat) :
    H.Cert (H.add (H.const (K.add K.one (PowCertE.sumA K a n)))
        (H.neg (wC K O H (fun j => PowCertE.sumC K O H a (wp j) n) K.one i))) ∧
      H.Cert (H.add (H.const (K.add K.one (PowCertE.sumA K a n)))
        (wC K O H (fun j => PowCertE.sumC K O H a (wp j) n) K.one i)) := by
  have hc := PowCertE.cert_sumC K O H h1 (wp i) (hwm i) (hwp i) a ha n
  have h2 : O.le K.zero (K.add K.one K.one) := by
    have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  constructor
  · refine H.cert_ext _ _ (fun c => ?_) hc.1
    show H.ev (H.add (H.const (PowCertE.sumA K a n)) (H.neg (PowCertE.sumC K O H a (wp i) n))) c =
      H.ev (H.add (H.const (K.add K.one (PowCertE.sumA K a n)))
        (H.neg (H.add (H.const K.one) (PowCertE.sumC K O H a (wp i) n)))) c
    ev_norm
    generalize H.ev (PowCertE.sumC K O H a (wp i) n) c = z
    lib_ring
  · refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ hc.2 (H.cert_const _ h2))
    show H.ev (H.add (H.add (H.const (PowCertE.sumA K a n)) (PowCertE.sumC K O H a (wp i) n)) (H.const (K.add K.one K.one))) c =
      H.ev (H.add (H.const (K.add K.one (PowCertE.sumA K a n))) (H.add (H.const K.one) (PowCertE.sumC K O H a (wp i) n))) c
    ev_norm
    generalize H.ev (PowCertE.sumC K O H a (wp i) n) c = z
    lib_ring

/-- **clustering on Z^d uniform in the volume for truncated exponential weights, every gauge group** -/
theorem cluster_truncZd (DH : DupHaarE K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (hv0 : R) (hh : K.add hv0 hv0 = K.one) (hvn : O.le K.zero hv0)
    (d : Nat) (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (wp : Nat → H.A) (a : Nat → R) (n : Nat) (Up Uq : H.A) (m κ K1 u x y : R) (Rr : Nat)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (H.ev (PowCertE.sumC K O H a (wp i) n)))
    (hUp : depOn ((vec LL p0).map nzb) (H.ev Up)) (hUq : depOn ((vec LL q0).map nzb) (H.ev Uq))
    (hwm : ∀ i, H.Cert (H.add (H.const K.one) (H.neg (wp i)))) (hwp : ∀ i, H.Cert (H.add (H.const K.one) (wp i)))
    (ha : ∀ k, O.le K.zero (a k)) (hmε : K.add m (PowCertE.sumA K a n) = K.one)
    (hm : O.le K.zero m) (hmne : m ≠ K.zero) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hK1 : O.le K.zero K1)
    (hUp1 : H.Cert (H.add (H.const K1) (H.neg Up))) (hUp2 : H.Cert (H.add (H.const K1) Up))
    (hUq1 : H.Cert (H.add (H.const K1) (H.neg Uq))) (hUq2 : H.Cert (H.add (H.const K1) Uq))
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hsmall : O.le (K.mul (K.add (K.add (PowCertE.sumA K a n) (PowCertE.sumA K a n)) (K.mul (PowCertE.sumA K a n) (PowCertE.sumA K a n)))
      (pwR K (K.mul κ κ) (4 * (2 * d) + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) (4 * (2 * d)))) y)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length) :
    let w : Nat → H.A := wC K O H (fun i => PowCertE.sumC K O H a (wp i) n) K.one
    let Z := ZxE K O H w M (H.const K.one)
    let c := K.add (E K O F (ZxE K O H w M (H.mul Up Uq)) Z) (K.neg (K.mul (E K O F (ZxE K O H w M Up) Z) (E K O F (ZxE K O H w M Uq) Z)))
    let C := K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one y) (4 * (2 * d) + 4 * (2 * d))))
    O.le (K.neg (K.mul C (pwR K u Rr))) c ∧ O.le c (K.mul C (pwR K u Rr)) :=
  ClusterZdE.cluster_ZdE K O H F DH h1 h10 hv0 hh hvn d LL hLL hL Pn hnd hv p0 q0 hpq
    (fun i => PowCertE.sumC K O H a (wp i) n) Up Uq K.one m κ (PowCertE.sumA K a n) K1 u x y Rr hfd hUp hUq
    h1 (O.le_refl _) hm hmne hm1 hκ1 hκm (w_lowT K O H h1 wp a n m hwm hwp ha hmε) (TruncGap.sumA_nn K O a ha n)
    (fun i => (PowCertE.cert_sumC K O H h1 (wp i) (hwm i) (hwp i) a ha n).1)
    (fun i => (PowCertE.cert_sumC K O H h1 (wp i) (hwm i) (hwp i) a ha n).2)
    hK1 hUp1 hUp2 hUq1 hUq2 hu0 hu1 hx hy hsmall hxy hdist M hM

/-- **uniform infinite-volume Cauchy estimate on Z^d for truncated exponential weights, every gauge group**
  (K₁ = 1 + Σ a_k bounds both the observable and the weights) -/
theorem cauchy_truncZd (DH : DupHaarE K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (hv0 : R) (hh : K.add hv0 hv0 = K.one) (hvn : O.le K.zero hv0)
    (d : Nat) (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 : Pq)
    (wp : Nat → H.A) (a : Nat → R) (nT : Nat) (Ob : H.A) (m κ u x y : R)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (H.ev (PowCertE.sumC K O H a (wp i) nT)))
    (hUp : depOn ((vec LL p0).map nzb) (H.ev Ob))
    (hwm : ∀ i, H.Cert (H.add (H.const K.one) (H.neg (wp i)))) (hwp : ∀ i, H.Cert (H.add (H.const K.one) (wp i)))
    (ha : ∀ k, O.le K.zero (a k)) (hmε : K.add m (PowCertE.sumA K a nT) = K.one)
    (hm : O.le K.zero m) (hmne : m ≠ K.zero) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hUp1 : H.Cert (H.add (H.const (K.add K.one (PowCertE.sumA K a nT))) (H.neg Ob)))
    (hUp2 : H.Cert (H.add (H.const (K.add K.one (PowCertE.sumA K a nT))) Ob))
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hsmall : O.le (K.mul (K.add (K.add (PowCertE.sumA K a nT) (PowCertE.sumA K a nT)) (K.mul (PowCertE.sumA K a nT) (PowCertE.sumA K a nT)))
      (pwR K (K.mul κ κ) (4 * (2 * d) + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) (4 * (2 * d)))) y)
    (n : Nat) (yv : Nat → Nat) (q : Nat → Pq) (sh : Nat → Nat) (Ms : Nat → List Bool)
    (hMs : ∀ i, Ms (i + 1) = upd (Ms i) (yv i) true)
    (hlen : ∀ i, i < n → (Ms i).length = Pn.length) (hyl : ∀ i, i < n → yv i < (Ms i).length)
    (hyM : ∀ i, i < n → nthB (Ms i) (yv i) = false)
    (hpq : ∀ i, i < n → disjN (vec LL p0) (vec LL (q i)))
    (hUq : ∀ i, i < n → depOn ((vec LL (q i)).map nzb) (H.ev (wC K O H (fun j => PowCertE.sumC K O H a (wp j) nT) K.one (yv i))))
    (hdist : ∀ i, i < n → ¬ dcl (sh (yv i) + 1) p0.1 (q i).1)
    (Kk N s β : Nat) (hsh : ∀ i, i < n → Kk ≤ sh (yv i) ∧ sh (yv i) < N)
    (hcnt : ∀ j, ShellSum.ccount sh j ((ShellSum.rng n).map yv) ≤ s * β ^ j)
    (hr1 : O.le (K.mul u (natR K β)) K.one) :
    let K1 := K.add K.one (PowCertE.sumA K a nT)
    let w : Nat → H.A := wC K O H (fun i => PowCertE.sumC K O H a (wp i) nT) K.one
    let aa : Nat → R := fun i => E K O F (ZxE K O H w (Ms i) Ob) (ZxE K O H w (Ms i) (H.const K.one))
    let C := K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one y) (4 * (2 * d) + 4 * (2 * d))))
    let r := K.mul u (natR K β)
    let T := K.mul (K.mul (K.mul κ C) (natR K s)) (Geom.tail K r Kk N)
    O.le (K.neg T) (K.add (aa n) (K.neg (aa 0))) ∧ O.le (K.add (aa n) (K.neg (aa 0))) T ∧
      O.le (K.mul (K.add K.one (K.neg r)) T) (K.mul (K.mul (K.mul κ C) (natR K s)) (pwR K r Kk)) := by
  intro K1 w aa C r T
  have he := TruncGap.sumA_nn K O a ha nT
  have hK1 : O.le K.zero K1 := by
    have := O.add_le_add _ _ _ _ h1 he; rw [K.zero_add] at this; exact this
  exact CauchyZdE.cauchy_ZdE K O H F DH h1 h10 hv0 hh hvn d LL hLL hL Pn hnd hv p0
    (fun i => PowCertE.sumC K O H a (wp i) nT) Ob K.one m κ (PowCertE.sumA K a nT) K1 u x y hfd hUp
    h1 (O.le_refl _) hm hmne hm1 hκ1 hκm (w_lowT K O H h1 wp a nT m hwm hwp ha hmε) he
    (fun i => (PowCertE.cert_sumC K O H h1 (wp i) (hwm i) (hwp i) a ha nT).1)
    (fun i => (PowCertE.cert_sumC K O H h1 (wp i) (hwm i) (hwp i) a ha nT).2)
    hK1 hUp1 hUp2 (fun i => (w_bndT K O H h1 wp a nT hwm hwp ha i).1) (fun i => (w_bndT K O H h1 wp a nT hwm hwp ha i).2)
    hu0 hu1 hx hy hsmall hxy n yv q sh Ms hMs hlen hyl hyM hpq hUq hdist Kk N s β hsh hcnt hr1

end TruncZdE

#print axioms TruncZdE.w_lowT
#print axioms TruncZdE.w_bndT
#print axioms TruncZdE.cluster_truncZd
#print axioms TruncZdE.cauchy_truncZd
