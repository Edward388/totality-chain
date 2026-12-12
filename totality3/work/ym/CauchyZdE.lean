/-
  ym/CauchyZdE — T45C-g3 step 2: the uniform infinite-volume Cauchy estimate on Z^d for every gauge group with a
  Haar integral given on codes (ym/HaarE): Lad5Cauchy.uniform_cauchy fed with GapVolZdE.vol_step_ZdE and
  WilsonCauchy.B_le (the clustering constant B ≤ (2K₁)² (κ²)^{16d} (1+y)^{16d} u^R since ŝ ≤ 16d, TouchCount.sc_le).
    cauchy_ZdE   adding plaquettes y 0, …, y (n−1) at shell distance sh (y i) ≥ Kk from the observable's plaquette
                 changes ⟨Ob⟩ by at most T, (1 − r) T ≤ κ C s r^{Kk} (r = u β), independently of n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GapVolZdE
import ym.WilsonCauchy

namespace CauchyZdE

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarE HaarPolyE ProdSOSE AreaE DupHE DupAlgHE GapG GapHE InjCount ZdLinks ZdDegree ZdDist
  OField

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L) (F : OF K O)

/-- **uniform infinite-volume Cauchy estimate on Z^d for every gauge group** -/
theorem cauchy_ZdE (DH : DupHaarE K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (hv0 : R) (hh : K.add hv0 hv0 = K.one) (hvn : O.le K.zero hv0)
    (d : Nat) (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 : Pq)
    (f : Nat → H.A) (Ob : H.A) (c0 m κ ε K1 u x y : R)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (H.ev (f i))) (hUp : depOn ((vec LL p0).map nzb) (H.ev Ob))
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hmne : m ≠ K.zero) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i, H.Cert (H.add (H.add (H.const c0) (f i)) (H.neg (H.const m))))
    (he : O.le K.zero ε) (hf1 : ∀ i, H.Cert (H.add (H.const ε) (H.neg (f i))))
    (hf2 : ∀ i, H.Cert (H.add (H.const ε) (f i)))
    (hK1 : O.le K.zero K1)
    (hUp1 : H.Cert (H.add (H.const K1) (H.neg Ob))) (hUp2 : H.Cert (H.add (H.const K1) Ob))
    (hw1 : ∀ i, H.Cert (H.add (H.const K1) (H.neg (wC K O H f c0 i))))
    (hw2 : ∀ i, H.Cert (H.add (H.const K1) (wC K O H f c0 i)))
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hsmall : O.le (K.mul (K.add (K.add ε ε) (K.mul ε ε)) (pwR K (K.mul κ κ) (4 * (2 * d) + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) (4 * (2 * d)))) y)
    (n : Nat) (yv : Nat → Nat) (q : Nat → Pq) (sh : Nat → Nat) (Ms : Nat → List Bool)
    (hMs : ∀ i, Ms (i + 1) = upd (Ms i) (yv i) true)
    (hlen : ∀ i, i < n → (Ms i).length = Pn.length) (hyl : ∀ i, i < n → yv i < (Ms i).length)
    (hyM : ∀ i, i < n → nthB (Ms i) (yv i) = false)
    (hpq : ∀ i, i < n → disjN (vec LL p0) (vec LL (q i)))
    (hUq : ∀ i, i < n → depOn ((vec LL (q i)).map nzb) (H.ev (wC K O H f c0 (yv i))))
    (hdist : ∀ i, i < n → ¬ dcl (sh (yv i) + 1) p0.1 (q i).1)
    (Kk N s β : Nat) (hsh : ∀ i, i < n → Kk ≤ sh (yv i) ∧ sh (yv i) < N)
    (hcnt : ∀ j, ShellSum.ccount sh j ((ShellSum.rng n).map yv) ≤ s * β ^ j)
    (hr1 : O.le (K.mul u (natR K β)) K.one) :
    let w : Nat → H.A := wC K O H f c0
    let a : Nat → R := fun i => E K O F (ZxE K O H w (Ms i) Ob) (ZxE K O H w (Ms i) (H.const K.one))
    let C := K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one y) (4 * (2 * d) + 4 * (2 * d))))
    let r := K.mul u (natR K β)
    let T := K.mul (K.mul (K.mul κ C) (natR K s)) (Geom.tail K r Kk N)
    O.le (K.neg T) (K.add (a n) (K.neg (a 0))) ∧ O.le (K.add (a n) (K.neg (a 0))) T ∧
      O.le (K.mul (K.add K.one (K.neg r)) T) (K.mul (K.mul (K.mul κ C) (natR K s)) (pwR K r Kk)) := by
  intro w a C r T
  have κ0 := O.le_trans _ _ _ h1 hκ1
  have C0 : O.le K.zero C := by
    have kk : O.le K.zero (K.mul κ κ) := O.mul_nonneg _ _ κ0 κ0
    have k2 : O.le K.zero (K.add K1 K1) := by have := O.add_le_add _ _ _ _ hK1 hK1; rw [K.zero_add] at this; exact this
    have yy : O.le K.zero (K.add K.one y) := by
      have := O.add_le_add _ _ _ _ h1 hy; rw [K.zero_add] at this; exact this
    exact O.mul_nonneg _ _ hvn (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ k2 k2) (AreaLower.pw_nn K O _ kk h1 _))
      (AreaLower.pw_nn K O _ yy h1 _))
  apply Lad5Cauchy.uniform_cauchy K O h1 a yv n κ C u κ0 C0 hu0 sh Kk N s β _ hsh hcnt hr1
  intro i hi
  have vs := GapVolZdE.vol_step_ZdE K O H F DH h1 h10 hv0 hh hvn d LL hLL hL Pn hnd hv p0 (q i) (hpq i hi)
    f Ob (yv i) c0 m κ ε K1 u x y (sh (yv i)) hfd hUp (hUq i hi) hc0 hc1 hm hmne hm1 hκ1 hκm hw he hf1 hf2 hK1
    hUp1 hUp2 (hw1 (yv i)) (hw2 (yv i)) hu0 hu1 hx hy hsmall hxy (hdist i hi) (Ms i) (hlen i hi) (hyl i hi) (hyM i hi)
  have bl := WilsonCauchy.B_le K O h1 K1 κ y u hK1 hκ1 hy hu0 _ _ (sh (yv i))
    (TouchCount.sc_le d LL hLL Pn hnd hv p0 (q i))
  have mb := O.mul_le_mul_right _ _ κ (O.mul_le_mul_right _ _ hv0 bl hvn |> fun z => by
    rw [K.mul_comm _ hv0, K.mul_comm _ hv0] at z; exact z) κ0
  have eq : K.mul (K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (K.mul (pwR K (K.add K.one y) (4 * (2 * d) + 4 * (2 * d))) (pwR K u (sh (yv i)))))) κ
      = K.mul (K.mul κ C) (pwR K u (sh (yv i))) := by
    show _ = K.mul (K.mul κ (K.mul hv0 (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one y) (4 * (2 * d) + 4 * (2 * d)))))) (pwR K u (sh (yv i)))
    lib_ring
  rw [eq] at mb
  show O.le _ (K.add (E K O F (ZxE K O H w (Ms (i + 1)) Ob) (ZxE K O H w (Ms (i + 1)) (H.const K.one))) _) ∧
    O.le (K.add (E K O F (ZxE K O H w (Ms (i + 1)) Ob) (ZxE K O H w (Ms (i + 1)) (H.const K.one))) _) _
  rw [hMs i]
  exact ⟨O.le_trans _ _ _ (ChiBound.neg_le K O _ _ mb) vs.1, O.le_trans _ _ _ vs.2 mb⟩

end CauchyZdE

#print axioms CauchyZdE.cauchy_ZdE
