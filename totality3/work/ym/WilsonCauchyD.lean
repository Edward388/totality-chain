/-
  ym/WilsonCauchyD — T45, G18d: the uniform infinite-volume Cauchy estimate with shells counted by distance
  (DistCount.shell_exp: #shell k ≤ d²5^{d'}(3^{d'})^k when shell k lies within distance k + 2 of p₀, d' = #p₀.1) and decay
  2^{-(a+1)} with 2^{-(a+1)}·3^{d'} ≤ 1. Unlike WilsonCauchyA (ball-counted shells), the distance hypotheses here are
  jointly satisfiable: dist(p₀, y) = sh(y) + 2. Lean 4 core only, no axioms.
-/
import ym.WilsonCauchy
import ym.WilsonVolStepA
import ym.DistCount

namespace WilsonCauchyD

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **G18d: uniform infinite-volume Cauchy estimate with decay 2^{-(a+1)} and distance-counted shells** (|f₀| ≤ 2^{-(k+a+7)}) on Z^d
  (8d ≤ 2^k): adding plaquettes y 0, …, y (n−1) (volumes Ms), each at shell distance sh (y i) from the observable's
  plaquette p0, changes ⟨Ob⟩ by at most T, (1 − r)T ≤ κ C s r^{Kk}, independently of n (r = β/2). -/
theorem wilson_cauchy_d (d k ad : Nat) (hd8 : 4 * (2 * d) ≤ 2 ^ k) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + ad + 2))
    (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 : Pq)
    (f0 : Nat → List G → R) (Ob : List G → R) (K1 : R)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i)) (hUp : depOn ((vec LL p0).map nzb) Ob)
    (hfaG : ∀ i, H.adm (f0 i)) (hUpa : H.adm Ob)
    (hf0 : ∀ i x, O.le (K.neg (pwR K h (k + ad + 7))) (f0 i x) ∧ O.le (f0 i x) (pwR K h (k + ad + 7)))
    (hK1 : O.le K.one K1) (hUpb : ∀ x, O.le (K.neg K1) (Ob x) ∧ O.le (Ob x) K1)
    (n : Nat) (y : Nat → Nat) (q : Nat → Pq) (sh : Nat → Nat) (Ms : Nat → List Bool)
    (hMs : ∀ i, Ms (i + 1) = upd (Ms i) (y i) true)
    (hlen : ∀ i, i < n → (Ms i).length = Pn.length) (hyl : ∀ i, i < n → y i < (Ms i).length)
    (hyM : ∀ i, i < n → nthB (Ms i) (y i) = false)
    (hpq : ∀ i, i < n → disjN (vec LL p0) (vec LL (q i)))
    (hUq : ∀ i, i < n → depOn ((vec LL (q i)).map nzb) (fun x => K.add (F.inv (K.add K.one (pwR K h (k + ad + 7))))
      (K.mul (F.inv (K.add K.one (pwR K h (k + ad + 7)))) (f0 (y i) x))))
    (hdist : ∀ i, i < n → ¬ dcl (sh (y i) + 1) p0.1 (q i).1)
    (Kk N : Nat) (hsh : ∀ i, i < n → Kk ≤ sh (y i) ∧ sh (y i) < N)
    (plaq : Nat → Pq) (hndy : nodupL ((ShellSum.rng n).map y))
    (hshell : ∀ kk z, memL z ((ShellSum.rng n).map y) → sh z = kk → (plaq z).1.length = p0.1.length ∧
      dcl (kk + 2) p0.1 (plaq z).1 ∧ (plaq z).2.1 < (plaq z).2.2 ∧ (plaq z).2.2 < d)
    (hinj : ∀ z z', memL z ((ShellSum.rng n).map y) → memL z' ((ShellSum.rng n).map y) → plaq z = plaq z' → z = z')
    (hr1 : O.le (K.mul (pwR K h (ad + 1)) (natR K (3 ^ p0.1.length))) K.one) :
    let sw := F.inv (K.add K.one (pwR K h (k + ad + 7)))
    let κ := K.add K.one (pwR K h (k + ad + 4))
    let w : Nat → List G → R := fun i x => K.add sw (K.mul sw (f0 i x))
    let a : Nat → R := fun i => E K O F (ZxH K O H w (Ms i) Ob) (ZxH K O H w (Ms i) (fun _ => K.one))
    let C := K.mul h (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d) + 4 * (2 * d))))
    let s := d * d * 5 ^ p0.1.length
    let r := K.mul (pwR K h (ad + 1)) (natR K (3 ^ p0.1.length))
    let T := K.mul (K.mul (K.mul κ C) (natR K s)) (Geom.tail K r Kk N)
    O.le (K.neg T) (K.add (a n) (K.neg (a 0))) ∧ O.le (K.add (a n) (K.neg (a 0))) T ∧
      O.le (K.mul (K.add K.one (K.neg r)) T) (K.mul (K.mul (K.mul κ C) (natR K s)) (pwR K r Kk)) := by
  intro sw κ w a C s r T
  have hκ : O.le K.one κ := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) (AreaLower.pw_nn K O h h0 h1 (k + ad + 4)); rw [DetChain.add_zero'] at this; exact this
  have κ0 := O.le_trans _ _ _ h1 hκ
  have K10 := O.le_trans _ _ _ h1 hK1
  have y0 := AreaLower.pw_nn K O h h0 h1 (k + 1)
  have C0 : O.le K.zero C := by
    have kk : O.le K.zero (K.mul κ κ) := O.mul_nonneg _ _ κ0 κ0
    have k2 : O.le K.zero (K.add K1 K1) := by have := O.add_le_add _ _ _ _ K10 K10; rw [K.zero_add] at this; exact this
    have yy : O.le K.zero (K.add K.one (pwR K h (k + 1))) := by
      have := O.add_le_add _ _ _ _ h1 y0; rw [K.zero_add] at this; exact this
    exact O.mul_nonneg _ _ h0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ k2 k2) (AreaLower.pw_nn K O _ kk h1 _))
      (AreaLower.pw_nn K O _ yy h1 _))
  apply Lad5Cauchy.uniform_cauchy K O h1 a y n κ C (pwR K h (ad + 1)) κ0 C0 (AreaLower.pw_nn K O h h0 h1 (ad + 1)) sh Kk N s (3 ^ p0.1.length) _ hsh
    (DistCount.shell_exp sh plaq p0.1 d _ hndy hshell hinj) hr1
  intro i hi
  have vs := WilsonVolStepA.vol_step_ka K O F H d k ad hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 (q i) (hpq i hi)
    f0 Ob (y i) K1 (sh (y i)) hfd hUp (hUq i hi) hfaG hUpa hf0 hK1 hUpb (hdist i hi) (Ms i) (hlen i hi) (hyl i hi) (hyM i hi)
  have bl := B_le K O h1 K1 κ (pwR K h (k + 1)) (pwR K h (ad + 1)) K10 hκ y0 (AreaLower.pw_nn K O h h0 h1 (ad + 1)) _ _ (sh (y i))
    (TouchCount.sc_le d LL hLL Pn hnd hv p0 (q i))
  -- (h B) κ ≤ (κ C) h^{sh}
  have mb := O.mul_le_mul_right _ _ κ (O.mul_le_mul_right _ _ h bl h0 |> fun x => by rw [K.mul_comm _ h, K.mul_comm _ h] at x; exact x) κ0
  have eq : K.mul (K.mul h (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (K.mul (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d) + 4 * (2 * d))) (pwR K (pwR K h (ad + 1)) (sh (y i)))))) κ
      = K.mul (K.mul κ C) (pwR K (pwR K h (ad + 1)) (sh (y i))) := by
    show _ = K.mul (K.mul κ (K.mul h (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d) + 4 * (2 * d)))))) (pwR K (pwR K h (ad + 1)) (sh (y i)))
    lib_ring
  rw [eq] at mb
  show O.le _ (K.add (E K O F (ZxH K O H w (Ms (i + 1)) Ob) (ZxH K O H w (Ms (i + 1)) (fun _ => K.one))) _) ∧
    O.le (K.add (E K O F (ZxH K O H w (Ms (i + 1)) Ob) (ZxH K O H w (Ms (i + 1)) (fun _ => K.one))) _) _
  rw [hMs i]
  exact ⟨O.le_trans _ _ _ (ChiBound.neg_le K O _ _ mb) vs.1, O.le_trans _ _ _ vs.2 mb⟩

end WilsonCauchyD

#print axioms WilsonCauchyD.wilson_cauchy_d
