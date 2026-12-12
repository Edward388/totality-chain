/-
  ym/WilsonCauchy — T45, G11: uniform infinite-volume Cauchy estimate for weights within 2^{-(k+7)} of 1 on Z^d
  (8d ≤ 2^k): wilson_cauchy = Lad5Cauchy.uniform_cauchy fed with WilsonVolStep.vol_step_k and B_le. Step 3b: the clustering constant of gap_cone_k is C·2^{-R} with C independent of the
  plaquettes: B = (2K₁)²(κ²)^{sc}(1+y)^{sc} h^R ≤ (2K₁)²(κ²)^{16d}(1+y)^{16d} h^R since sc ≤ 16d (TouchCount.sc_le)
  and κ², 1 + y ≥ 1. Lean 4 core only, no axioms.
-/
import ym.WilsonVolStep
import ym.TouchCount
import ym.Lad5Cauchy
import ym.WilsonGapK

namespace WilsonCauchy

open YMChain LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem B_le (h1 : O.le K.zero K.one) (K1 κ y h : R) (hK1 : O.le K.zero K1) (hκ : O.le K.one κ) (hy : O.le K.zero y)
    (h0 : O.le K.zero h) (sc D Rr : Nat) (hsc : sc ≤ D) :
    O.le (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
        (K.mul (pwR K (K.add K.one y) sc) (pwR K h Rr)))
      (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) D))
        (K.mul (pwR K (K.add K.one y) D) (pwR K h Rr))) := by
  have κ0 : O.le K.zero κ := O.le_trans _ _ _ h1 hκ
  have kk : O.le K.one (K.mul κ κ) := by
    have := O.mul_le_mul_right _ _ _ hκ κ0; rw [K.one_mul] at this; exact O.le_trans _ _ _ hκ this
  have y1 : O.le K.one (K.add K.one y) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) hy; rw [DetChain.add_zero'] at this; exact this
  have a := GapConeD.le_pow K O h1 _ kk sc D hsc
  have b := GapConeD.le_pow K O h1 _ y1 sc D hsc
  have kk0 := O.le_trans _ _ _ h1 kk
  have y0 := O.le_trans _ _ _ h1 y1
  have k2 : O.le K.zero (K.add K1 K1) := by have := O.add_le_add _ _ _ _ hK1 hK1; rw [K.zero_add] at this; exact this
  have c0 := O.mul_nonneg _ _ k2 k2
  have hr := AreaLower.pw_nn K O h h0 h1 Rr
  have l := Gap.mul_le_mul4 K O _ _ _ _ c0 (AreaLower.pw_nn K O _ kk0 h1 sc) (AreaLower.pw_nn K O _ kk0 h1 D) (O.le_refl _) a
  have r := Gap.mul_le_mul4 K O _ _ _ _ (AreaLower.pw_nn K O _ y0 h1 sc) hr hr b (O.le_refl _)
  exact Gap.mul_le_mul4 K O _ _ _ _ (O.mul_nonneg _ _ c0 (AreaLower.pw_nn K O _ kk0 h1 sc))
    (O.mul_nonneg _ _ (AreaLower.pw_nn K O _ y0 h1 sc) hr)
    (O.mul_nonneg _ _ (AreaLower.pw_nn K O _ y0 h1 D) hr) l r

open GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume

variable (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **Uniform infinite-volume Cauchy estimate** for the normalised weight s(1 + f₀), |f₀| ≤ 2^{-(k+7)}, on Z^d
  (8d ≤ 2^k): adding plaquettes y 0, …, y (n−1) (volumes Ms), each at shell distance sh (y i) from the observable's
  plaquette p0, changes ⟨Ob⟩ by at most T, (1 − r)T ≤ κ C s r^{Kk}, independently of n (r = β/2). -/
theorem wilson_cauchy (d k : Nat) (hd8 : 4 * (2 * d) ≤ 2 ^ k) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + 2))
    (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 : Pq)
    (f0 : Nat → List G → R) (Ob : List G → R) (K1 : R)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i)) (hUp : depOn ((vec LL p0).map nzb) Ob)
    (hfaG : ∀ i, H.adm (f0 i)) (hUpa : H.adm Ob)
    (hf0 : ∀ i x, O.le (K.neg (pwR K h (k + 7))) (f0 i x) ∧ O.le (f0 i x) (pwR K h (k + 7)))
    (hK1 : O.le K.one K1) (hUpb : ∀ x, O.le (K.neg K1) (Ob x) ∧ O.le (Ob x) K1)
    (n : Nat) (y : Nat → Nat) (q : Nat → Pq) (sh : Nat → Nat) (Ms : Nat → List Bool)
    (hMs : ∀ i, Ms (i + 1) = upd (Ms i) (y i) true)
    (hlen : ∀ i, i < n → (Ms i).length = Pn.length) (hyl : ∀ i, i < n → y i < (Ms i).length)
    (hyM : ∀ i, i < n → nthB (Ms i) (y i) = false)
    (hpq : ∀ i, i < n → disjN (vec LL p0) (vec LL (q i)))
    (hUq : ∀ i, i < n → depOn ((vec LL (q i)).map nzb) (fun x => K.add (F.inv (K.add K.one (pwR K h (k + 7))))
      (K.mul (F.inv (K.add K.one (pwR K h (k + 7)))) (f0 (y i) x))))
    (hdist : ∀ i, i < n → ¬ dcl (sh (y i) + 1) p0.1 (q i).1)
    (Kk N s β : Nat) (hsh : ∀ i, i < n → Kk ≤ sh (y i) ∧ sh (y i) < N)
    (hcnt : ∀ j, ShellSum.ccount sh j ((ShellSum.rng n).map y) ≤ s * β ^ j)
    (hr1 : O.le (K.mul h (natR K β)) K.one) :
    let sw := F.inv (K.add K.one (pwR K h (k + 7)))
    let κ := K.add K.one (pwR K h (k + 4))
    let w : Nat → List G → R := fun i x => K.add sw (K.mul sw (f0 i x))
    let a : Nat → R := fun i => E K O F (ZxH K O H w (Ms i) Ob) (ZxH K O H w (Ms i) (fun _ => K.one))
    let C := K.mul h (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d) + 4 * (2 * d))))
    let r := K.mul h (natR K β)
    let T := K.mul (K.mul (K.mul κ C) (natR K s)) (Geom.tail K r Kk N)
    O.le (K.neg T) (K.add (a n) (K.neg (a 0))) ∧ O.le (K.add (a n) (K.neg (a 0))) T ∧
      O.le (K.mul (K.add K.one (K.neg r)) T) (K.mul (K.mul (K.mul κ C) (natR K s)) (pwR K r Kk)) := by
  intro sw κ w a C r T
  have hκ : O.le K.one κ := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) (AreaLower.pw_nn K O h h0 h1 (k + 4)); rw [DetChain.add_zero'] at this; exact this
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
  apply Lad5Cauchy.uniform_cauchy K O h1 a y n κ C h κ0 C0 h0 sh Kk N s β _ hsh hcnt hr1
  intro i hi
  have vs := WilsonVolStep.vol_step_k K O F H d k hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 (q i) (hpq i hi)
    f0 Ob (y i) K1 (sh (y i)) hfd hUp (hUq i hi) hfaG hUpa hf0 hK1 hUpb (hdist i hi) (Ms i) (hlen i hi) (hyl i hi) (hyM i hi)
  have bl := B_le K O h1 K1 κ (pwR K h (k + 1)) h K10 hκ y0 h0 _ _ (sh (y i))
    (TouchCount.sc_le d LL hLL Pn hnd hv p0 (q i))
  -- (h B) κ ≤ (κ C) h^{sh}
  have mb := O.mul_le_mul_right _ _ κ (O.mul_le_mul_right _ _ h bl h0 |> fun x => by rw [K.mul_comm _ h, K.mul_comm _ h] at x; exact x) κ0
  have eq : K.mul (K.mul h (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (K.mul (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d) + 4 * (2 * d))) (pwR K h (sh (y i)))))) κ
      = K.mul (K.mul κ C) (pwR K h (sh (y i))) := by
    show _ = K.mul (K.mul κ (K.mul h (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d) + 4 * (2 * d)))))) (pwR K h (sh (y i)))
    lib_ring
  rw [eq] at mb
  show O.le _ (K.add (E K O F (ZxH K O H w (Ms (i + 1)) Ob) (ZxH K O H w (Ms (i + 1)) (fun _ => K.one))) _) ∧
    O.le (K.add (E K O F (ZxH K O H w (Ms (i + 1)) Ob) (ZxH K O H w (Ms (i + 1)) (fun _ => K.one))) _) _
  rw [hMs i]
  exact ⟨O.le_trans _ _ _ (ChiBound.neg_le K O _ _ mb) vs.1, O.le_trans _ _ _ vs.2 mb⟩

/-- **G12: the uniform infinite-volume Cauchy estimate for the (truncated) SU(2) Wilson weight itself**, every
  dimension, β ≤ 2·2^{-(4(j+1)+1)} with k + 7 ≤ 4j + 1, 8d ≤ 2^k. -/
theorem wilson_cauchy_W (d k j : Nat) (hd8 : 4 * (2 * d) ≤ 2 ^ k) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + 2)) (hkj : k + 7 ≤ 4 * j + 1)
    (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 : Pq)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (pwR K h (4 * (j + 1) + 1))) (Kk' : Nat)
    (tr : Nat → List G → R) (Ob : List G → R) (K1 : R)
    (htd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (tr i)) (hUp : depOn ((vec LL p0).map nzb) Ob)
    (hta : ∀ i, H.adm (tr i)) (hUpa : H.adm Ob)
    (htr : ∀ i x, O.le (K.neg (K.add K.one K.one)) (tr i x) ∧ O.le (tr i x) (K.add K.one K.one))
    (hK1 : O.le K.one K1) (hUpb : ∀ x, O.le (K.neg K1) (Ob x) ∧ O.le (Ob x) K1)
    (n : Nat) (y : Nat → Nat) (q : Nat → Pq) (sh : Nat → Nat) (Ms : Nat → List Bool)
    (hMs : ∀ i, Ms (i + 1) = upd (Ms i) (y i) true)
    (hlen : ∀ i, i < n → (Ms i).length = Pn.length) (hyl : ∀ i, i < n → y i < (Ms i).length)
    (hyM : ∀ i, i < n → nthB (Ms i) (y i) = false)
    (hpq : ∀ i, i < n → disjN (vec LL p0) (vec LL (q i)))
    (hUq : ∀ i, i < n → depOn ((vec LL (q i)).map nzb) (tr (y i)))
    (hdist : ∀ i, i < n → ¬ dcl (sh (y i) + 1) p0.1 (q i).1)
    (Kk N s β : Nat) (hsh : ∀ i, i < n → Kk ≤ sh (y i) ∧ sh (y i) < N)
    (hcnt : ∀ j, ShellSum.ccount sh j ((ShellSum.rng n).map y) ≤ s * β ^ j)
    (hr1 : O.le (K.mul h (natR K β)) K.one) :
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (WilsonCone.wl K O F t Kk' 11).tail (ChiBound.c K (tr i x))
    let sw := F.inv (K.add K.one (pwR K h (k + 7)))
    let κ := K.add K.one (pwR K h (k + 4))
    let w : Nat → List G → R := fun i x => K.add sw (K.mul sw (f0 i x))
    let a : Nat → R := fun i => E K O F (ZxH K O H w (Ms i) Ob) (ZxH K O H w (Ms i) (fun _ => K.one))
    let C := K.mul h (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * d) + 4 * (2 * d))))
      (pwR K (K.add K.one (pwR K h (k + 1))) (4 * (2 * d) + 4 * (2 * d))))
    let r := K.mul h (natR K β)
    let T := K.mul (K.mul (K.mul κ C) (natR K s)) (Geom.tail K r Kk N)
    O.le (K.neg T) (K.add (a n) (K.neg (a 0))) ∧ O.le (K.add (a n) (K.neg (a 0))) T ∧
      O.le (K.mul (K.add K.one (K.neg r)) T) (K.mul (K.mul (K.mul κ C) (natR K s)) (pwR K r Kk)) := by
  intro f0
  have hc := WilsonGapK.wilson_cone_j K O F j h1 h10 h t hh h0 ht0 ht Kk' 10
  have hl := GapInputs.hle_one K O h1 h hh h0
  have hx : K.mul (MigdalCone.four K) (pwR K (pwR K h (j + 1)) 4) = pwR K h (4 * j + 2) := by
    rw [Migdal.pw_pw, show (j + 1) * 4 = (4 * j + 2) + 2 from by lib_nat, GKS.pwR_add]
    show K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (pwR K h (4 * j + 2)) (K.mul (K.mul K.one h) h)) = _
    have e : K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (pwR K h (4 * j + 2)) (K.mul (K.mul K.one h) h))
        = K.mul (pwR K h (4 * j + 2)) (K.mul (K.add h h) (K.add h h)) := by lib_ring
    rw [e, hh, K.one_mul, K.mul_comm, K.one_mul]
  have x2 : K.add (pwR K h (4 * j + 2)) (pwR K h (4 * j + 2)) = pwR K h (4 * j + 1) := GapInputsK.dbl K h hh (4 * j + 1)
  have hxx : O.le (K.add (pwR K h (4 * j + 2)) (pwR K h (4 * j + 2))) K.one := by
    rw [x2]; exact ConeBound.pw_anti K O h1 h h0 hl (4 * j + 1) 0 (Nat.zero_le _)
  have epsle : O.le (pwR K h (4 * j + 1)) (pwR K h (k + 7)) := ConeBound.pw_anti K O h1 h h0 hl _ _ hkj
  have hf0 : ∀ i x, O.le (K.neg (pwR K h (k + 7))) (f0 i x) ∧ O.le (f0 i x) (pwR K h (k + 7)) := fun i x => by
    have := ConeGap.activity K O h1 (pwR K h (j + 1)) (pwR K h (4 * j + 2)) (AreaLower.pw_nn K O h h0 h1 _) hx hxx 1
      _ hc.2 (ChiBound.c K (tr i x)) (ChiBound.chi_bound K O h1 (tr i x) (htr i x))
    rw [show pwR K (pwR K h (4 * j + 2)) 1 = K.mul K.one (pwR K h (4 * j + 2)) from rfl, K.one_mul, x2] at this
    exact ⟨O.le_trans _ _ _ (ChiBound.neg_le K O _ _ epsle) this.1, O.le_trans _ _ _ this.2 epsle⟩
  have hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i) :=
    fun i c c' hcc => by show SU2Char.dot K 1 _ (ChiBound.c K (tr i c)) = _; rw [htd i c c' hcc]
  have hUq' : ∀ i, i < n → depOn ((vec LL (q i)).map nzb) (fun x => K.add (F.inv (K.add K.one (pwR K h (k + 7))))
      (K.mul (F.inv (K.add K.one (pwR K h (k + 7)))) (f0 (y i) x))) := fun i hi c c' hcc => by
    show K.add _ (K.mul _ (SU2Char.dot K 1 _ (ChiBound.c K (tr (y i) c)))) = _
    rw [hUq i hi c c' hcc]
  exact wilson_cauchy K O F H d k hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 f0 Ob K1 hfd hUp
    (fun i => GapFlow.adm_dot K O H (tr i) (hta i) 1 _) hUpa hf0 hK1 hUpb n y q sh Ms hMs hlen hyl hyM hpq hUq' hdist
    Kk N s β hsh hcnt hr1

end WilsonCauchy

#print axioms WilsonCauchy.B_le
#print axioms WilsonCauchy.wilson_cauchy
#print axioms WilsonCauchy.wilson_cauchy_W
