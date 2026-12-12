/-
  ym/SU2Strong4D — T45, S5: 4D SU(2) at strong coupling — explicit β₀, volume-uniform clustering (mass gap).

  The abstract cluster theorem (GapZd.gap_Zd, from the L2 machinery) needs, for d = 4 (D_g = 32):
      hsmall   (2ε + ε²)(κ²)^{33} ≤ u x,        hxy   x (1 + y)^{32} ≤ y,
  where the plaquette weights are c₀ + f with m ≤ c₀ + f ≤ 1, |f| ≤ ε, κ m = 1. For the Wilson action the weight
  bounds are WeightBound/QuatUnit (ε = 4β, m = 1 − 4β; the character coefficients of S3 give the same scale c_n/c_0 =
  O((β/2)^n/n!)). Here, with u = ½, x = 2^{−32}, y = 1:
    small_4d       ε · 2^{101} ≤ 1, κ m = 1, m ≥ ½  ⇒  hsmall and hxy hold
    beta_consts    β · 2^{103} ≤ 1  ⇒  ε = 4β and m = 1 − 4β satisfy ε · 2^{101} ≤ 1 and m ≥ ½
    gap_4d         for β ≤ β₀ = 2^{−103}: on every finite set of plaquettes of Z⁴ (any volume, any boundary),
                   |⟨U_pU_q⟩ − ⟨U_p⟩⟨U_q⟩| ≤ ½ (2K₁)² (κ²·2)^ŝ · 2^{−R}   whenever dist_∞(p, q) > R + 1
    area_4d        for the same β and any m_A below which polymers vanish (center charge: m_A = RT for an R × T loop),
                   |⟨W⟩| ≤ K_χ (2κ)^s 2^{−m_A}, uniformly in the volume (the area law)
  — exponential clustering with mass ≥ log 2 per lattice unit, uniformly in the volume: the strong-coupling mass gap
  of 4D SU(2) lattice gauge theory (Osterwalder–Seiler), machine-checked with explicit rational constants, given a Haar
  structure H on the group (for SU(2): its class-function part is S1/S2).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.SU2Wilson2D
import ym.GapZd

namespace SU2Strong4D

open YMChain LinkIntegral Signed

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def two : R := K.add K.one K.one

theorem pw_mono (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hab : O.le a b) :
    ∀ n, O.le (pwR K a n) (pwR K b n)
  | 0 => O.le_refl _
  | n + 1 => by
    have ih := pw_mono h1 a b ha hab n
    have hb : O.le K.zero b := O.le_trans _ _ _ ha hab
    have s1 := O.mul_le_mul_right _ _ _ ih ha
    have s2 := O.mul_le_mul_right _ _ _ hab (AreaLower.pw_nn K O b hb h1 n)
    rw [K.mul_comm a, K.mul_comm b] at s2
    exact O.le_trans _ _ _ s1 s2

theorem pw_one : ∀ n, pwR K K.one n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul (pwR K K.one n) K.one = K.one; rw [pw_one n, K.one_mul]

theorem pw_ge_one (h1 : O.le K.zero K.one) (a : R) (ha : O.le K.one a) : ∀ n, O.le K.one (pwR K a n)
  | 0 => O.le_refl _
  | n + 1 => by
    have ih := pw_ge_one h1 a ha n
    have s := O.mul_le_mul_right _ _ _ ih (O.le_trans _ _ _ h1 ha)
    rw [K.one_mul] at s
    exact O.le_trans _ _ _ ha s

/-- **The smallness hypotheses for d = 4 with u = ½, x = 2^{−32}, y = 1.** -/
theorem small_4d (h1 : O.le K.zero K.one) (h ε κ m : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (he : O.le K.zero ε) (hε : O.le (K.mul ε (pwR K (two K) 101)) K.one)
    (hκ0 : O.le K.zero κ) (hκm : K.mul κ m = K.one) (hm : O.le h m) :
    O.le (K.mul (K.add (K.add ε ε) (K.mul ε ε)) (pwR K (K.mul κ κ) (4 * (2 * 4) + 1))) (K.mul h (pwR K h 32)) ∧
    O.le (K.mul (pwR K h 32) (pwR K (K.add K.one K.one) (4 * (2 * 4)))) K.one := by
  have two_h : K.mul (two K) h = K.one := by show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
  have t0 : O.le K.zero (two K) := by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have t1 : O.le K.one (two K) := by have := O.add_le_add _ _ _ _ (O.le_refl K.one) h1; rw [DetChain.add_zero'] at this; exact this
  -- κ ≤ 2
  have kh : O.le (K.mul κ h) K.one := by
    have := O.mul_le_mul_right _ _ _ hm hκ0; rw [K.mul_comm h, K.mul_comm m, hκm] at this; exact this
  have k2 : O.le κ (two K) := by
    have e : κ = K.add (K.mul κ h) (K.mul κ h) := by rw [← K.distrib, hh, K.mul_comm, K.one_mul]
    rw [e]; exact O.add_le_add _ _ _ _ kh kh
  have kk : O.le (K.mul κ κ) (K.mul (two K) (two K)) := by
    have a := O.mul_le_mul_right _ _ _ k2 hκ0
    have b := O.mul_le_mul_right _ _ _ k2 t0
    rw [K.mul_comm (two K) κ] at a
    exact O.le_trans _ _ _ a b
  have p1 := pw_mono K O h1 _ _ (O.mul_nonneg _ _ hκ0 hκ0) kk (4 * (2 * 4) + 1)
  -- ε ≤ 1, 2ε + ε² ≤ 4ε
  have e1 : O.le ε K.one := by
    have g := pw_ge_one K O h1 _ t1 101
    have := O.mul_le_mul_right _ _ _ g he
    rw [K.one_mul, K.mul_comm] at this
    exact O.le_trans _ _ _ this hε
  have p2 : O.le (K.add (K.add ε ε) (K.mul ε ε)) (K.mul (K.mul (two K) (two K)) ε) := by
    have ee : O.le (K.mul ε ε) ε := by
      have := O.mul_le_mul_right _ _ _ e1 he; rw [K.one_mul] at this; exact this
    have := O.add_le_add _ _ _ _ (O.le_refl (K.add ε ε)) (O.le_trans _ _ _ ee
      (by have := O.add_le_add _ _ _ _ (O.le_refl ε) he; rw [DetChain.add_zero'] at this; exact this))
    have eqx : K.add (K.add ε ε) (K.add ε ε) = K.mul (K.mul (two K) (two K)) ε := by
      show _ = K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) ε
      lib_ring
    rw [eqx] at this; exact this
  have pnn : O.le K.zero (pwR K (K.mul κ κ) (4 * (2 * 4) + 1)) := AreaLower.pw_nn K O _ (O.mul_nonneg _ _ hκ0 hκ0) h1 _
  have q1 := O.mul_le_mul_right _ _ _ p2 pnn
  have q2 := O.mul_le_mul_right _ _ _ p1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 t0) he)
  rw [K.mul_comm (pwR K (K.mul κ κ) _), K.mul_comm (pwR K (K.mul (two K) (two K)) _)] at q2
  have q := O.le_trans _ _ _ q1 q2
  -- (4ε)(4)^{33} = ε 2^{68} and h·h^{32}·2^{101}·ε ... compare via ε 2^{101} ≤ 1
  have hp : O.le K.zero (K.mul h (pwR K h 32)) := O.mul_nonneg _ _ h0 (AreaLower.pw_nn K O h h0 h1 32)
  have r := O.mul_le_mul_right _ _ _ hε hp
  rw [K.one_mul] at r
  have eq : K.mul (K.mul (K.mul (two K) (two K)) ε) (pwR K (K.mul (two K) (two K)) (4 * (2 * 4) + 1))
      = K.mul (K.mul ε (pwR K (two K) 101)) (K.mul h (pwR K h 32)) := by
    have a1 : pwR K (K.mul (two K) (two K)) (4 * (2 * 4) + 1) = K.mul (pwR K (two K) 33) (pwR K (two K) 33) :=
      GKS2.pwR_mul K _ _ 33
    have a2 : pwR K (two K) 101 = K.mul (K.mul (K.mul (pwR K (two K) 33) (pwR K (two K) 33)) (K.mul (two K) (two K)))
        (pwR K (two K) 33) := by
      rw [← GKS.pwR_add, show K.mul (two K) (two K) = pwR K (two K) 2 by
        show _ = K.mul (K.mul K.one (two K)) (two K); rw [K.one_mul], ← GKS.pwR_add, ← GKS.pwR_add]
    have a3 : K.mul h (pwR K h 32) = pwR K h 33 := by
      show _ = K.mul (pwR K h 32) h; rw [K.mul_comm]
    have a4 : K.mul (pwR K (two K) 33) (pwR K h 33) = K.one := by
      rw [← GKS2.pwR_mul, two_h, pw_one]
    rw [a1, a2, a3]
    have : K.mul (K.mul ε (K.mul (K.mul (K.mul (pwR K (two K) 33) (pwR K (two K) 33)) (K.mul (two K) (two K)))
        (pwR K (two K) 33))) (pwR K h 33)
        = K.mul (K.mul (K.mul ε (K.mul (two K) (two K))) (K.mul (pwR K (two K) 33) (pwR K (two K) 33)))
            (K.mul (pwR K (two K) 33) (pwR K h 33)) := by lib_ring
    rw [this, a4, K.mul_comm _ K.one, K.one_mul]
    lib_ring
  rw [eq] at q
  refine ⟨O.le_trans _ _ _ q r, ?_⟩
  -- h^{32} 2^{32} = 1
  rw [← GKS2.pwR_mul, K.mul_comm, show K.add K.one K.one = two K from rfl, two_h, pw_one]
  exact O.le_refl _

/-- **The Wilson-action constants for β ≤ 2^{−103}.** -/
theorem beta_consts (h1 : O.le K.zero K.one) (h β : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (hβ : O.le K.zero β) (hβ0 : O.le (K.mul β (pwR K (two K) 103)) K.one) :
    let ε := K.mul (K.mul (two K) (two K)) β
    let m := K.add K.one (K.neg ε)
    O.le K.zero ε ∧ O.le (K.mul ε (pwR K (two K) 101)) K.one ∧ O.le h m := by
  intro ε m
  have t0 : O.le K.zero (two K) := by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have t1 : O.le K.one (two K) := by have := O.add_le_add _ _ _ _ (O.le_refl K.one) h1; rw [DetChain.add_zero'] at this; exact this
  have e0 : O.le K.zero ε := O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 t0) hβ
  have eq1 : K.mul ε (pwR K (two K) 101) = K.mul β (pwR K (two K) 103) := by
    show K.mul (K.mul (K.mul (two K) (two K)) β) (pwR K (two K) 101) = K.mul β (K.mul (K.mul (pwR K (two K) 101) (two K)) (two K))
    lib_ring
  refine ⟨e0, by rw [eq1]; exact hβ0, ?_⟩
  -- 4β ≤ ½: from 2^{103} β ≤ 1 and 2^{100} ≥ 1, 8β ≤ 1
  have g := pw_ge_one K O h1 _ t1 100
  have s := O.mul_le_mul_right _ _ _ g (O.mul_nonneg _ _ hβ (O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 t0) t0))
  rw [K.one_mul] at s
  have eq2 : K.mul (pwR K (two K) 100) (K.mul β (K.mul (K.mul (two K) (two K)) (two K))) = K.mul β (pwR K (two K) 103) := by
    show _ = K.mul β (K.mul (K.mul (K.mul (pwR K (two K) 100) (two K)) (two K)) (two K))
    lib_ring
  rw [eq2] at s
  have b8 := O.le_trans _ _ _ s hβ0
  -- h ≤ 1 − 4β  ⇔  4β + h ≤ 1 ; 8β ≤ 1 = h + h  ⇒ 4β ≤ h
  have e8 : K.mul β (K.mul (K.mul (two K) (two K)) (two K)) = K.add ε ε := by
    show K.mul β (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one))
      = K.add (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) β) (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) β)
    lib_ring
  rw [e8, ← hh] at b8
  -- multiply ε + ε ≤ h + h by h: ε (h + h) ≤ h (h + h), i.e. ε ≤ h
  have b4 : O.le ε h := by
    have mm := O.mul_le_mul_right _ _ _ b8 h0
    have l1 : K.mul (K.add ε ε) h = K.mul ε (K.add h h) := by lib_ring
    have l2 : K.mul (K.add h h) h = K.mul h (K.add h h) := by lib_ring
    rw [l1, l2, hh, K.mul_comm ε K.one, K.one_mul, K.mul_comm h K.one, K.one_mul] at mm
    exact mm
  have := O.add_le_add _ _ _ _ b4 (O.le_refl (K.add h (K.neg ε)))
  have l3 : K.add ε (K.add h (K.neg ε)) = h := by lib_ring
  have l4 : K.add h (K.add h (K.neg ε)) = K.add (K.add h h) (K.neg ε) := by lib_ring
  rw [l3, l4, hh] at this
  exact this

open GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Dup DupAlg AreaG Join Reach
  HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist in
/-- **The 4D SU(2) strong-coupling mass gap with explicit constants:** for ε ≤ 2^{−101} (e.g. the Wilson action at
  β ≤ 2^{−103}, beta_consts), every finite set of plaquettes of Z⁴ has
  −B Z₁² ≤ 2(Z_{pq}Z₁ − Z_pZ_q) ≤ B Z₁², B = (2K₁)²(κ²)^ŝ 2^ŝ (½)^R, for dist_∞(p, q) > R + 1. -/
theorem gap_4d {G : Type} {L : Nat} (H : Haar K O G L) (DH : DupHaar K O H) (h1 : O.le K.zero K.one)
    (h10 : K.one ≠ K.zero)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid 4 p) (p0 q0 : Pq) (hpq : disjN (vec LL p0) (vec LL q0))
    (f : Nat → List G → R) (Up Uq : List G → R) (c0 m κ ε K1 h : R) (Rr : Nat)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f i)) (hUp : depOn ((vec LL p0).map nzb) Up)
    (hUq : depOn ((vec LL q0).map nzb) Uq)
    (hfaG : ∀ i, H.adm (f i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i x, O.le m (K.add c0 (f i x))) (hw1 : ∀ i x, O.le (K.add c0 (f i x)) K.one)
    (he : O.le K.zero ε) (hf : ∀ i x, O.le (K.neg ε) (f i x) ∧ O.le (f i x) ε)
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
    (hh : K.add h h = K.one) (h0 : O.le K.zero h) (hmh : O.le h m)
    (hε : O.le (K.mul ε (pwR K (two K) 101)) K.one)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1) (M : List Bool) (hM : M.length = Pn.length) :
    let w : Nat → List G → R := fun i x => K.add c0 (f i x)
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let s := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) s))
      (K.mul (pwR K (K.add K.one K.one) s) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one)))) := by
  have hκ0 : O.le K.zero κ := O.le_trans _ _ _ h1 hκ1
  have sm := small_4d K O h1 h ε κ m hh h0 he hε hκ0 hκm hmh
  have hu1 : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  exact GapZd.gap_Zd K O H DH h1 h10 4 LL hLL hL Pn hnd hv p0 q0 hpq f Up Uq c0 m κ ε K1 h (pwR K h 32) K.one Rr
    hfd hUp hUq hfaG hUpa hUqa hc0 hc1 hm hm1 hκ1 hκm hw hw1 he hf hK1 hUpb hUqb h0 hu1
    (AreaLower.pw_nn K O h h0 h1 32) h1 sm.1 sm.2 hdist M hM

open GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Dup DupAlg AreaG Join Reach
  HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist in
/-- **The 4D SU(2) strong-coupling area law with explicit constants:** for ε ≤ 2^{−101} and every polymer of fewer than
  m_A plaquettes having zero weight (center charge: m_A = RT for an R × T loop, CenterExp/RectLoop),
  −B Z₀ ≤ Z_W ≤ B Z₀ with B = K_χ κ^s 2^s (½)^{m_A}, on every finite set of plaquettes of Z⁴. -/
theorem area_4d {G : Type} {L : Nat} (H : Haar K O G L) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid 4 p) (n : List Nat) (hn : n.length = L)
    (f : Nat → List G → R) (χ : List G → R) (c0 m κ ε Kχ h : R) (mA : Nat)
    (hχd : depOn (n.map nzb) χ) (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f i)) (hfa : ∀ i, H.adm (f i))
    (hχa : H.adm χ)
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i x, O.le m (K.add c0 (f i x))) (hw1 : ∀ i x, O.le (K.add c0 (f i x)) K.one)
    (he : O.le K.zero ε) (hf : ∀ i x, O.le (K.neg ε) (f i x) ∧ O.le (f i x) ε)
    (hK : O.le K.zero Kχ) (hχ : ∀ x, O.le (K.neg Kχ) (χ x) ∧ O.le (χ x) Kχ)
    (hh : K.add h h = K.one) (h0 : O.le K.zero h) (hmh : O.le h m)
    (hε : O.le (K.mul ε (pwR K (two K) 101)) K.one)
    (hvan : ∀ A : List Bool, A.length = (Pn.map (vec LL)).length → clS (fun q => touch q n) (Pn.map (vec LL)) A = A →
      cnt A < mA → aWH K O H f χ A = K.zero)
    (M : List Bool) (hM : M.length = (Pn.map (vec LL)).length) :
    let P := Pn.map (vec LL)
    let B := K.mul (K.mul Kχ (pwR K κ (cnt (P.map (fun q => touch q n)))))
      (K.mul (pwR K (K.add K.one K.one) (cnt (P.map (fun q => touch q n)))) (pwR K h mA))
    O.le (K.neg (K.mul B (Z0H K O H f c0 M))) (ZWH K O H f χ c0 M) ∧
      O.le (ZWH K O H f χ c0 M) (K.mul B (Z0H K O H f c0 M)) := by
  intro P B
  have hκ0 : O.le K.zero κ := O.le_trans _ _ _ h1 hκ1
  have sm := small_4d K O h1 h ε κ m hh h0 he hε hκ0 hκm hmh
  have hu1 : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  -- ε κ^{33} ≤ (2ε + ε²)(κ²)^{33}
  have kk : O.le κ (K.mul κ κ) := by
    have := O.mul_le_mul_right _ _ _ hκ1 hκ0; rw [K.one_mul] at this; exact this
  have p1 := pw_mono K O h1 κ (K.mul κ κ) hκ0 kk (4 * (2 * 4) + 1)
  have e2 : O.le ε (K.add (K.add ε ε) (K.mul ε ε)) := by
    have a := O.add_le_add _ _ _ _ (O.le_refl ε) he
    rw [DetChain.add_zero'] at a
    have b := O.add_le_add _ _ _ _ a (O.mul_nonneg _ _ he he)
    rw [DetChain.add_zero'] at b
    exact b
  have q1 := O.mul_le_mul_right _ _ _ e2 (AreaLower.pw_nn K O κ hκ0 h1 (4 * (2 * 4) + 1))
  have q2 := O.mul_le_mul_right _ _ _ p1 (O.le_trans _ _ _ he e2)
  rw [K.mul_comm (pwR K κ _), K.mul_comm (pwR K (K.mul κ κ) _)] at q2
  have hsmall := O.le_trans _ _ _ (O.le_trans _ _ _ q1 q2) sm.1
  have hlenP : P.length = Pn.length := StripAxial.len_map_g _ _
  have hvl : ∀ p, (vec LL p).length = L := fun p => (StripAxial.len_map_g _ LL).trans hL
  exact area_H K O H h1 h10 P n f χ c0 m κ ε Kχ h (pwR K h 32) K.one (4 * (2 * 4)) mA
    (fun i hi => by rw [nthL_map LL Pn i (hlenP ▸ hi)]; exact hvl _) hn hχd hfd hfa hχa hc0 hc1 hm hm1 hκ1 hκm hw hw1
    he hf hK hχ h0 hu1 (AreaLower.pw_nn K O h h0 h1 32) h1
    (fun r hr => by
      obtain ⟨p, hp, e⟩ := HaarFin.memL_map' (vec LL) r Pn hr
      rw [e]; exact deg_Zd 4 LL hLL Pn hnd hv p)
    hsmall sm.2 hvan M hM

end SU2Strong4D

#print axioms SU2Strong4D.small_4d
#print axioms SU2Strong4D.beta_consts
#print axioms SU2Strong4D.gap_4d
#print axioms SU2Strong4D.area_4d
