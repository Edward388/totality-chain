/-
  ym/GapHC — T45C-g1 step 8: ym/GapH over a certified Haar structure (ym/HaarSOS.HaarC), so the strong-coupling
  clustering bound holds for every gauge group whose Haar integral is only known to be positive on certified
  functions (sums of squares modulo the ideal of the group), not pointwise.
    cert_fh    certified bounds −E ≤ c0 f(x) + c0 f(x′) + f(x) f(x′) ≤ E, E = 2ε + ε², from certified |f| ≤ ε
    cert_ww    certified lower bound w(x) w(x′) ≥ m², from certified w ≥ m
    cert_dif   certified bounds |U(x) − U(x′)| ≤ 2K₁, from certified |U| ≤ K₁
    gap_HC     −B Z₁² ≤ 2 (Z_{U_pU_q} Z₁ − Z_{U_p} Z_{U_q}) ≤ B Z₁²,   B = (2K₁)² κ̂^ŝ (1+y)^ŝ u^R
  Same proof as ym/GapH: the duplicated system (ym/DupHC) and the certified area law (ym/AreaC.area_C), with every
  pointwise bound of GapH replaced by a certificate that the duplicate inherits (DupHaar.lift_cert_fst/snd).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.DupAlgHC
import ym.AreaC
import ym.GapG

namespace GapHC

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarSOS HaarPolyC AreaC DupHC DupAlgHC GapG

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- certified bounds of the doubled weight fluctuation c0 f1 + c0 f2 + f1 f2 -/
theorem cert_fh {G' : Type} {L' : Nat} (H' : HaarC K O G' L') (c0 ε : R) (f1 f2 : List G' → R)
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (he : O.le K.zero ε)
    (a1 : H'.Cert (fun c => K.add ε (K.neg (f1 c)))) (a2 : H'.Cert (fun c => K.add ε (f1 c)))
    (b1 : H'.Cert (fun c => K.add ε (K.neg (f2 c)))) (b2 : H'.Cert (fun c => K.add ε (f2 c))) :
    H'.Cert (fun c => K.add (K.add (K.add ε ε) (K.mul ε ε))
      (K.neg (K.add (K.add (K.mul c0 (f1 c)) (K.mul c0 (f2 c))) (K.mul (f1 c) (f2 c))))) ∧
    H'.Cert (fun c => K.add (K.add (K.add ε ε) (K.mul ε ε))
      (K.add (K.add (K.mul c0 (f1 c)) (K.mul c0 (f2 c))) (K.mul (f1 c) (f2 c)))) := by
  have pp := ProdSOS.cert_bnd_mul K O H' (fun _ => ε) f1 (fun _ => ε) f2 a1 a2 b1 b2
  have hd : O.le K.zero (K.add K.one (K.neg c0)) := by
    have := O.add_le_add _ _ _ _ hc1 (O.le_refl (K.neg c0))
    rw [K.add_neg] at this
    exact this
  have hq := O.mul_nonneg _ _ hd he
  have hq2 : O.le K.zero (K.add (K.mul (K.add K.one (K.neg c0)) ε) (K.mul (K.add K.one (K.neg c0)) ε)) := by
    have := O.add_le_add _ _ _ _ hq hq
    rw [K.zero_add] at this
    exact this
  constructor
  · refine H'.cert_ext _ _ (fun c => ?_) (H'.cert_add _ _ (H'.cert_add _ _
      (H'.cert_add _ _ (H'.cert_mul _ _ (H'.cert_const c0 hc0) a1) (H'.cert_mul _ _ (H'.cert_const c0 hc0) b1))
      (H'.cert_const _ hq2)) pp.1)
    show K.add (K.add (K.add (K.mul c0 (K.add ε (K.neg (f1 c)))) (K.mul c0 (K.add ε (K.neg (f2 c)))))
        (K.add (K.mul (K.add K.one (K.neg c0)) ε) (K.mul (K.add K.one (K.neg c0)) ε)))
        (K.add (K.mul ε ε) (K.neg (K.mul (f1 c) (f2 c)))) =
      K.add (K.add (K.add ε ε) (K.mul ε ε)) (K.neg (K.add (K.add (K.mul c0 (f1 c)) (K.mul c0 (f2 c))) (K.mul (f1 c) (f2 c))))
    generalize f1 c = X; generalize f2 c = Y
    lib_ring
  · refine H'.cert_ext _ _ (fun c => ?_) (H'.cert_add _ _ (H'.cert_add _ _
      (H'.cert_add _ _ (H'.cert_mul _ _ (H'.cert_const c0 hc0) a2) (H'.cert_mul _ _ (H'.cert_const c0 hc0) b2))
      (H'.cert_const _ hq2)) pp.2)
    show K.add (K.add (K.add (K.mul c0 (K.add ε (f1 c))) (K.mul c0 (K.add ε (f2 c))))
        (K.add (K.mul (K.add K.one (K.neg c0)) ε) (K.mul (K.add K.one (K.neg c0)) ε)))
        (K.add (K.mul ε ε) (K.mul (f1 c) (f2 c))) =
      K.add (K.add (K.add ε ε) (K.mul ε ε)) (K.add (K.add (K.mul c0 (f1 c)) (K.mul c0 (f2 c))) (K.mul (f1 c) (f2 c)))
    generalize f1 c = X; generalize f2 c = Y
    lib_ring

/-- certified lower bound of a product of two weights -/
theorem cert_ww {G' : Type} {L' : Nat} (H' : HaarC K O G' L') (g1 g2 : List G' → R) (m : R) (hm : O.le K.zero m)
    (h1 : H'.Cert (fun c => K.add (g1 c) (K.neg m))) (h2 : H'.Cert (fun c => K.add (g2 c) (K.neg m))) :
    H'.Cert (fun c => K.add (K.mul (g1 c) (g2 c)) (K.neg (K.mul m m))) := by
  have g2c := ProdSOS.cert_of_sub K O H' g2 m hm h2
  refine H'.cert_ext _ _ (fun c => ?_) (H'.cert_add _ _ (H'.cert_mul _ _ h1 g2c) (H'.cert_mul _ _ (H'.cert_const m hm) h2))
  show K.add (K.mul (K.add (g1 c) (K.neg m)) (g2 c)) (K.mul m (K.add (g2 c) (K.neg m))) =
    K.add (K.mul (g1 c) (g2 c)) (K.neg (K.mul m m))
  generalize g1 c = X; generalize g2 c = Y
  lib_ring

/-- certified bounds of a difference: |U1 − U2| ≤ 2 K1 -/
theorem cert_dif {G' : Type} {L' : Nat} (H' : HaarC K O G' L') (U1 U2 : List G' → R) (k : R)
    (a1 : H'.Cert (fun c => K.add k (K.neg (U1 c)))) (a2 : H'.Cert (fun c => K.add k (U1 c)))
    (b1 : H'.Cert (fun c => K.add k (K.neg (U2 c)))) (b2 : H'.Cert (fun c => K.add k (U2 c))) :
    H'.Cert (fun c => K.add (K.add k k) (K.neg (K.add (U1 c) (K.neg (U2 c))))) ∧
      H'.Cert (fun c => K.add (K.add k k) (K.add (U1 c) (K.neg (U2 c)))) := by
  constructor
  · refine H'.cert_ext _ _ (fun c => ?_) (H'.cert_add _ _ a1 b2)
    show K.add (K.add k (K.neg (U1 c))) (K.add k (U2 c)) = K.add (K.add k k) (K.neg (K.add (U1 c) (K.neg (U2 c))))
    generalize U1 c = X; generalize U2 c = Y
    lib_ring
  · refine H'.cert_ext _ _ (fun c => ?_) (H'.cert_add _ _ a2 b1)
    show K.add (K.add k (U1 c)) (K.add k (K.neg (U2 c))) = K.add (K.add k k) (K.add (U1 c) (K.neg (U2 c)))
    generalize U1 c = X; generalize U2 c = Y
    lib_ring

variable {G : Type} {L : Nat} (H : HaarC K O G L)

/-- **strong-coupling clustering over a certified Haar structure** (ym/GapH.gap_H with certified bounds) -/
theorem gap_HC (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : List (List Nat))
    (hP : ∀ i, i < P.length → (nthL P i).length = L)
    (p q : List Nat) (hpL : p.length = L) (hqL : q.length = L) (hpq : disjN p q)
    (f : Nat → List G → R) (Up Uq : List G → R) (c0 m κ ε K1 u x y : R) (Dg Rr : Nat)
    (hfd : ∀ i, depOn (spP L P i) (f i)) (hUp : depOn (p.map nzb) Up) (hUq : depOn (q.map nzb) Uq)
    (hfaG : ∀ i, H.adm (f i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i, H.Cert (fun c => K.add (K.add c0 (f i c)) (K.neg m)))
    (he : O.le K.zero ε) (hf1 : ∀ i, H.Cert (fun c => K.add ε (K.neg (f i c))))
    (hf2 : ∀ i, H.Cert (fun c => K.add ε (f i c)))
    (hK1 : O.le K.zero K1)
    (hUp1 : H.Cert (fun c => K.add K1 (K.neg (Up c)))) (hUp2 : H.Cert (fun c => K.add K1 (Up c)))
    (hUq1 : H.Cert (fun c => K.add K1 (K.neg (Uq c)))) (hUq2 : H.Cert (fun c => K.add K1 (Uq c)))
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hdeg : ∀ r, memL r P → cnt (P.map (fun q' => touch q' r)) ≤ Dg)
    (hsmall : O.le (K.mul (K.add (K.add ε ε) (K.mul ε ε)) (pwR K (K.mul κ κ) (Dg + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) Dg)) y)
    (hfar : ∀ i, i < P.length → nthB (ball (fun r => touch r p) P Rr) i = true → touch (nthL P i) q = false)
    (M : List Bool) (hM : M.length = P.length) :
    let w : Nat → List G → R := fun i x => K.add c0 (f i x)
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let s := cnt (P.map (fun r => touch r (zadd p q)))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) s))
      (K.mul (pwR K (K.add K.one y) s) (pwR K u Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one)))) := by
  intro w Dd s B
  let fh : Nat → List (G × G) → R := fun i yy =>
    K.add (K.add (K.mul c0 (f i (fstL yy))) (K.mul c0 (f i (sndL yy)))) (K.mul (f i (fstL yy)) (f i (sndL yy)))
  let Fp : List (G × G) → R := fun yy => K.add (Up (fstL yy)) (K.neg (Up (sndL yy)))
  let Fq : List (G × G) → R := fun yy => K.add (Uq (fstL yy)) (K.neg (Uq (sndL yy)))
  let χh : List (G × G) → R := fun yy => K.mul (Fp yy) (Fq yy)
  have whd : ∀ i yy, K.add (K.mul c0 c0) (fh i yy) = What K w i yy := fun i yy => wid K c0 _ _
  -- dependence
  have hfd' : ∀ i, depOn (spP L P i) (fh i) := fun i =>
    depOn_add K _ _ _ (depOn_add K _ _ _
      (depOn_mul' K _ (fun _ => c0) _ (depOn_const _ _) (dep_fst _ _ (hfd i)))
      (depOn_mul' K _ (fun _ => c0) _ (depOn_const _ _) (dep_snd _ _ (hfd i))))
      (depOn_mul' K _ _ _ (dep_fst _ _ (hfd i)) (dep_snd _ _ (hfd i)))
  have hFp : depOn (p.map nzb) Fp := depOn_add K _ _ _ (dep_fst _ _ hUp) (depOn_neg K _ _ (dep_snd _ _ hUp))
  have hFq : depOn (q.map nzb) Fq := depOn_add K _ _ _ (dep_fst _ _ hUq) (depOn_neg K _ _ (dep_snd _ _ hUq))
  have hpn : (p.map nzb).length = (q.map nzb).length := (len_map' p).trans (hpL.trans (hqL.symm.trans (len_map' q).symm))
  have hχd : depOn ((zadd p q).map nzb) χh :=
    depOn_mono _ _ χh (supp_zadd p q (hpL.trans hqL.symm)) (depOn_mul K _ _ Fp Fq hpn hFp hFq)
  have hnL : (zadd p q).length = L := (AreaLower.len_zadd_le p q (by rw [hpL, hqL]; exact Nat.le_refl _)).trans hpL
  -- symmetry
  have hfs : ∀ i yy, fh i (swapL yy) = fh i yy := fun i yy => by
    show K.add (K.add (K.mul c0 (f i (fstL (swapL yy)))) (K.mul c0 (f i (sndL (swapL yy))))) (K.mul (f i (fstL (swapL yy))) (f i (sndL (swapL yy)))) = _
    rw [fst_swap, snd_swap, K.add_comm (K.mul c0 (f i (sndL yy))), K.mul_comm (f i (sndL yy))]
  have hFpa : ∀ yy, Fp (swapL yy) = K.neg (Fp yy) := fun yy => by
    show K.add (Up (fstL (swapL yy))) (K.neg (Up (sndL (swapL yy)))) = K.neg (K.add (Up (fstL yy)) (K.neg (Up (sndL yy))))
    rw [fst_swap, snd_swap, neg_add' K, neg_neg' K, K.add_comm]
  have hfaH : ∀ i, DH.H2.adm (fh i) := fun i =>
    DH.H2.adm_add _ _ (DH.H2.adm_add _ _ (DH.H2.adm_mul _ _ (DH.H2.adm_const c0) (DH.lift_fst _ (hfaG i)))
      (DH.H2.adm_mul _ _ (DH.H2.adm_const c0) (DH.lift_snd _ (hfaG i))))
      (DH.H2.adm_mul _ _ (DH.lift_fst _ (hfaG i)) (DH.lift_snd _ (hfaG i)))
  have hFpad : DH.H2.adm Fp := DH.H2.adm_add _ _ (DH.lift_fst _ hUpa) (DH.H2.adm_neg _ (DH.lift_snd _ hUpa))
  have hFqad : DH.H2.adm Fq := DH.H2.adm_add _ _ (DH.lift_fst _ hUqa) (DH.H2.adm_neg _ (DH.lift_snd _ hUqa))
  have hχad : DH.H2.adm χh := DH.H2.adm_mul _ _ hFpad hFqad
  -- certificates in the doubled system
  have cfh : ∀ i, DH.H2.Cert (fun c => K.add (K.add (K.add ε ε) (K.mul ε ε)) (K.neg (fh i c))) ∧
      DH.H2.Cert (fun c => K.add (K.add (K.add ε ε) (K.mul ε ε)) (fh i c)) := fun i =>
    cert_fh K O DH.H2 c0 ε (fun yy => f i (fstL yy)) (fun yy => f i (sndL yy)) hc0 hc1 he
      (DH.lift_cert_fst (fun c => K.add ε (K.neg (f i c))) (hf1 i)) (DH.lift_cert_fst (fun c => K.add ε (f i c)) (hf2 i))
      (DH.lift_cert_snd (fun c => K.add ε (K.neg (f i c))) (hf1 i)) (DH.lift_cert_snd (fun c => K.add ε (f i c)) (hf2 i))
  have cwh : ∀ i, DH.H2.Cert (fun c => K.add (K.add (K.mul c0 c0) (fh i c)) (K.neg (K.mul m m))) := fun i => by
    refine DH.H2.cert_ext _ _ (fun c => ?_) (cert_ww K O DH.H2 (fun yy => K.add c0 (f i (fstL yy)))
      (fun yy => K.add c0 (f i (sndL yy))) m hm
      (DH.lift_cert_fst (fun c => K.add (K.add c0 (f i c)) (K.neg m)) (hw i))
      (DH.lift_cert_snd (fun c => K.add (K.add c0 (f i c)) (K.neg m)) (hw i)))
    show K.add (K.mul (K.add c0 (f i (fstL c))) (K.add c0 (f i (sndL c)))) (K.neg (K.mul m m)) =
      K.add (K.add (K.mul c0 c0) (K.add (K.add (K.mul c0 (f i (fstL c))) (K.mul c0 (f i (sndL c))))
        (K.mul (f i (fstL c)) (f i (sndL c))))) (K.neg (K.mul m m))
    generalize f i (fstL c) = X; generalize f i (sndL c) = Y
    lib_ring
  have cFp := cert_dif K O DH.H2 (fun yy => Up (fstL yy)) (fun yy => Up (sndL yy)) K1
    (DH.lift_cert_fst (fun c => K.add K1 (K.neg (Up c))) hUp1) (DH.lift_cert_fst (fun c => K.add K1 (Up c)) hUp2)
    (DH.lift_cert_snd (fun c => K.add K1 (K.neg (Up c))) hUp1) (DH.lift_cert_snd (fun c => K.add K1 (Up c)) hUp2)
  have cFq := cert_dif K O DH.H2 (fun yy => Uq (fstL yy)) (fun yy => Uq (sndL yy)) K1
    (DH.lift_cert_fst (fun c => K.add K1 (K.neg (Uq c))) hUq1) (DH.lift_cert_fst (fun c => K.add K1 (Uq c)) hUq2)
    (DH.lift_cert_snd (fun c => K.add K1 (K.neg (Uq c))) hUq1) (DH.lift_cert_snd (fun c => K.add K1 (Uq c)) hUq2)
  have cχ := ProdSOS.cert_bnd_mul K O DH.H2 (fun _ => K.add K1 K1) Fp (fun _ => K.add K1 K1) Fq
    cFp.1 cFp.2 cFq.1 cFq.2
  -- constants
  have hK2 : O.le K.zero (K.add K1 K1) := by have := O.add_le_add _ _ _ _ hK1 hK1; rw [K.zero_add] at this; exact this
  have he2 : O.le K.zero (K.add (K.add ε ε) (K.mul ε ε)) := by
    have a := O.add_le_add _ _ _ _ he he; rw [K.zero_add] at a
    have b := O.add_le_add _ _ _ _ a (O.mul_nonneg _ _ he he); rw [K.zero_add] at b; exact b
  have hκm' : K.mul (K.mul κ κ) (K.mul m m) = K.one := by
    rw [K.mul_assoc, ← K.mul_assoc κ m m, K.mul_comm κ m, K.mul_assoc m κ m, hκm, K.mul_comm m K.one, K.one_mul, hκm]
  -- vanishing of small polymers
  have hvan : ∀ A : List Bool, A.length = P.length → clS (fun r => touch r (zadd p q)) P A = A → cnt A < Rr →
      aWH K O DH.H2 fh χh A = K.zero := by
    intro A hA _ hsm
    refine vanish_join_H K O H DH h1 P hP p q hpL hqL hpq fh Fp Fq hfd' hFp hFq hfs hFpa hfaH hFpad hFqad A hA (fun i hi hcl => ?_)
    cases e : touch (nthL P i) q with
    | false => rfl
    | true =>
      exfalso
      let σp : List Nat → Bool := fun r => touch r p
      have hb : nthB (ball σp P Rr) i = false := by
        cases eb : nthB (ball σp P Rr) i
        · rfl
        · rw [hfar i hi eb] at e; exact absurd e Bool.noConfusion
      have hcl_len : (clS σp P A).length = P.length := cl_len (Vs σp P) P.length (hV σp P) A hA
      have hR := reach σp P (clS σp P A) hcl_len (cl_idem (Vs σp P) P.length (hV σp P) A hA) Rr i hcl hb
      have hle := leB_cnt _ _ (cl_le (Vs σp P) P.length (hV σp P) A hA)
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hsm (Nat.le_trans hR hle))
  -- the certified area law in the duplicated system
  have ag := area_C K O DH.H2 h1 h10 P (zadd p q) fh χh (K.mul c0 c0) (K.mul m m) (K.mul κ κ)
    (K.add (K.add ε ε) (K.mul ε ε)) (K.mul (K.add K1 K1) (K.add K1 K1)) u x y Dg Rr hP hnL hχd hfd' hfaH hχad
    (O.mul_nonneg _ _ hc0 hc0) (by have := Gap.mul_le_mul4 K O _ _ _ _ hc0 hc0 h1 hc1 hc1; rw [K.one_mul] at this; exact this)
    (O.mul_nonneg _ _ hm hm) (by have := Gap.mul_le_mul4 K O _ _ _ _ hm hm h1 hm1 hm1; rw [K.one_mul] at this; exact this)
    (GPerm.one_le_mul K O _ _ hκ1 hκ1 h1) hκm' cwh he2 (fun i => (cfh i).1) (fun i => (cfh i).2)
    (O.mul_nonneg _ _ hK2 hK2) cχ.1 cχ.2 hu0 hu1 hx hy hdeg hsmall hxy hvan M hM
  -- translate
  have hwa : ∀ i, H.adm (w i) := fun i => H.adm_add _ _ (H.adm_const c0) (hfaG i)
  have eZ0 : Z0H K O DH.H2 fh (K.mul c0 c0) M = K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one)) := by
    show DH.H2.I (prodW K (fun i yy => K.add (K.mul c0 c0) (fh i yy)) 0 M) = _
    rw [DH.H2.I_ext _ _ (fun yy => prodW_congr K _ _ whd yy 0 M)]
    exact Zdup0_H K O H DH w M hwa
  have eZW : ZWH K O DH.H2 fh χh (K.mul c0 c0) M = K.add Dd Dd := by
    show DH.H2.I (fun yy => K.mul (χh yy) (prodW K (fun i yy => K.add (K.mul c0 c0) (fh i yy)) 0 M yy)) = _
    rw [DH.H2.I_ext _ _ (fun yy => by rw [prodW_congr K _ _ whd yy 0 M])]
    exact ZdupW_H K O H DH w M hwa Up Uq hUpa hUqa
  have ag' := ag
  simp only at ag'
  rw [eZ0, eZW] at ag'
  exact ag'

end GapHC

#print axioms GapHC.cert_fh
#print axioms GapHC.cert_ww
#print axioms GapHC.cert_dif
#print axioms GapHC.gap_HC
