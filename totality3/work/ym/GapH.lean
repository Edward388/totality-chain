/-
  ym/GapH — T45, cycle 65 (compact groups with a Haar structure and its duplicate, any dimension): exponential
  clustering at strong coupling, uniform in the volume — GapG.gap_G over Haar.
    gap_H     −B Z₁² ≤ 2 (Z_{U_pU_q} Z₁ − Z_{U_p} Z_{U_q}) ≤ B Z₁²,   B = (2K₁)² κ̂^ŝ (1+y)^ŝ u^R
  For SU(2): the strong-coupling mass gap (clustering of plaquette correlations with rate −ln u per closure step) in
  every dimension, uniformly in the volume, given the cited Haar measure (H0) and its product (DupHaar).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.DupAlgH
import ym.GapG

namespace GapH

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : Haar K O G L)

theorem gap_H (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : List (List Nat)) (hP : ∀ i, i < P.length → (nthL P i).length = L)
    (p q : List Nat) (hpL : p.length = L) (hqL : q.length = L) (hpq : disjN p q)
    (f : Nat → List G → R) (Up Uq : List G → R) (c0 m κ ε K1 u x y : R) (Dg Rr : Nat)
    (hfd : ∀ i, depOn (spP L P i) (f i)) (hUp : depOn (p.map nzb) Up) (hUq : depOn (q.map nzb) Uq)
    (hfaG : ∀ i, H.adm (f i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i x, O.le m (K.add c0 (f i x))) (hw1 : ∀ i x, O.le (K.add c0 (f i x)) K.one)
    (he : O.le K.zero ε) (hf : ∀ i x, O.le (K.neg ε) (f i x) ∧ O.le (f i x) ε)
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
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
  -- constants
  have hb1 : ∀ i x', O.le (K.neg K.one) (K.add c0 (f i x')) ∧ O.le (K.add c0 (f i x')) K.one := fun i x' =>
    bnd_unit K O h1 _ (O.le_trans _ _ _ hm (hw i x')) (hw1 i x')
  have hc0b := bnd_unit K O h1 c0 hc0 hc1
  have hfh : ∀ i yy, O.le (K.neg (K.add (K.add ε ε) (K.mul ε ε))) (fh i yy) ∧ O.le (fh i yy) (K.add (K.add ε ε) (K.mul ε ε)) := by
    intro i yy
    have a1 := bnd_mul K O _ _ _ _ h1 he hc0b (hf i (fstL yy))
    have a2 := bnd_mul K O _ _ _ _ h1 he hc0b (hf i (sndL yy))
    have a3 := bnd_mul K O _ _ _ _ he he (hf i (fstL yy)) (hf i (sndL yy))
    rw [K.one_mul] at a1 a2
    exact bnd_add K O _ _ _ _ (bnd_add K O _ _ _ _ a1 a2) a3
  have hwh : ∀ i yy, O.le (K.mul m m) (K.add (K.mul c0 c0) (fh i yy)) := fun i yy => by
    rw [whd]; exact Gap.mul_le_mul4 K O _ _ _ _ hm hm (O.le_trans _ _ _ hm (hw i _)) (hw i _) (hw i _)
  have hwh1 : ∀ i yy, O.le (K.add (K.mul c0 c0) (fh i yy)) K.one := fun i yy => by
    rw [whd]
    have := Gap.mul_le_mul4 K O _ _ _ _ (O.le_trans _ _ _ hm (hw i (fstL yy))) (O.le_trans _ _ _ hm (hw i (sndL yy))) h1
      (hw1 i _) (hw1 i _)
    rw [K.one_mul] at this; exact this
  have hκm' : K.mul (K.mul κ κ) (K.mul m m) = K.one := by
    rw [K.mul_assoc, ← K.mul_assoc κ m m, K.mul_comm κ m, K.mul_assoc m κ m, hκm, K.mul_comm m K.one, K.one_mul, hκm]
  have hFpb : ∀ yy, O.le (K.neg (K.add K1 K1)) (Fp yy) ∧ O.le (Fp yy) (K.add K1 K1) := fun yy =>
    bnd_add K O _ _ _ _ (hUpb _) (bnd_neg K O _ _ (hUpb _))
  have hFqb : ∀ yy, O.le (K.neg (K.add K1 K1)) (Fq yy) ∧ O.le (Fq yy) (K.add K1 K1) := fun yy =>
    bnd_add K O _ _ _ _ (hUqb _) (bnd_neg K O _ _ (hUqb _))
  have hK2 : O.le K.zero (K.add K1 K1) := by have := O.add_le_add _ _ _ _ hK1 hK1; rw [K.zero_add] at this; exact this
  have hχb : ∀ yy, O.le (K.neg (K.mul (K.add K1 K1) (K.add K1 K1))) (χh yy) ∧ O.le (χh yy) (K.mul (K.add K1 K1) (K.add K1 K1)) :=
    fun yy => bnd_mul K O _ _ _ _ hK2 hK2 (hFpb yy) (hFqb yy)
  have he2 : O.le K.zero (K.add (K.add ε ε) (K.mul ε ε)) := by
    have a := O.add_le_add _ _ _ _ he he; rw [K.zero_add] at a
    have b := O.add_le_add _ _ _ _ a (O.mul_nonneg _ _ he he); rw [K.zero_add] at b; exact b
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
  -- area_G in the duplicated system
  have ag := area_H K O DH.H2 h1 h10 P (zadd p q) fh χh (K.mul c0 c0) (K.mul m m) (K.mul κ κ)
    (K.add (K.add ε ε) (K.mul ε ε)) (K.mul (K.add K1 K1) (K.add K1 K1)) u x y Dg Rr hP hnL hχd hfd' hfaH hχad
    (O.mul_nonneg _ _ hc0 hc0) (by have := Gap.mul_le_mul4 K O _ _ _ _ hc0 hc0 h1 hc1 hc1; rw [K.one_mul] at this; exact this)
    (O.mul_nonneg _ _ hm hm) (by have := Gap.mul_le_mul4 K O _ _ _ _ hm hm h1 hm1 hm1; rw [K.one_mul] at this; exact this)
    (GPerm.one_le_mul K O _ _ hκ1 hκ1 h1) hκm' hwh hwh1 he2 hfh
    (O.mul_nonneg _ _ hK2 hK2) hχb hu0 hu1 hx hy hdeg hsmall hxy hvan M hM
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

end GapH

#print axioms GapH.gap_H
