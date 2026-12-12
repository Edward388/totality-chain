/-
  ym/GapHE — T45C-g1 step 15: ym/GapHC over a code-indexed Haar structure (ym/HaarE): the strong-coupling
  clustering bound for every gauge group whose Haar integral is given on codes (polynomials) and is positive on
  certified codes (sums of squares modulo the ideal of the group).
    cert_fhE   certified bounds −E ≤ c0 f(x) + c0 f(x′) + f(x) f(x′) ≤ E, E = 2ε + ε², from certified |f| ≤ ε
    cert_wwE   certified lower bound w(x) w(x′) ≥ m², from certified w ≥ m
    cert_difE  certified bounds |U(x) − U(x′)| ≤ 2K₁, from certified |U| ≤ K₁
    gap_HE     −B Z₁² ≤ 2 (Z_{U_pU_q} Z₁ − Z_{U_p} Z_{U_q}) ≤ B Z₁²,   B = (2K₁)² κ̂^ŝ (1+y)^ŝ u^R
  Same proof as ym/GapHC: the duplicated system (ym/DupHE, ym/DupAlgHE) and the area law on codes (ym/AreaE.area_E).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.DupAlgHE
import ym.AreaE
import ym.GapG

namespace GapHE

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarE HaarPolyE ProdSOSE AreaE DupHE DupAlgHE GapG

/-- rewrite evaluations of codes, including the two lifts of a duplicated structure -/
macro "ev_norm2" : tactic => `(tactic| repeat (first | rw [HaarE.HaarE.ev_add] | rw [HaarE.HaarE.ev_mul] | rw [HaarE.HaarE.ev_neg] | rw [HaarE.HaarE.ev_const] | rw [DupHE.DupHaarE.ev_lf] | rw [DupHE.DupHaarE.ev_ls]))

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- certified bounds of the doubled weight fluctuation c0 f1 + c0 f2 + f1 f2 -/
theorem cert_fhE {G' : Type} {L' : Nat} (H' : HaarE K O G' L') (c0 ε : R) (f1 f2 : H'.A)
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (he : O.le K.zero ε)
    (a1 : H'.Cert (H'.add (H'.const ε) (H'.neg f1))) (a2 : H'.Cert (H'.add (H'.const ε) f1))
    (b1 : H'.Cert (H'.add (H'.const ε) (H'.neg f2))) (b2 : H'.Cert (H'.add (H'.const ε) f2)) :
    H'.Cert (H'.add (H'.const (K.add (K.add ε ε) (K.mul ε ε)))
      (H'.neg (H'.add (H'.add (H'.mul (H'.const c0) f1) (H'.mul (H'.const c0) f2)) (H'.mul f1 f2)))) ∧
    H'.Cert (H'.add (H'.const (K.add (K.add ε ε) (K.mul ε ε)))
      (H'.add (H'.add (H'.mul (H'.const c0) f1) (H'.mul (H'.const c0) f2)) (H'.mul f1 f2))) := by
  have pp := cert_bnd_mulE K O H' (H'.const ε) f1 (H'.const ε) f2 a1 a2 b1 b2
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
    ev_norm2
    generalize H'.ev f1 c = X; generalize H'.ev f2 c = Y
    lib_ring
  · refine H'.cert_ext _ _ (fun c => ?_) (H'.cert_add _ _ (H'.cert_add _ _
      (H'.cert_add _ _ (H'.cert_mul _ _ (H'.cert_const c0 hc0) a2) (H'.cert_mul _ _ (H'.cert_const c0 hc0) b2))
      (H'.cert_const _ hq2)) pp.2)
    ev_norm2
    generalize H'.ev f1 c = X; generalize H'.ev f2 c = Y
    lib_ring

/-- certified lower bound of a product of two weights -/
theorem cert_wwE {G' : Type} {L' : Nat} (H' : HaarE K O G' L') (g1 g2 : H'.A) (m : R) (hm : O.le K.zero m)
    (h1 : H'.Cert (H'.add g1 (H'.neg (H'.const m)))) (h2 : H'.Cert (H'.add g2 (H'.neg (H'.const m)))) :
    H'.Cert (H'.add (H'.mul g1 g2) (H'.neg (H'.const (K.mul m m)))) := by
  have g2c := cert_of_subE K O H' g2 m hm h2
  refine H'.cert_ext _ _ (fun c => ?_) (H'.cert_add _ _ (H'.cert_mul _ _ h1 g2c) (H'.cert_mul _ _ (H'.cert_const m hm) h2))
  ev_norm2
  generalize H'.ev g1 c = X; generalize H'.ev g2 c = Y
  lib_ring

/-- certified bounds of a difference: |U1 − U2| ≤ 2 K1 -/
theorem cert_difE {G' : Type} {L' : Nat} (H' : HaarE K O G' L') (U1 U2 : H'.A) (k : R)
    (a1 : H'.Cert (H'.add (H'.const k) (H'.neg U1))) (a2 : H'.Cert (H'.add (H'.const k) U1))
    (b1 : H'.Cert (H'.add (H'.const k) (H'.neg U2))) (b2 : H'.Cert (H'.add (H'.const k) U2)) :
    H'.Cert (H'.add (H'.const (K.add k k)) (H'.neg (H'.add U1 (H'.neg U2)))) ∧
      H'.Cert (H'.add (H'.const (K.add k k)) (H'.add U1 (H'.neg U2))) := by
  constructor
  · refine H'.cert_ext _ _ (fun c => ?_) (H'.cert_add _ _ a1 b2)
    ev_norm2
    generalize H'.ev U1 c = X; generalize H'.ev U2 c = Y
    lib_ring
  · refine H'.cert_ext _ _ (fun c => ?_) (H'.cert_add _ _ a2 b1)
    ev_norm2
    generalize H'.ev U1 c = X; generalize H'.ev U2 c = Y
    lib_ring

variable {G : Type} {L : Nat} (H : HaarE K O G L)

/-- **strong-coupling clustering over a code-indexed certified Haar structure** (ym/GapHC.gap_HC on codes) -/
theorem gap_HE (DH : DupHaarE K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : List (List Nat))
    (hP : ∀ i, i < P.length → (nthL P i).length = L)
    (p q : List Nat) (hpL : p.length = L) (hqL : q.length = L) (hpq : disjN p q)
    (f : Nat → H.A) (Up Uq : H.A) (c0 m κ ε K1 u x y : R) (Dg Rr : Nat)
    (hfd : ∀ i, depOn (spP L P i) (H.ev (f i))) (hUp : depOn (p.map nzb) (H.ev Up))
    (hUq : depOn (q.map nzb) (H.ev Uq))
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i, H.Cert (H.add (H.add (H.const c0) (f i)) (H.neg (H.const m))))
    (he : O.le K.zero ε) (hf1 : ∀ i, H.Cert (H.add (H.const ε) (H.neg (f i))))
    (hf2 : ∀ i, H.Cert (H.add (H.const ε) (f i)))
    (hK1 : O.le K.zero K1)
    (hUp1 : H.Cert (H.add (H.const K1) (H.neg Up))) (hUp2 : H.Cert (H.add (H.const K1) Up))
    (hUq1 : H.Cert (H.add (H.const K1) (H.neg Uq))) (hUq2 : H.Cert (H.add (H.const K1) Uq))
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hdeg : ∀ r, memL r P → cnt (P.map (fun q' => touch q' r)) ≤ Dg)
    (hsmall : O.le (K.mul (K.add (K.add ε ε) (K.mul ε ε)) (pwR K (K.mul κ κ) (Dg + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) Dg)) y)
    (hfar : ∀ i, i < P.length → nthB (ball (fun r => touch r p) P Rr) i = true → touch (nthL P i) q = false)
    (M : List Bool) (hM : M.length = P.length) :
    let w : Nat → H.A := wC K O H f c0
    let Dd := K.add (K.mul (ZxE K O H w M (H.mul Up Uq)) (ZxE K O H w M (H.const K.one)))
      (K.neg (K.mul (ZxE K O H w M Up) (ZxE K O H w M Uq)))
    let s := cnt (P.map (fun r => touch r (zadd p q)))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) s))
      (K.mul (pwR K (K.add K.one y) s) (pwR K u Rr))
    O.le (K.neg (K.mul B (K.mul (ZxE K O H w M (H.const K.one)) (ZxE K O H w M (H.const K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxE K O H w M (H.const K.one)) (ZxE K O H w M (H.const K.one)))) := by
  intro w Dd s B
  let fe : Nat → List G → R := fun i => H.ev (f i)
  let Upe : List G → R := H.ev Up
  let Uqe : List G → R := H.ev Uq
  let fh : Nat → DH.H2.A := fun i =>
    DH.H2.add (DH.H2.add (DH.H2.mul (DH.H2.const c0) (DH.lf (f i))) (DH.H2.mul (DH.H2.const c0) (DH.ls (f i))))
      (DH.H2.mul (DH.lf (f i)) (DH.ls (f i)))
  let Fp : DH.H2.A := DH.H2.add (DH.lf Up) (DH.H2.neg (DH.ls Up))
  let Fq : DH.H2.A := DH.H2.add (DH.lf Uq) (DH.H2.neg (DH.ls Uq))
  let χh : DH.H2.A := DH.H2.mul Fp Fq
  -- dependence
  have hfd' : ∀ i, depOn (spP L P i) (DH.H2.ev (fh i)) := fun i =>
    depOn_congr _ _ (fun yy => K.add (K.add (K.mul c0 (fe i (fstL yy))) (K.mul c0 (fe i (sndL yy))))
        (K.mul (fe i (fstL yy)) (fe i (sndL yy)))) (fun yy => by ev_norm2)
      (depOn_add K _ _ _ (depOn_add K _ _ _
        (depOn_mul' K _ (fun _ => c0) _ (depOn_const _ _) (dep_fst _ _ (hfd i)))
        (depOn_mul' K _ (fun _ => c0) _ (depOn_const _ _) (dep_snd _ _ (hfd i))))
        (depOn_mul' K _ _ _ (dep_fst _ _ (hfd i)) (dep_snd _ _ (hfd i))))
  have hFp : depOn (p.map nzb) (DH.H2.ev Fp) :=
    depOn_congr _ _ (fun yy => K.add (Upe (fstL yy)) (K.neg (Upe (sndL yy)))) (fun yy => by ev_norm2)
      (depOn_add K _ _ _ (dep_fst _ _ hUp) (depOn_neg K _ _ (dep_snd _ _ hUp)))
  have hFq : depOn (q.map nzb) (DH.H2.ev Fq) :=
    depOn_congr _ _ (fun yy => K.add (Uqe (fstL yy)) (K.neg (Uqe (sndL yy)))) (fun yy => by ev_norm2)
      (depOn_add K _ _ _ (dep_fst _ _ hUq) (depOn_neg K _ _ (dep_snd _ _ hUq)))
  have hpn : (p.map nzb).length = (q.map nzb).length := (len_map' p).trans (hpL.trans (hqL.symm.trans (len_map' q).symm))
  have hχd : depOn ((zadd p q).map nzb) (DH.H2.ev χh) :=
    depOn_mono _ _ _ (supp_zadd p q (hpL.trans hqL.symm))
      (depOn_congr _ _ (fun yy => K.mul (DH.H2.ev Fp yy) (DH.H2.ev Fq yy)) (fun yy => DH.H2.ev_mul _ _ _)
        (depOn_mul K _ _ _ _ hpn hFp hFq))
  have hnL : (zadd p q).length = L := (AreaLower.len_zadd_le p q (by rw [hpL, hqL]; exact Nat.le_refl _)).trans hpL
  -- symmetry
  have hfs : ∀ i yy, DH.H2.ev (fh i) (swapL yy) = DH.H2.ev (fh i) yy := fun i yy => by
    ev_norm2
    rw [fst_swap, snd_swap]
    generalize H.ev (f i) (fstL yy) = X; generalize H.ev (f i) (sndL yy) = Y
    lib_ring
  have hFpa : ∀ yy, DH.H2.ev Fp (swapL yy) = K.neg (DH.H2.ev Fp yy) := fun yy => by
    ev_norm2
    rw [fst_swap, snd_swap]
    generalize H.ev Up (fstL yy) = X; generalize H.ev Up (sndL yy) = Y
    lib_ring
  -- lifted certificates
  have Lf : ∀ (a : H.A) (X : DH.H2.A), H.Cert a → (∀ yy, DH.H2.ev X yy = H.ev a (fstL yy)) → DH.H2.Cert X :=
    fun a X h e => DH.H2.cert_ext _ _ (fun yy => by rw [DH.ev_lf, e]) (DH.lift_cert_fst a h)
  have Ls : ∀ (a : H.A) (X : DH.H2.A), H.Cert a → (∀ yy, DH.H2.ev X yy = H.ev a (sndL yy)) → DH.H2.Cert X :=
    fun a X h e => DH.H2.cert_ext _ _ (fun yy => by rw [DH.ev_ls, e]) (DH.lift_cert_snd a h)
  have cfh : ∀ i, DH.H2.Cert (DH.H2.add (DH.H2.const (K.add (K.add ε ε) (K.mul ε ε))) (DH.H2.neg (fh i))) ∧
      DH.H2.Cert (DH.H2.add (DH.H2.const (K.add (K.add ε ε) (K.mul ε ε))) (fh i)) := fun i =>
    cert_fhE K O DH.H2 c0 ε (DH.lf (f i)) (DH.ls (f i)) hc0 hc1 he
      (Lf _ _ (hf1 i) (fun yy => by ev_norm2)) (Lf _ _ (hf2 i) (fun yy => by ev_norm2))
      (Ls _ _ (hf1 i) (fun yy => by ev_norm2)) (Ls _ _ (hf2 i) (fun yy => by ev_norm2))
  have cwh : ∀ i, DH.H2.Cert (DH.H2.add (DH.H2.add (DH.H2.const (K.mul c0 c0)) (fh i)) (DH.H2.neg (DH.H2.const (K.mul m m)))) :=
    fun i => by
      refine DH.H2.cert_ext _ _ (fun yy => ?_) (cert_wwE K O DH.H2 (DH.lf (H.add (H.const c0) (f i))) (DH.ls (H.add (H.const c0) (f i))) m hm
        (Lf _ _ (hw i) (fun yy => by ev_norm2)) (Ls _ _ (hw i) (fun yy => by ev_norm2)))
      show DH.H2.ev (DH.H2.add (DH.H2.mul (DH.lf (H.add (H.const c0) (f i))) (DH.ls (H.add (H.const c0) (f i))))
        (DH.H2.neg (DH.H2.const (K.mul m m)))) yy = _
      ev_norm2
      generalize H.ev (f i) (fstL yy) = X; generalize H.ev (f i) (sndL yy) = Y
      lib_ring
  have cFp := cert_difE K O DH.H2 (DH.lf Up) (DH.ls Up) K1
    (Lf _ _ hUp1 (fun yy => by ev_norm2)) (Lf _ _ hUp2 (fun yy => by ev_norm2))
    (Ls _ _ hUp1 (fun yy => by ev_norm2)) (Ls _ _ hUp2 (fun yy => by ev_norm2))
  have cFq := cert_difE K O DH.H2 (DH.lf Uq) (DH.ls Uq) K1
    (Lf _ _ hUq1 (fun yy => by ev_norm2)) (Lf _ _ hUq2 (fun yy => by ev_norm2))
    (Ls _ _ hUq1 (fun yy => by ev_norm2)) (Ls _ _ hUq2 (fun yy => by ev_norm2))
  have cχ := cert_bnd_mulE K O DH.H2 (DH.H2.const (K.add K1 K1)) Fp (DH.H2.const (K.add K1 K1)) Fq
    cFp.1 cFp.2 cFq.1 cFq.2
  have cχ1 : DH.H2.Cert (DH.H2.add (DH.H2.const (K.mul (K.add K1 K1) (K.add K1 K1))) (DH.H2.neg χh)) :=
    DH.H2.cert_ext _ _ (fun yy => by ev_norm2) cχ.1
  have cχ2 : DH.H2.Cert (DH.H2.add (DH.H2.const (K.mul (K.add K1 K1) (K.add K1 K1))) χh) :=
    DH.H2.cert_ext _ _ (fun yy => by ev_norm2) cχ.2
  -- constants
  have hK2 : O.le K.zero (K.add K1 K1) := by have := O.add_le_add _ _ _ _ hK1 hK1; rw [K.zero_add] at this; exact this
  have he2 : O.le K.zero (K.add (K.add ε ε) (K.mul ε ε)) := by
    have a := O.add_le_add _ _ _ _ he he; rw [K.zero_add] at a
    have b := O.add_le_add _ _ _ _ a (O.mul_nonneg _ _ he he); rw [K.zero_add] at b; exact b
  have hκm' : K.mul (K.mul κ κ) (K.mul m m) = K.one := by
    rw [K.mul_assoc, ← K.mul_assoc κ m m, K.mul_comm κ m, K.mul_assoc m κ m, hκm, K.mul_comm m K.one, K.one_mul, hκm]
  -- vanishing of small polymers
  have hvan : ∀ A : List Bool, A.length = P.length → clS (fun r => touch r (zadd p q)) P A = A → cnt A < Rr →
      aWE K O DH.H2 fh χh A = K.zero := by
    intro A hA _ hsm
    refine vanish_joinE K O H DH h1 P hP p q hpL hqL hpq fh Fp Fq hfd' hFp hFq hfs hFpa A hA (fun i hi hcl => ?_)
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
  -- the area law on codes in the duplicated system
  have ag := area_E K O DH.H2 h1 h10 P (zadd p q) fh χh (K.mul c0 c0) (K.mul m m) (K.mul κ κ)
    (K.add (K.add ε ε) (K.mul ε ε)) (K.mul (K.add K1 K1) (K.add K1 K1)) u x y Dg Rr hP hnL hχd hfd'
    (O.mul_nonneg _ _ hc0 hc0) (by have := Gap.mul_le_mul4 K O _ _ _ _ hc0 hc0 h1 hc1 hc1; rw [K.one_mul] at this; exact this)
    (O.mul_nonneg _ _ hm hm) (by have := Gap.mul_le_mul4 K O _ _ _ _ hm hm h1 hm1 hm1; rw [K.one_mul] at this; exact this)
    (GPerm.one_le_mul K O _ _ hκ1 hκ1 h1) hκm' cwh he2 (fun i => (cfh i).1) (fun i => (cfh i).2)
    (O.mul_nonneg _ _ hK2 hK2) cχ1 cχ2 hu0 hu1 hx hy hdeg hsmall hxy hvan M hM
  -- translate
  have ePW : ∀ yy, DH.H2.ev (prodC K O DH.H2 (wC K O DH.H2 fh (K.mul c0 c0)) 0 M) yy =
      DH.H2.ev (prodC K O DH.H2 (WhC K O H DH w) 0 M) yy := fun yy => by
    rw [ev_prodC, ev_prodC]
    exact prodW_congr' K _ _ (fun i yy' => by
      show DH.H2.ev (DH.H2.add (DH.H2.const (K.mul c0 c0)) (fh i)) yy' =
        DH.H2.ev (DH.H2.mul (DH.lf (H.add (H.const c0) (f i))) (DH.ls (H.add (H.const c0) (f i)))) yy'
      ev_norm2
      generalize H.ev (f i) (fstL yy') = X; generalize H.ev (f i) (sndL yy') = Y
      lib_ring) yy 0 M
  have eZ0 : Z0E K O DH.H2 fh (K.mul c0 c0) M =
      K.mul (ZxE K O H w M (H.const K.one)) (ZxE K O H w M (H.const K.one)) := by
    show DH.H2.I (prodC K O DH.H2 (wC K O DH.H2 fh (K.mul c0 c0)) 0 M) = _
    rw [DH.H2.I_ext _ _ ePW]
    exact Zdup0E K O H DH w M
  have eZW : ZWE K O DH.H2 fh χh (K.mul c0 c0) M = K.add Dd Dd := by
    show DH.H2.I (DH.H2.mul χh (prodC K O DH.H2 (wC K O DH.H2 fh (K.mul c0 c0)) 0 M)) = _
    rw [DH.H2.I_ext _ (DH.H2.mul χh (prodC K O DH.H2 (WhC K O H DH w) 0 M))
      (fun yy => by rw [DH.H2.ev_mul χh, DH.H2.ev_mul χh, ePW])]
    exact ZdupWE K O H DH w M Up Uq
  have ag' := ag
  simp only at ag'
  rw [eZ0, eZW] at ag'
  exact ag'

end GapHE

#print axioms GapHE.cert_fhE
#print axioms GapHE.cert_wwE
#print axioms GapHE.cert_difE
#print axioms GapHE.gap_HE
