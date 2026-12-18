/-
  ym/GapFlow8 — T45, G78h: the volume-uniform gap of the Migdal–Kadanoff flow for β = 2t ≤ 8 (all characters,
  every list length M + 2 ≥ 72). After the certified ladder (LadderMain: 103 rungs) the flow is in RC(1/7); along the
  flow the ratio class sharpens (GapSig.sig: σ_{4+j} ≤ h²⁴ ≤ h¹⁶). The normalised flowed weight 1 :: a_j
  (a_j = flow coefficients 1, 2, … divided by coefficient 0) then lies in the cone Bd(h⁴) (RatioStep.RC_bd), and
  GapFlow.gap_of_cone gives the connected plaquette correlation bound at every step 103 + 4 + j.
  Lean 4 core only, no axioms.
-/
import ym.LadderMain
import ym.GapSig
import ym.GapFlow

namespace GapFlow8

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist
  SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- the normalised tail: coefficients 1, 2, … of X divided by coefficient 0 -/
def nrm (X : List R) : List R := lmap (fun k => K.mul (co K X (k + 1)) (F.inv (co K X 0))) 0 X.length

theorem co_nrm (X : List R) (k : Nat) : co K (nrm K O F X) k = K.mul (co K X (k + 1)) (F.inv (co K X 0)) := by
  unfold nrm
  cases Nat.lt_or_ge k X.length with
  | inl hl => rw [RatioStep.co_lmap K _ X.length 0 k hl, Nat.zero_add]
  | inr hg =>
    rw [RatioStep.co_lmap_ge K _ X.length 0 k hg, HeatLR.co_out K X (k + 1) (Nat.le_trans hg (Nat.le_succ k))]
    lib_ring

/-- **normalisation keeps the ratio class** -/
theorem nrm_RC (h1 : O.le K.zero K.one) (σ : R) (hσ : O.le K.zero σ) (X : List R) (hX : RatioStep.RC K O σ X)
    (hne : co K X 0 ≠ K.zero) : RatioStep.RC K O σ (K.one :: nrm K O F X) := by
  have i0 := F.inv_pos _ (hX.1 0) hne
  have e0 := F.mul_inv _ hne
  refine ⟨fun k => ?_, fun k => ?_⟩
  · cases k with
    | zero => exact h1
    | succ k => show O.le K.zero (co K (nrm K O F X) k); rw [co_nrm]; exact O.mul_nonneg _ _ (hX.1 _) i0
  · cases k with
    | zero =>
      show O.le (co K (nrm K O F X) 0) (K.mul σ K.one)
      rw [co_nrm]
      have u := O.mul_le_mul_right _ _ _ (hX.2 0) i0
      refine O.le_trans _ _ _ u (TripleE.le_of_eq' K O _ _ ?_)
      calc K.mul (K.mul σ (co K X 0)) (F.inv (co K X 0)) = K.mul σ (K.mul (co K X 0) (F.inv (co K X 0))) := by lib_ring
        _ = K.mul σ K.one := by rw [e0]
    | succ k =>
      show O.le (co K (nrm K O F X) (k + 1)) (K.mul σ (co K (nrm K O F X) k))
      rw [co_nrm, co_nrm]
      have u := O.mul_le_mul_right _ _ _ (hX.2 (k + 1)) i0
      exact O.le_trans _ _ _ u (TripleE.le_of_eq' K O _ _ (by lib_ring))

/-- the flow after the ladder: step j after the 103 certified rungs -/
def X8 (t : R) (M j : Nat) : List R :=
  FlowIter.itX K O F (FlowIter.itX K O F (WilsonCone.wl K O F t 28 (M + 2)) M 103) (FlowIter.itM M 103) j

/-- **generic**: a v-good, a-noninc list in RC(1/7) flows into the cone Bd(h⁴) from step 4 on -/
theorem cone_gen (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (X : List R) (M : Nat) (hXg : L1Full.Good K O X) (hXa : FlowStep.ANoninc K O X) (hX : X.length = M + 2)
    (hR : RatioStep.RC K O (RefScalar.rat K O F 1 7) X) :
    ∀ j, ConeBound.Bd K O (pwR K h 4) 0 (K.one :: nrm K O F (FlowIter.itX K O F X M (4 + j))) := by
  have FR := FlowRatio.flow_ratio K O F h1 h10 X M hXg hXa hX (GapSig.sig K O F)
    (GapSig.sig_nn K O F h1 h10) (fun i => O.le_refl _) hR
  intro j
  have fr := FR (4 + j)
  have b16 : O.le (GapSig.sig K O F (4 + j)) (pwR K (pwR K h 4) 4) := by
    rw [Migdal.pw_pw]
    exact O.le_trans _ _ _ (GapSig.sig_small K O F h1 h10 h hh h0 j) (GapSig.pw_anti K O h1 h hh h0 16 8)
  have rc := RatioStep.RC_mono K O _ _ b16 _ fr.2.2.2
  have hlen : 0 < (FlowIter.itX K O F X M (4 + j)).length := by rw [fr.2.2.1]; exact Nat.zero_lt_succ _
  have hne : co K (FlowIter.itX K O F X M (4 + j)) 0 ≠ K.zero := fr.1.2.1 0 hlen
  have hr4 := AreaLower.pw_nn K O h h0 h1 4
  exact RatioStep.RC_bd K O h1 _ _ (AreaLower.pw_nn K O _ hr4 h1 4) hr4 (O.le_refl _) _
    (nrm_RC K O F h1 _ (AreaLower.pw_nn K O _ hr4 h1 4) _ rc hne)

/-- **the flowed weight is in the cone Bd(h⁴) from step 103 + 4 on** (β ≤ 8) -/
theorem cone8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (ht4 : O.le t (cN K 4)) (M : Nat) (hM : 70 ≤ M) :
    ∀ j, ConeBound.Bd K O (pwR K h 4) 0 (K.one :: nrm K O F (X8 K O F t M (4 + j))) := by
  have hM63 : 63 ≤ M := Nat.le_trans (by decide) hM
  have w0 := WilsonFlowBig.wilson_flow8 K O F h1 h10 t ht0 ht4 htne M hM63 0
  have Lf := LadderFin.ladder_fin K O F h1 h10 _ M w0.1 w0.2.1 w0.2.2 (LadderMain.Ref K O F M) 103
    (LadderMain.rungs K O F h1 h10 M hM) (LadderMain.start K O F h1 h10 t ht0 htne ht4 M hM) 103 (Nat.le_refl _)
  have s0 := RefScalar.rat_nn K O F h1 h10 1 7 (by decide)
  have r0 := FlowRC.below_RC K O _ s0 _ _ Lf.1 (LadderMain.finish K O F h1 h10 M hM)
  exact cone_gen K O F h1 h10 h hh h0 _ _ Lf.2.1 Lf.2.2.1 Lf.2.2.2 r0

/-- **G78h: the volume-uniform gap of the flowed SU(2) plaquette weight for β = 2t ≤ 8** (MK model, every list
  length M + 2 ≥ 72, every step 107 + j): connected plaquette correlations ≤ ½·B·2⁻ᴿ, as in GapFlow.gap_of_cone -/
theorem gap8 (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (ht4 : O.le t (cN K 4)) (M : Nat) (hM : 70 ≤ M)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid 4 p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (tr : Nat → List G → R) (Up Uq : List G → R) (K1 : R) (Rr : Nat)
    (htd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (tr i)) (hUp : depOn ((vec LL p0).map nzb) Up)
    (hUq : depOn ((vec LL q0).map nzb) Uq)
    (hta : ∀ i, H.adm (tr i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (htr : ∀ i x, O.le (K.neg (K.add K.one K.one)) (tr i x) ∧ O.le (tr i x) (K.add K.one K.one))
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (Ml : List Bool) (hMl : Ml.length = Pn.length) (j : Nat) :
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (nrm K O F (X8 K O F t M (4 + j))) (ChiBound.c K (tr i x))
    let s := F.inv (K.add K.one (pwR K h 13))
    let κ := K.add K.one (pwR K h 10)
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let Dd := K.add (K.mul (ZxH K O H w Ml (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w Ml (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w Ml Up) (ZxH K O H w Ml Uq)))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h 6)) sc) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w Ml (fun _ => K.one)) (ZxH K O H w Ml (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w Ml (fun _ => K.one)) (ZxH K O H w Ml (fun _ => K.one)))) :=
  GapFlow.gap_of_cone K O F H DH h1 h10 h hh h0 (fun j => nrm K O F (X8 K O F t M j)) 4
    (cone8 K O F h1 h10 h hh h0 t ht0 htne ht4 M hM) LL hLL hL Pn hnd hv p0 q0 hpq tr Up Uq K1 Rr htd hUp hUq
    hta hUpa hUqa htr hK1 hUpb hUqb hdist Ml hMl j

end GapFlow8

#print axioms GapFlow8.co_nrm
#print axioms GapFlow8.nrm_RC
#print axioms GapFlow8.cone_gen
#print axioms GapFlow8.cone8
#print axioms GapFlow8.gap8
