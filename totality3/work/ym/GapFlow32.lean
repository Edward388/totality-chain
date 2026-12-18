/-
  ym/GapFlow32 — T45, G78j: the volume-uniform gap of the Migdal–Kadanoff flow for β = 2t ≤ 32 (all characters,
  every list length M + 2 ≥ 4097): the certified ladder LadderMain32 (planE) puts the flow in RC(1/7); GapFlow8.cone_gen
  gives the cone Bd(h⁴) from 4 steps later on; GapFlow.gap_of_cone gives the gap. Lean 4 core only, no axioms.
-/
import ym.LadderMain32
import ym.GapFlow8

namespace GapFlow32

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist
  SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- the number of rungs of the β ≤ 32 ladder -/
def K32 : Nat := 273

/-- the flow after the ladder -/
def X32 (t : R) (M j : Nat) : List R :=
  FlowIter.itX K O F (FlowIter.itX K O F (WilsonCone.wl K O F t 319 (M + 2)) M K32) (FlowIter.itM M K32) j

theorem cone32 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (ht8 : O.le t (cN K 16)) (M : Nat) (hM : 4095 ≤ M) :
    ∀ j, ConeBound.Bd K O (pwR K h 4) 0 (K.one :: GapFlow8.nrm K O F (X32 K O F t M (4 + j))) := by
  have w0 := WilsonFlowBig.wilson_flow64 K O F h1 h10 t ht0 (O.le_trans _ _ _ ht8 (SU2CharExp.cN_mono K O h1 _ _ (by decide : 16 ≤ 32))) htne M hM 0
  have Lf := LadderFin.ladder_fin K O F h1 h10 _ M w0.1 w0.2.1 w0.2.2 (LadderMain32.Ref K O F M) K32
    (LadderMain32.rungs K O F h1 h10 M hM) (LadderMain32.start K O F h1 h10 t ht0 htne ht8 M hM) K32 (Nat.le_refl _)
  have s0 := RefScalar.rat_nn K O F h1 h10 1 7 (by decide)
  have r0 := FlowRC.below_RC K O _ s0 _ _ Lf.1 (LadderMain32.finish K O F h1 h10 M hM)
  exact GapFlow8.cone_gen K O F h1 h10 h hh h0 _ _ Lf.2.1 Lf.2.2.1 Lf.2.2.2 r0

/-- **G78j: the volume-uniform gap of the flowed SU(2) plaquette weight for β = 2t ≤ 32** (MK model, every list
  length M + 2 ≥ 4097, every step K32 + 4 + j): connected plaquette correlations ≤ ½·B·2⁻ᴿ (GapFlow.gap_of_cone) -/
theorem gap32 (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (ht8 : O.le t (cN K 16)) (M : Nat) (hM : 4095 ≤ M)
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
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (GapFlow8.nrm K O F (X32 K O F t M (4 + j))) (ChiBound.c K (tr i x))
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
  GapFlow.gap_of_cone K O F H DH h1 h10 h hh h0 (fun j => GapFlow8.nrm K O F (X32 K O F t M j)) 4
    (cone32 K O F h1 h10 h hh h0 t ht0 htne ht8 M hM) LL hLL hL Pn hnd hv p0 q0 hpq tr Up Uq K1 Rr htd hUp hUq
    hta hUpa hUqa htr hK1 hUpb hUqb hdist Ml hMl j

end GapFlow32

#print axioms GapFlow32.cone32
#print axioms GapFlow32.gap32
