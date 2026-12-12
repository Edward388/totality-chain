/-
  ym/WilsonGapFlow — T45, G74b (small-β leg): for the SU(2) Wilson weight at 0 < t ≤ h³ (β = 2t ≤ 1/4), every
  truncation Kk and starting length, the effective MK weight after j + 4 steps (FlowStep.mk iterates, normalised
  by its head) lies in Cone(2⁻⁸), so the lattice theory with that plaquette weight has exponential clustering in
  every finite volume (GapCone8.gap_of_cone8). Lean 4 core only, no axioms.
-/
import ym.WilsonCone4
import ym.GapCone8

namespace WilsonGapFlow

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- the effective weight after j + 4 steps, normalised by its head: its tail -/
def effTail (t : R) (Kk M j : Nat) : List R :=
  (Projective.scaleL K (F.inv (HeatPair.co K (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M (j + 4)) 0))
    (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M (j + 4))).tail

/-- **the normalised effective weight 1 :: effTail lies in Cone(h⁸)** -/
theorem eff_cone (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (htne : t ≠ K.zero)
    (hs : O.le t (pwR K h 3)) (Kk M j : Nat) :
    ConeBound.Bd K O (pwR K h 8) 0 (K.one :: effTail K O F t Kk M j) := by
  have c4 := WilsonCone4.wilson_cone4 K O F h1 h10 h hh h0 t ht0 ht1 htne hs Kk M j
  have hl := (WilsonFlow.wilson_flow K O F h1 h10 t ht0 ht1 htne Kk M (j + 4)).2.2
  have ⟨g, _, bd⟩ := c4
  unfold effTail
  revert g hl bd
  generalize FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M (j + 4) = X
  intro hl g bd
  cases X with
  | nil => exact Nat.noConfusion hl
  | cons x0 Y =>
    have hx0 : x0 ≠ K.zero := g.2.1 0 (by rw [hl]; exact Nat.zero_lt_succ _)
    have e1 : K.mul (F.inv x0) x0 = K.one := by rw [K.mul_comm]; exact F.mul_inv x0 hx0
    change ConeBound.Bd K O (pwR K h 8) 0 (K.mul (F.inv x0) x0 :: List.map (K.mul (F.inv x0)) Y) at bd
    rw [e1] at bd
    exact bd

/-- **small-β MK approximation has a gap**: for β = 2t ≤ 2h³, the plaquette weight s + s·Σ cf_n χ_n built from
  the effective MK weight after j + 4 steps clusters exponentially in every finite volume (d with 8d ≤ 2^{k+ad}) -/
theorem wilson_gap_flow (d k ad : Nat) (hka : k + ad + 7 ≤ 29) (hd8 : 4 * (2 * d) ≤ 2 ^ (k + ad))
    (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + ad + 2))
    (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (htne : t ≠ K.zero) (hs : O.le t (pwR K h 3)) (Kk M j : Nat)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (tr : Nat → List G → R) (Up Uq : List G → R) (K1 : R) (Rr : Nat)
    (htd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (tr i)) (hUp : depOn ((vec LL p0).map nzb) Up)
    (hUq : depOn ((vec LL q0).map nzb) Uq)
    (hta : ∀ i, H.adm (tr i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (htr : ∀ i x, O.le (K.neg (K.add K.one K.one)) (tr i x) ∧ O.le (tr i x) (K.add K.one K.one))
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M' : List Bool) (hM : M'.length = Pn.length) :
    let cf := effTail K O F t Kk M j
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 cf (ChiBound.c K (tr i x))
    let s := F.inv (K.add K.one (pwR K h (k + ad + 7)))
    let κ := K.add K.one (pwR K h (k + ad + 4))
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let Dd := K.add (K.mul (ZxH K O H w M' (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M' (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M' Up) (ZxH K O H w M' Uq)))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h (k + ad + 1))) sc) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M' (fun _ => K.one)) (ZxH K O H w M' (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M' (fun _ => K.one)) (ZxH K O H w M' (fun _ => K.one)))) :=
  GapCone8.gap_of_cone8 K O F H d k ad hka hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 q0 hpq
    (effTail K O F t Kk M j) (eff_cone K O F h1 h10 h hh h0 t ht0 ht1 htne hs Kk M j)
    tr Up Uq K1 Rr htd hUp hUq hta hUpa hUqa htr hK1 hUpb hUqb hdist M' hM

end WilsonGapFlow

#print axioms WilsonGapFlow.eff_cone
#print axioms WilsonGapFlow.wilson_gap_flow
