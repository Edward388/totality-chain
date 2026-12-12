/-
  ym/GapConeJ — T45, G30: GapCone8.gap_of_cone8 for cf in Cone(2^{-(4j+8)}) — the cone reached after j Migdal steps
  (MigdalDecay.mk_decay). The admissible decay exponent grows with j: k + ad + 7 ≤ 16j + 29, so the clustering rate
  2^{-(ad+1)} per unit distance improves by 2⁻¹⁶ per step (gap_flow_j for the flowed weight).
  Lean 4 core only, no axioms.
-/
import ym.CauchyCone8
import ym.GapConeK
import ym.MigdalDecay
import ym.ActivityDecay

namespace GapConeJ

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **Cone(2⁻⁸) ⇒ exponential clustering in every finite volume**, for the weight of `cauchy_of_cone8`. -/
theorem gap_of_coneJ (d k ad j : Nat) (hka : k + ad + 7 ≤ 16 * j + 29) (hd8 : 4 * (2 * d) ≤ 2 ^ (k + ad))
    (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + ad + 2))
    (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (cf : List R) (hcf : ConeBound.Bd K O (pwR K h (4 * j + 8)) 0 (K.one :: cf))
    (tr : Nat → List G → R) (Up Uq : List G → R) (K1 : R) (Rr : Nat)
    (htd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (tr i)) (hUp : depOn ((vec LL p0).map nzb) Up)
    (hUq : depOn ((vec LL q0).map nzb) Uq)
    (hta : ∀ i, H.adm (tr i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (htr : ∀ i x, O.le (K.neg (K.add K.one K.one)) (tr i x) ∧ O.le (tr i x) (K.add K.one K.one))
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length) :
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 cf (ChiBound.c K (tr i x))
    let s := F.inv (K.add K.one (pwR K h (k + ad + 7)))
    let κ := K.add K.one (pwR K h (k + ad + 4))
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h (k + ad + 1))) sc) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one)))) := by
  intro f0
  have hl := GapInputs.hle_one K O h1 h hh h0
  have hx : K.mul (MigdalCone.four K) (pwR K (pwR K h (4 * j + 8)) 4) = pwR K h (16 * j + 30) := by
    have e : (4 * j + 8) * 4 = (16 * j + 30) + 2 := by lib_nat
    rw [Migdal.pw_pw, e, ActivityDecay.four_h K h hh]
  have e30 : 16 * j + 30 = (16 * j + 29) + 1 := by lib_nat
  have x2 : K.add (pwR K h (16 * j + 30)) (pwR K h (16 * j + 30)) = pwR K h (16 * j + 29) := by
    rw [e30]; exact ActivityDecay.half_add K h hh _
  have hxx : O.le (K.add (pwR K h (16 * j + 30)) (pwR K h (16 * j + 30))) K.one := by
    rw [x2]; exact ConeBound.pw_anti K O h1 h h0 hl _ 0 (Nat.zero_le _)
  have epsle : O.le (pwR K h (16 * j + 29)) (pwR K h (k + ad + 7)) := ConeBound.pw_anti K O h1 h h0 hl _ _ hka
  have hf0 : ∀ i x, O.le (K.neg (pwR K h (k + ad + 7))) (f0 i x) ∧ O.le (f0 i x) (pwR K h (k + ad + 7)) := fun i x => by
    have := ConeGap.activity K O h1 (pwR K h (4 * j + 8)) (pwR K h (16 * j + 30)) (AreaLower.pw_nn K O h h0 h1 _) hx hxx 1
      _ hcf.2 (ChiBound.c K (tr i x)) (ChiBound.chi_bound K O h1 (tr i x) (htr i x))
    rw [show pwR K (pwR K h (16 * j + 30)) 1 = K.mul K.one (pwR K h (16 * j + 30)) from rfl, K.one_mul, x2] at this
    exact ⟨O.le_trans _ _ _ (ChiBound.neg_le K O _ _ epsle) this.1, O.le_trans _ _ _ this.2 epsle⟩
  have hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i) :=
    fun i c c' hcc => by show SU2Char.dot K 1 _ (ChiBound.c K (tr i c)) = _; rw [htd i c c' hcc]
  exact GapConeK.gap_cone_k K O F H d (k + ad) hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 q0 hpq f0 Up Uq K1 Rr
    hfd hUp hUq (fun i => GapFlow.adm_dot K O H (tr i) (hta i) 1 _) hUpa hUqa hf0 hK1 hUpb hUqb hdist M hM

/-- **Clustering for the flowed weight after j Migdal steps**, rate improving with j. -/
theorem gap_flow_j (d k ad j : Nat) (hka : k + ad + 7 ≤ 16 * j + 29) (hd8 : 4 * (2 * d) ≤ 2 ^ (k + ad))
    (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + ad + 2))
    (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (a : List R) (ha : ConeBound.Bd K O (pwR K h 8) 0 (K.one :: a)) (Lm : Nat)
    (tr : Nat → List G → R) (Up Uq : List G → R) (K1 : R) (Rr : Nat)
    (htd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (tr i)) (hUp : depOn ((vec LL p0).map nzb) Up)
    (hUq : depOn ((vec LL q0).map nzb) Uq)
    (hta : ∀ i, H.adm (tr i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (htr : ∀ i x, O.le (K.neg (K.add K.one K.one)) (tr i x) ∧ O.le (tr i x) (K.add K.one K.one))
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length) :
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (MigdalCone.mkIt K O F Lm a j) (ChiBound.c K (tr i x))
    let s := F.inv (K.add K.one (pwR K h (k + ad + 7)))
    let κ := K.add K.one (pwR K h (k + ad + 4))
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h (k + ad + 1))) sc) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one)))) :=
  gap_of_coneJ K O F H d k ad j hka hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 q0 hpq (MigdalCone.mkIt K O F Lm a j)
    (MigdalDecay.mk_decay K O F h1 h10 h hh h0 a ha Lm j) tr Up Uq K1 Rr htd hUp hUq hta hUpa hUqa htr hK1 hUpb hUqb hdist M hM

end GapConeJ

#print axioms GapConeJ.gap_of_coneJ
#print axioms GapConeJ.gap_flow_j
