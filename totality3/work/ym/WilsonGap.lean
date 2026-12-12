/-
  ym/WilsonGap — T45, G8: the (truncated) SU(2) Wilson plaquette weight itself, no flow: for β = 2t ≤ 2⁻³² and every
  truncation Kk, the weight 1 + Σ_{n≥1} (c_n/c_0) χ_n(tr U) lies in Cone(2⁻⁸) ⊂ Cone(1/16) (WilsonCone.wilson_cone; for
  β ≤ 2⁻¹⁶ directly in Cone(1/16), WilsonCone.wilson_forever16 at step 0: wilson_gap16), so
  GapConeD.gap_cone_d gives a volume-uniform gap on Z^d for every d ≤ 4. Lean 4 core only, no axioms.
-/
import ym.GapConeD
import ym.GapFlow
import ym.WilsonCone

namespace WilsonGap

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **Wilson weight at β ≤ 2⁻³², any truncation Kk: volume-uniform gap on Z^d, d ≤ 4.** -/
theorem wilson_gap (d : Nat) (hd : d ≤ 4) (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (pwR K h 33)) (Kk : Nat)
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
    (M : List Bool) (hM : M.length = Pn.length) :
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (WilsonCone.wl K O F t Kk 11).tail (ChiBound.c K (tr i x))
    let s := F.inv (K.add K.one (pwR K h 13))
    let κ := K.add K.one (pwR K h 10)
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h 6)) sc) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one)))) := by
  intro f0
  have hc : ConeBound.Bd K O (pwR K h 4) 0 (K.one :: (WilsonCone.wl K O F t Kk 11).tail) := by
    have hle : O.le h K.one := GapInputs.hle_one K O h1 h hh h0
    have w := WilsonCone.wilson_cone K O F h1 h10 h t hh h0 ht0 ht Kk 11
    have w4 := MigdalCone.bd_mono K O h1 (pwR K h 8) (pwR K h 4) (AreaLower.pw_nn K O h h0 h1 8)
      (ConeBound.pw_anti K O h1 h h0 hle 8 4 (by decide)) 0 _ w
    have c0 := SU2CharExp.c0_ge_one K O F h1 h10 t ht0 Kk
    have hd1 : WilsonCone.wl K O F t Kk 11 = K.one :: (WilsonCone.wl K O F t Kk 11).tail := by
      show K.mul (SU2CharExp.cS K O F t 0 (Kk + 1)) (F.inv (SU2CharExp.cS K O F t 0 (Kk + 1))) :: _ = _
      rw [F.mul_inv _ (MigdalStrong.ne_of_one_le K O h1 h10 _ c0)]; rfl
    rw [hd1] at w4; exact w4
  have hf0 : ∀ i x, O.le (K.neg (pwR K h 13)) (f0 i x) ∧ O.le (f0 i x) (pwR K h 13) := fun i x => by
    have := (ChiBound.weight_near_one K O h1 h hh h0 _ hc (tr i x) (htr i x)).2
    rw [GapFlow.h14 K h hh] at this; exact this
  have hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i) :=
    fun i c c' hcc => by show SU2Char.dot K 1 _ (ChiBound.c K (tr i c)) = _; rw [htd i c c' hcc]
  exact GapConeD.gap_cone_d K O F H d hd DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 q0 hpq f0 Up Uq K1 Rr hfd hUp hUq
    (fun i => GapFlow.adm_dot K O H (tr i) (hta i) 1 _) hUpa hUqa hf0 hK1 hUpb hUqb hdist M hM

/-- **Wilson weight at β ≤ 2⁻¹⁶, any truncation Kk: volume-uniform gap on Z^d, d ≤ 4.** -/
theorem wilson_gap16 (d : Nat) (hd : d ≤ 4) (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (pwR K h 17)) (Kk : Nat)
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
    (M : List Bool) (hM : M.length = Pn.length) :
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (WilsonCone.wl K O F t Kk 11).tail (ChiBound.c K (tr i x))
    let s := F.inv (K.add K.one (pwR K h 13))
    let κ := K.add K.one (pwR K h 10)
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h 6)) sc) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one)))) := by
  intro f0
  have hc : ConeBound.Bd K O (pwR K h 4) 0 (K.one :: (WilsonCone.wl K O F t Kk 11).tail) :=
    WilsonCone.wilson_forever16 K O F h1 h10 h t hh h0 ht0 ht Kk 10 10 0
  have hf0 : ∀ i x, O.le (K.neg (pwR K h 13)) (f0 i x) ∧ O.le (f0 i x) (pwR K h 13) := fun i x => by
    have := (ChiBound.weight_near_one K O h1 h hh h0 _ hc (tr i x) (htr i x)).2
    rw [GapFlow.h14 K h hh] at this; exact this
  have hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i) :=
    fun i c c' hcc => by show SU2Char.dot K 1 _ (ChiBound.c K (tr i c)) = _; rw [htd i c c' hcc]
  exact GapConeD.gap_cone_d K O F H d hd DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 q0 hpq f0 Up Uq K1 Rr hfd hUp hUq
    (fun i => GapFlow.adm_dot K O H (tr i) (hta i) 1 _) hUpa hUqa hf0 hK1 hUpb hUqb hdist M hM

end WilsonGap

#print axioms WilsonGap.wilson_gap
#print axioms WilsonGap.wilson_gap16
