/-
  ym/GapFlow04T — T45, G4: every β ∈ [0, 4] and every truncation 29 + m: after finitely many 4D Migdal steps (L = 10) the
  effective plaquette weight of SU(2) Wilson theory has a volume-uniform mass gap on Z⁴ (GapFlow.gap_of_cone with
  Cover04T.cover04T), and so does every later step. Lean 4 core only, no axioms.
-/
import ym.Cover04T
import ym.GapFlow

namespace GapFlow04T

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **β ∈ [0, 4] ⇒ the Migdal-flowed weight has a volume-uniform gap on Z⁴ from some step k₀ on.** -/
theorem gap_flow04 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (SU2Char.cN K 2)) (mm : Nat) :
    ∃ k0, ∀ j, ConeBound.Bd K O (pwR K h 4) 0
      (K.one :: MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t (29 + mm) 11).tail (k0 + j)) :=
  Cover04T.cover04T K O F h1 h10 h hh h0 t ht0 ht mm

/-- the gap statement for each later step, with a_k the flowed coefficients -/
theorem gap_flow04_step (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (SU2Char.cN K 2)) (mm : Nat) :
    ∃ k0, ∀ j, ∀ (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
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
    (M : List Bool) (hM : M.length = Pn.length),
    let a := MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t (29 + mm) 11).tail (k0 + j)
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 a (ChiBound.c K (tr i x))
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
  obtain ⟨k0, hc⟩ := Cover04T.cover04T K O F h1 h10 h hh h0 t ht0 ht mm
  exact ⟨k0, fun j LL hLL hL Pn hnd hv p0 q0 hpq tr Up Uq K1 Rr htd hUp hUq hta hUpa hUqa htr hK1 hUpb hUqb hdist M hM =>
    GapFlow.gap_of_cone K O F H DH h1 h10 h hh h0 (fun k => MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t (29 + mm) 11).tail k)
      k0 hc LL hLL hL Pn hnd hv p0 q0 hpq tr Up Uq K1 Rr htd hUp hUq hta hUpa hUqa htr hK1 hUpb hUqb hdist M hM j⟩

end GapFlow04T

#print axioms GapFlow04T.gap_flow04_step
