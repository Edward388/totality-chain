/-
  ym/GapFlow — T45, G4: from "the flowed weights enter Cone(1/16)" to "the flowed weights have a volume-uniform
  gap on Z⁴". For a sequence of coefficient lists a_k with K.one :: a_k ∈ Cone(1/16) for all k ≥ k₀, and plaquette
  traces tr_i ∈ [−2, 2], the plaquette weights w_k = 1 + Σ_{n≥1} a_{k,n} χ_n(tr_i) satisfy GapCone.gap_cone for every
  k ≥ k₀. Lean 4 core only, no axioms.
-/
import ym.GapCone

namespace GapFlow

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

theorem adm_ev (g : List G → R) (hg : H.adm g) : ∀ p : List R, H.adm (fun x => SU2Char.ev K p (g x))
  | [] => H.adm_const K.zero
  | c :: p => H.adm_add _ _ (H.adm_const c) (H.adm_mul _ _ hg (adm_ev g hg p))

theorem adm_dot (g : List G → R) (hg : H.adm g) :
    ∀ (m : Nat) (a : List R), H.adm (fun x => SU2Char.dot K m a (ChiBound.c K (g x)))
  | _, [] => H.adm_const K.zero
  | m, c :: a => H.adm_add _ _ (H.adm_mul _ _ (H.adm_const c) (adm_ev K O H g hg (SU2Char.chiC K m))) (adm_dot g hg (m + 1) a)

theorem h14 (h : R) (hh : K.add h h = K.one) : K.add (pwR K h 14) (pwR K h 14) = pwR K h 13 := by
  show K.add (K.mul (pwR K h 13) h) (K.mul (pwR K h 13) h) = pwR K h 13
  have d : K.add (K.mul (pwR K h 13) h) (K.mul (pwR K h 13) h) = K.mul (pwR K h 13) (K.add h h) := by lib_ring
  rw [d, hh, K.mul_comm, K.one_mul]

/-- **Cone ⇒ gap, for every later flow step.** -/
theorem gap_of_cone (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (a : Nat → List R) (k0 : Nat) (hc : ∀ j, ConeBound.Bd K O (pwR K h 4) 0 (K.one :: a (k0 + j)))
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
    (M : List Bool) (hM : M.length = Pn.length) (j : Nat) :
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (a (k0 + j)) (ChiBound.c K (tr i x))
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
  have hf0 : ∀ i x, O.le (K.neg (pwR K h 13)) (f0 i x) ∧ O.le (f0 i x) (pwR K h 13) := fun i x => by
    have := (ChiBound.weight_near_one K O h1 h hh h0 (a (k0 + j)) (hc j) (tr i x) (htr i x)).2
    rw [h14 K h hh] at this; exact this
  have hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i) :=
    fun i c c' hcc => by show SU2Char.dot K 1 _ (ChiBound.c K (tr i c)) = _; rw [htd i c c' hcc]
  exact GapCone.gap_cone K O F H DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 q0 hpq f0 Up Uq K1 Rr hfd hUp hUq
    (fun i => adm_dot K O H (tr i) (hta i) 1 (a (k0 + j))) hUpa hUqa hf0 hK1 hUpb hUqb hdist M hM

end GapFlow

#print axioms GapFlow.gap_of_cone
