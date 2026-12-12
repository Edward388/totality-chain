/-
  ym/GapVolZdE — T45C-g3 step 1: one volume step on Z^d for every gauge group with a Haar integral given on codes:
  GapVolE.vol_step_E with the plaquettes of a duplicate-free list Pn of Z^d (link-incidence vectors over a
  duplicate-free link list LL), the degree hypothesis discharged by ZdDegree (Dg = 4·(2d)) and the far-apart hypothesis
  by ZdDist (ℓ∞ distance of base points > R + 1), as in ym/GapZdE:
    vol_step_ZdE   |⟨U_p⟩_{M ∪ {y}} − ⟨U_p⟩_M| ≤ (h B) κ,  B = (2K₁)² (κ²)^ŝ (1+y)^ŝ u^R.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.ZdDist
import ym.GapVolE

namespace GapVolZdE

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarE HaarPolyE ProdSOSE AreaE DupHE DupAlgHE GapG GapHE InjCount ZdLinks ZdDegree ZdDist
  OField

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L) (F : OF K O)

/-- **one volume step on Z^d over a code-indexed Haar structure** -/
theorem vol_step_ZdE (DH : DupHaarE K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (hv0 : R) (hh : K.add hv0 hv0 = K.one) (hvn : O.le K.zero hv0)
    (d : Nat) (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (f : Nat → H.A) (Up : H.A) (yi : Nat) (c0 m κ ε K1 u x y : R) (Rr : Nat)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (H.ev (f i))) (hUp : depOn ((vec LL p0).map nzb) (H.ev Up))
    (hUq : depOn ((vec LL q0).map nzb) (H.ev (wC K O H f c0 yi)))
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hmne : m ≠ K.zero) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i, H.Cert (H.add (H.add (H.const c0) (f i)) (H.neg (H.const m))))
    (he : O.le K.zero ε) (hf1 : ∀ i, H.Cert (H.add (H.const ε) (H.neg (f i))))
    (hf2 : ∀ i, H.Cert (H.add (H.const ε) (f i)))
    (hK1 : O.le K.zero K1)
    (hUp1 : H.Cert (H.add (H.const K1) (H.neg Up))) (hUp2 : H.Cert (H.add (H.const K1) Up))
    (hUq1 : H.Cert (H.add (H.const K1) (H.neg (wC K O H f c0 yi))))
    (hUq2 : H.Cert (H.add (H.const K1) (wC K O H f c0 yi)))
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hsmall : O.le (K.mul (K.add (K.add ε ε) (K.mul ε ε)) (pwR K (K.mul κ κ) (4 * (2 * d) + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) (4 * (2 * d)))) y)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length) (hyM : yi < M.length) (hMy : nthB M yi = false) :
    let w : Nat → H.A := wC K O H f c0
    let s := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) s))
      (K.mul (pwR K (K.add K.one y) s) (pwR K u Rr))
    let Z := ZxE K O H w M (H.const K.one)
    let Z' := ZxE K O H w (upd M yi true) (H.const K.one)
    O.le (K.neg (K.mul (K.mul hv0 B) κ)) (K.add (E K O F (ZxE K O H w (upd M yi true) Up) Z') (K.neg (E K O F (ZxE K O H w M Up) Z))) ∧
      O.le (K.add (E K O F (ZxE K O H w (upd M yi true) Up) Z') (K.neg (E K O F (ZxE K O H w M Up) Z))) (K.mul (K.mul hv0 B) κ) := by
  have hlenP : (Pn.map (vec LL)).length = Pn.length := StripAxial.len_map_g _ _
  have hvl : ∀ p, (vec LL p).length = L := fun p => (StripAxial.len_map_g _ LL).trans hL
  exact GapVolE.vol_step_E K O H F DH h1 h10 hv0 hh hvn (Pn.map (vec LL))
    (fun i hi => by rw [nthL_map LL Pn i (hlenP ▸ hi)]; exact hvl _)
    (vec LL p0) (vec LL q0) (hvl p0) (hvl q0) hpq
    f Up yi c0 m κ ε K1 u x y (4 * (2 * d)) Rr hfd hUp hUq hc0 hc1 hm hmne hm1 hκ1 hκm hw he hf1 hf2 hK1
    hUp1 hUp2 hUq1 hUq2 hu0 hu1 hx hy
    (fun r hr => by
      obtain ⟨p, hp, e⟩ := HaarFin.memL_map' (vec LL) r Pn hr
      rw [e]; exact deg_Zd d LL hLL Pn hnd hv p)
    hsmall hxy (far_ok LL Pn p0 q0 Rr hdist) M (hM.trans hlenP.symm) hyM hMy

end GapVolZdE

#print axioms GapVolZdE.vol_step_ZdE
