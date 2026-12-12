/-
  ym/GapZd — T45, cycle 81 (Lad4, any compact group with a Haar structure, every dimension d): the strong-coupling
  mass gap on Z^d, uniformly in the volume.

  gap_Zd: GapH.gap_H on any finite set of plaquettes of Z^d (duplicate-free, as link-incidence vectors over a
  duplicate-free link list), with the degree hypothesis discharged by ZdDegree (Dg = 4·(2d)) and the far-apart
  hypothesis by ZdDist (ℓ∞ distance of base points > R + 1). Conclusion: for observables U_p, U_q on two plaquettes,
    −B Z₁² ≤ 2 (Z_{pq} Z₁ − Z_p Z_q) ≤ B Z₁²,   B = (2K₁)² (κ²)^ŝ (1+y)^ŝ u^R,
  i.e. |⟨U_pU_q⟩ − ⟨U_p⟩⟨U_q⟩| ≤ ½ B u^R with R + 2 ≤ dist(p, q): exponential clustering with rate −ln u per lattice
  unit, the constants depending on d only through Dg = 8d. For d = 3 this is rung L4 (and the gap part of L5 for d = 4)
  for SU(2), given H0 and the strong-coupling weight bounds.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.ZdDist

namespace GapZd

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : Haar K O G L)

theorem gap_Zd (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (d : Nat) (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (f : Nat → List G → R) (Up Uq : List G → R) (c0 m κ ε K1 u x y : R) (Rr : Nat)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f i)) (hUp : depOn ((vec LL p0).map nzb) Up) (hUq : depOn ((vec LL q0).map nzb) Uq)
    (hfaG : ∀ i, H.adm (f i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i x, O.le m (K.add c0 (f i x))) (hw1 : ∀ i x, O.le (K.add c0 (f i x)) K.one)
    (he : O.le K.zero ε) (hf : ∀ i x, O.le (K.neg ε) (f i x) ∧ O.le (f i x) ε)
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hsmall : O.le (K.mul (K.add (K.add ε ε) (K.mul ε ε)) (pwR K (K.mul κ κ) (4 * (2 * d) + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) (4 * (2 * d)))) y)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length) :
    let w : Nat → List G → R := fun i x => K.add c0 (f i x)
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let s := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) s))
      (K.mul (pwR K (K.add K.one y) s) (pwR K u Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))  := by
  have hlenP : (Pn.map (vec LL)).length = Pn.length := StripAxial.len_map_g _ _
  have hvl : ∀ p, (vec LL p).length = L := fun p => (StripAxial.len_map_g _ LL).trans hL
  exact gap_H K O H DH h1 h10 (Pn.map (vec LL)) (fun i hi => by rw [nthL_map LL Pn i (hlenP ▸ hi)]; exact hvl _) (vec LL p0) (vec LL q0) (hvl p0) (hvl q0) hpq
    f Up Uq c0 m κ ε K1 u x y (4 * (2 * d)) Rr hfd hUp hUq hfaG hUpa hUqa hc0 hc1 hm hm1 hκ1 hκm hw hw1 he hf hK1 hUpb hUqb
    hu0 hu1 hx hy
    (fun r hr => by
      obtain ⟨p, hp, e⟩ := HaarFin.memL_map' (vec LL) r Pn hr
      rw [e]; exact deg_Zd d LL hLL Pn hnd hv p)
    hsmall hxy (far_ok LL Pn p0 q0 Rr hdist) M (hM.trans hlenP.symm)

end GapZd

#print axioms GapZd.gap_Zd
