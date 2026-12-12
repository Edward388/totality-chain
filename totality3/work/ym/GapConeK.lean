/-
  ym/GapConeK — T45, G9: the strong-coupling gap on Z^d in every dimension d, uniformly in the volume: if
  8d ≤ 2^k and 2(8d+1) ≤ 2^{k+2}, every plaquette weight within 2^{-(k+7)} of 1 (≈ 1/(1024 d)), normalised by
  s = 1/(1 + 2^{-(k+7)}), satisfies GapZd.gap_Zd with κ = 1 + 2^{-(k+4)}, u = 1/2, x = 2^{-(k+2)}, y = 2^{-(k+1)}
  (GapInputsK): connected plaquette correlations at distance R + 2 are ≤ ½ B 2⁻ᴿ.
  Lean 4 core only, no axioms.
-/
import ym.GapZd
import ym.GapInputsK

namespace GapConeK

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **Strong-coupling gap on Z^d, every d, for weights within 2^{-(k+7)} of 1 (8d ≤ 2^k).** -/
theorem gap_cone_k (d k : Nat) (hd8 : 4 * (2 * d) ≤ 2 ^ k) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + 2)) (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (f0 : Nat → List G → R) (Up Uq : List G → R) (K1 : R) (Rr : Nat)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i)) (hUp : depOn ((vec LL p0).map nzb) Up)
    (hUq : depOn ((vec LL q0).map nzb) Uq)
    (hfaG : ∀ i, H.adm (f0 i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (hf0 : ∀ i x, O.le (K.neg (pwR K h (k + 7))) (f0 i x) ∧ O.le (f0 i x) (pwR K h (k + 7)))
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length) :
    let s := F.inv (K.add K.one (pwR K h (k + 7)))
    let κ := K.add K.one (pwR K h (k + 4))
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h (k + 1))) sc) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one)))) := by
  intro s κ
  obtain ⟨sb, mb, hκ, km, hw⟩ := GapInputsK.norm_okK K O F k h1 h10 h hh h0
  have hfd' : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (fun x => K.mul s (f0 i x)) :=
    fun i c c' hc => by show K.mul s (f0 i c) = K.mul s (f0 i c'); rw [hfd i c c' hc]
  have hfa' : ∀ i, H.adm (fun x => K.mul s (f0 i x)) := fun i => H.adm_mul _ _ (H.adm_const s) (hfaG i)
  exact GapZd.gap_Zd K O H DH h1 h10 d LL hLL hL Pn hnd hv p0 q0 hpq (fun i x => K.mul s (f0 i x)) Up Uq
    s (F.inv κ) κ (pwR K h (k + 7)) K1 h (pwR K h (k + 2)) (pwR K h (k + 1)) Rr hfd' hUp hUq hfa' hUpa hUqa
    sb.1 sb.2 mb.1 mb.2 hκ km
    (fun i x => ((hw (f0 i x) (hf0 i x).1 (hf0 i x).2).1).1)
    (fun i x => ((hw (f0 i x) (hf0 i x).1 (hf0 i x).2).1).2)
    (AreaLower.pw_nn K O h h0 h1 (k + 7))
    (fun i x => (hw (f0 i x) (hf0 i x).1 (hf0 i x).2).2)
    hK1 hUpb hUqb h0 (GapInputs.hle_one K O h1 h hh h0)
    (AreaLower.pw_nn K O h h0 h1 (k + 2)) (AreaLower.pw_nn K O h h0 h1 (k + 1))
    (GapInputsK.hsmallK K O h1 h hh h0 d k hd16) (GapInputsK.hxyK K O h1 h hh h0 d k hd8) hdist M hM

end GapConeK

#print axioms GapConeK.gap_cone_k
