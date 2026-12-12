/-
  ym/GapConeD — T45: the strong-coupling gap on Z^d, every d ≤ 4, for any plaquette weight within 2⁻¹³ of 1.
  For a weight 1 + f₀ with |f₀| ≤ 2⁻¹³ (ChiBound.weight_near_one: every weight in Cone(1/16)), normalised by
  s = 1/(1 + 2⁻¹³), GapZd.gap_Zd at d = 4 holds with κ = 1 + 2⁻¹⁰, u = 1/2, x = 2⁻⁷, y = 2⁻⁶ (GapInputs):
  connected correlations of plaquettes at distance R + 2 are ≤ ½ B 2⁻ᴿ, uniformly in the volume.
  Lean 4 core only, no axioms.
-/
import ym.GapZd
import ym.GapInputs
import ym.Count

namespace GapConeD

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)


theorem le_pow (h1 : O.le K.zero K.one) (z : R) (hz : O.le K.one z) (a b : Nat) (hab : a ≤ b) :
    O.le (pwR K z a) (pwR K z b) := by
  obtain ⟨c, e⟩ := Nat.le.dest hab
  rw [← e]; exact Count.pw_mono K O h1 z hz a c

theorem hsmall_d (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (d : Nat) (hd : d ≤ 4) :
    O.le (K.mul (K.add (K.add (pwR K h 13) (pwR K h 13)) (K.mul (pwR K h 13) (pwR K h 13)))
        (pwR K (K.mul (K.add K.one (pwR K h 10)) (K.add K.one (pwR K h 10))) (4 * (2 * d) + 1)))
      (K.mul h (pwR K h 7)) := by
  have p10 := AreaLower.pw_nn K O h h0 h1 10
  have k1 : O.le K.one (K.add K.one (pwR K h 10)) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) p10; rw [DetChain.add_zero'] at this; exact this
  have kk : O.le K.one (K.mul (K.add K.one (pwR K h 10)) (K.add K.one (pwR K h 10))) := by
    have := O.mul_le_mul_right _ _ _ k1 (O.le_trans _ _ _ h1 k1); rw [K.one_mul] at this
    exact O.le_trans _ _ _ k1 this
  have pe := AreaLower.pw_nn K O h h0 h1 13
  have c0 : O.le K.zero (K.add (K.add (pwR K h 13) (pwR K h 13)) (K.mul (pwR K h 13) (pwR K h 13))) := by
    have a := O.add_le_add _ _ _ _ pe pe; rw [K.zero_add] at a
    have b := O.add_le_add _ _ _ _ a (O.mul_nonneg _ _ pe pe); rw [K.zero_add] at b; exact b
  have m := le_pow K O h1 _ kk (4 * (2 * d) + 1) (4 * (2 * 4) + 1)
    (Nat.succ_le_succ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 hd)))
  have := O.mul_le_mul_right _ _ _ m c0
  rw [K.mul_comm _ (K.add (K.add _ _) _), K.mul_comm _ (K.add (K.add _ _) _)] at this
  exact O.le_trans _ _ _ this (GapInputs.hsmall4 K O h1 h hh h0)

theorem hxy_d (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (d : Nat) (hd : d ≤ 4) :
    O.le (K.mul (pwR K h 7) (pwR K (K.add K.one (pwR K h 6)) (4 * (2 * d)))) (pwR K h 6) := by
  have p6 := AreaLower.pw_nn K O h h0 h1 6
  have y1 : O.le K.one (K.add K.one (pwR K h 6)) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) p6; rw [DetChain.add_zero'] at this; exact this
  have m := le_pow K O h1 _ y1 (4 * (2 * d)) (4 * (2 * 4)) (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 hd))
  have := O.mul_le_mul_right _ _ _ m (AreaLower.pw_nn K O h h0 h1 7)
  rw [K.mul_comm _ (pwR K h 7), K.mul_comm _ (pwR K h 7)] at this
  exact O.le_trans _ _ _ this (GapInputs.hxy4 K O h1 h hh h0)

/-- **Strong-coupling gap on Z^d (d ≤ 4) for weights within 2⁻¹³ of 1** (normalised weight s(1 + f₀), decay 2⁻ᴿ). -/
theorem gap_cone_d (d : Nat) (hd : d ≤ 4) (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (f0 : Nat → List G → R) (Up Uq : List G → R) (K1 : R) (Rr : Nat)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i)) (hUp : depOn ((vec LL p0).map nzb) Up)
    (hUq : depOn ((vec LL q0).map nzb) Uq)
    (hfaG : ∀ i, H.adm (f0 i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (hf0 : ∀ i x, O.le (K.neg (pwR K h 13)) (f0 i x) ∧ O.le (f0 i x) (pwR K h 13))
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length) :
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
  intro s κ
  obtain ⟨sb, mb, hκ, km, hw⟩ := GapInputs.norm_ok K O F h1 h10 h hh h0
  have hfd' : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (fun x => K.mul s (f0 i x)) :=
    fun i c c' hc => by show K.mul s (f0 i c) = K.mul s (f0 i c'); rw [hfd i c c' hc]
  have hfa' : ∀ i, H.adm (fun x => K.mul s (f0 i x)) := fun i => H.adm_mul _ _ (H.adm_const s) (hfaG i)
  exact GapZd.gap_Zd K O H DH h1 h10 d LL hLL hL Pn hnd hv p0 q0 hpq (fun i x => K.mul s (f0 i x)) Up Uq
    s (F.inv κ) κ (pwR K h 13) K1 h (pwR K h 7) (pwR K h 6) Rr hfd' hUp hUq hfa' hUpa hUqa
    sb.1 sb.2 mb.1 mb.2 hκ km
    (fun i x => ((hw (f0 i x) (hf0 i x).1 (hf0 i x).2).1).1)
    (fun i x => ((hw (f0 i x) (hf0 i x).1 (hf0 i x).2).1).2)
    (AreaLower.pw_nn K O h h0 h1 13)
    (fun i x => (hw (f0 i x) (hf0 i x).1 (hf0 i x).2).2)
    hK1 hUpb hUqb h0 (GapInputs.hle_one K O h1 h hh h0)
    (AreaLower.pw_nn K O h h0 h1 7) (AreaLower.pw_nn K O h h0 h1 6)
    (hsmall_d K O h1 h hh h0 d hd) (hxy_d K O h1 h hh h0 d hd) hdist M hM

end GapConeD

#print axioms GapConeD.hsmall_d
#print axioms GapConeD.hxy_d
#print axioms GapConeD.gap_cone_d
