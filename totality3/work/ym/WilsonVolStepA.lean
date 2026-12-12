/-
  ym/WilsonVolStepA — T45, G14: as WilsonVolStep with decay 2^{-(a+1)} (GapConeKA); one volume step for a weight within 2^{-(k+7)} of 1 in dimension d (8d ≤ 2^k):
  adding a plaquette y far from the observable moves ⟨O⟩ by at most κ·(B/2), B the clustering constant of
  GapConeK.gap_cone_k (Lad5.vol_step + WilsonVol + OField.cov_bound). Lean 4 core only, no axioms.
-/
import ym.WilsonVol
import ym.GapConeKA

namespace WilsonVolStepA

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

theorem vol_step_ka (d k a : Nat) (hd8 : 4 * (2 * d) ≤ 2 ^ k) (hd16 : 2 * (4 * (2 * d) + 1) ≤ 2 ^ (k + a + 2)) (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (f0 : Nat → List G → R) (Up : List G → R) (y : Nat) (K1 : R) (Rr : Nat)
    (hfd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (f0 i)) (hUp : depOn ((vec LL p0).map nzb) Up)
    (hUq : depOn ((vec LL q0).map nzb) (fun x => K.add (F.inv (K.add K.one (pwR K h (k + a + 7)))) (K.mul (F.inv (K.add K.one (pwR K h (k + a + 7)))) (f0 y x))))
    (hfaG : ∀ i, H.adm (f0 i)) (hUpa : H.adm Up)
    (hf0 : ∀ i x, O.le (K.neg (pwR K h (k + a + 7))) (f0 i x) ∧ O.le (f0 i x) (pwR K h (k + a + 7)))
    (hK1 : O.le K.one K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length) (hy : y < M.length) (hMy : nthB M y = false) :
    let s := F.inv (K.add K.one (pwR K h (k + a + 7)))
    let κ := K.add K.one (pwR K h (k + a + 4))
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h (k + 1))) sc) (pwR K (pwR K h (a + 1)) Rr))
    let Z := ZxH K O H w M (fun _ => K.one)
    let Z' := ZxH K O H w (upd M y true) (fun _ => K.one)
    O.le (K.neg (K.mul (K.mul h B) κ)) (K.add (E K O F (ZxH K O H w (upd M y true) Up) Z') (K.neg (E K O F (ZxH K O H w M Up) Z))) ∧
      O.le (K.add (E K O F (ZxH K O H w (upd M y true) Up) Z') (K.neg (E K O F (ZxH K O H w M Up) Z))) (K.mul (K.mul h B) κ) := by
  intro s κ w sc B Z Z'
  obtain ⟨sb, mb, hκ, km, hw⟩ := GapInputsK.norm_okK K O F (k + a) h1 h10 h hh h0
  have hwb : ∀ i x, (O.le (F.inv κ) (w i x) ∧ O.le (w i x) K.one) := fun i x => (hw (f0 i x) (hf0 i x).1 (hf0 i x).2).1
  have hwa : ∀ i, H.adm (w i) := fun i => H.adm_add _ _ (H.adm_const s) (H.adm_mul _ _ (H.adm_const s) (hfaG i))
  have hmne : F.inv κ ≠ K.zero := fun e => by rw [e, DetChain.mul_zero] at km; exact h10 km.symm
  have hw1 : ∀ x, O.le (K.neg K1) (w y x) ∧ O.le (w y x) K1 := fun x => by
    have l := O.le_trans _ _ _ mb.1 (hwb y x).1
    have u := O.le_trans _ _ _ (hwb y x).2 hK1
    have nk : O.le (K.neg K1) K.zero := by
      have := ChiBound.neg_le K O _ _ (O.le_trans _ _ _ h1 hK1)
      have e : K.neg K.zero = K.zero := by
        have := DetChain.add_neg' K K.zero; rw [DetChain.add_zero'] at this; exact this
      rw [e] at this; exact this
    exact ⟨O.le_trans _ _ _ nk l, u⟩
  have g := GapConeKA.gap_cone_ka K O F H d k a hd8 hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 q0 hpq f0 Up (w y) K1 Rr
    hfd hUp hUq hfaG hUpa (hwa y) hf0 (O.le_trans _ _ _ h1 hK1) hUpb hw1 hdist M hM
  have zp := WilsonVol.Z_pos K O H h1 w hwa (F.inv κ) mb.1 hmne mb.2 (fun i x => (hwb i x).1) M
  have cb := cov_bound K O F _ _ _ _ B zp.1 zp.2 h10 g
  -- c + c ≤ B ⇒ c ≤ h B
  have half : ∀ c : R, O.le (K.neg B) (K.add c c) ∧ O.le (K.add c c) B →
      O.le (K.neg (K.mul h B)) c ∧ O.le c (K.mul h B) := fun c hc => by
    have ec : K.mul h (K.add c c) = c := by
      have : K.mul h (K.add c c) = K.mul (K.add h h) c := by lib_ring
      rw [this, hh, K.one_mul]
    have u := O.mul_le_mul_right _ _ h hc.2 h0
    have l := O.mul_le_mul_right _ _ h hc.1 h0
    rw [K.mul_comm (K.add c c) h, ec, K.mul_comm B h] at u
    rw [K.mul_comm (K.add c c) h, ec, K.mul_comm (K.neg B) h, YMChain.mul_neg_r K h B] at l
    exact ⟨l, u⟩
  have hc0 : O.le K.zero (K.mul h B) := by
    have k0 := O.le_trans _ _ _ h1 hK1
    have kk := O.add_le_add _ _ _ _ k0 k0; rw [K.zero_add] at kk
    have κ0 : O.le K.zero κ := O.le_trans _ _ _ h1 hκ
    have b1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ kk kk) (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ κ0 κ0) h1 sc)
    have y0 : O.le K.zero (K.add K.one (pwR K h (k + 1))) := by
      have := O.add_le_add _ _ _ _ h1 (AreaLower.pw_nn K O h h0 h1 (k + 1)); rw [K.zero_add] at this; exact this
    have b2 := O.mul_nonneg _ _ (AreaLower.pw_nn K O _ y0 h1 sc) (AreaLower.pw_nn K O _ (AreaLower.pw_nn K O h h0 h1 (a + 1)) h1 Rr)
    exact O.mul_nonneg _ _ h0 (O.mul_nonneg _ _ b1 b2)
  exact Lad5.vol_step K O F H h10 w M y hy hMy Up (F.inv κ) κ (K.mul h B) mb.1 hmne
    (by rw [K.mul_comm]; exact (by rw [K.mul_comm]; exact km)) (O.le_trans _ _ _ h1 hκ) hc0 zp.1 zp.2
    (WilsonVol.Ew_ge K O F H h1 w hwa (F.inv κ) mb.1 hmne mb.2 (fun i x => (hwb i x).1) M y) (half _ cb)

end WilsonVolStepA

#print axioms WilsonVolStepA.vol_step_ka
