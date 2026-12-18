/-
  lib/ChiLBound.lean — T46 shared library: bounds for partial sums of local L-series of SU(2)/GL2 characters under the
  Ramanujan–Deligne hypothesis (lib/ChiRamanujan, lib/ChiRamLin), by the geometric moment tools (lib/ORingGeo, ORingMom,
  ORingMom2).
    lf_bnd    σ, s ≥ 0, |t| ≤ 2σ, r = σ s ≤ 1  ⇒  |(1 − r)^2 Σ_(k<n) chi_k(t, σ^2) s^k| ≤ 1
    rs_bnd    d, s ≥ 0, t^2 ≤ 4d, r = d s ≤ 1  ⇒  |(1 − r)^3 Σ_(k<n) chi_k(t, d)^2 s^k| ≤ 1 + r
    pa_bnd    σ, s ≥ 0, |t| ≤ 2σ, r = σ s ≤ 1  ⇒  |(1 − r) Σ_(k<n) p_(k+1)(t, σ^2) s^k| ≤ 2σ
    qlf_bnd, qrs_bnd   over Q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChiRamLin

namespace LibChiLBound
open DetChain YMChain LibORingBnd LibORingGeo LibORingMom LibORingMom2 LibRing LibChiStepJ LibChiRamanujan LibChiRamLin

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem bnd_of_sq_le {x y : R} (h0 : O.le K.zero x) (h : O.le x y) : Bnd K O y x :=
  ⟨O.le_trans _ _ _ (le_congr K O rfl (by lib_ring) (le_neg K O (O.le_trans _ _ _ h0 h))) h0, h⟩

/-- **Local L-series under the Deligne bound.** -/
theorem lf_bnd (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ t s : R) (hσ : O.le K.zero σ) (ht : Bnd K O (K.add σ σ) t)
    (hs : O.le K.zero s) (hr : O.le (K.mul σ s) K.one) (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O K.one (K.mul (K.mul (om K (K.mul σ s)) (om K (K.mul σ s))) (sN K (LibChiEuler.cs K t (K.mul σ σ) s) n)) := by
  have hr0 : O.le K.zero (K.mul σ s) := O.mul_nonneg _ _ hσ hs
  have hk : ∀ k, Bnd K O (K.add (LibRing.pw K (K.mul σ s) k) (LibORingMom.mt K (K.mul σ s) k)) (LibChiEuler.cs K t (K.mul σ σ) s k) := by
    intro k
    have h := bnd_scale K O (pow_nn K O s hs h01 k) (ram_lin K O hdec σ t hσ ht h01 k)
    have e1 : K.mul (LibRing.pw K s k) (LibSU2Char.chi K t (K.mul σ σ) k) = LibChiEuler.cs K t (K.mul σ σ) s k := by
      unfold LibChiEuler.cs; lib_ring
    have e2 : K.mul (LibRing.pw K s k) (K.mul (castN K (k + 1)) (LibRing.pw K σ k))
        = K.add (LibRing.pw K (K.mul σ s) k) (LibORingMom.mt K (K.mul σ s) k) := by
      unfold LibORingMom.mt; rw [LibORingRecGeo.pw_mul]
      show K.mul (LibRing.pw K s k) (K.mul (K.add K.one (castN K k)) (LibRing.pw K σ k)) = _
      lib_ring
    rw [e1, e2] at h; exact h
  have hsum := bnd_sN K O _ _ hk (O.le_refl K.zero) n
  have e := LibSatoTateExp.sN_add K (fun k => LibRing.pw K (K.mul σ s) k) (LibORingMom.mt K (K.mul σ s)) n
  have hsum' : Bnd K O (K.add (sN K (fun k => LibRing.pw K (K.mul σ s) k) n) (sN K (LibORingMom.mt K (K.mul σ s)) n))
      (sN K (LibChiEuler.cs K t (K.mul σ σ) s) n) := by rw [← e]; exact hsum
  have ho := om_nn K O (K.mul σ s) hr
  have hsc := bnd_scale K O (O.mul_nonneg _ _ ho ho) hsum'
  refine bnd_mono K O ?_ hsc
  have g := (geo_bound K O (K.mul σ s) hr0 hr h01 n).2
  have m := (mom_bound K O (K.mul σ s) hr0 hr h01 n).2
  have g' := O.mul_le_mul_right _ _ _ g ho
  have u := O.add_le_add _ _ _ _ g' m
  exact le_congr K O (by unfold om; lib_ring) (by unfold om; lib_ring) u

/-- **Rankin–Selberg series under the Deligne bound.** -/
theorem rs_bnd (t d s : R) (h : O.le (K.mul t t) (K.add (K.add d d) (K.add d d))) (hd : O.le K.zero d) (hs : O.le K.zero s)
    (hr : O.le (K.mul d s) K.one) (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.add K.one (K.mul d s))
      (K.mul (K.mul (om K (K.mul d s)) (K.mul (om K (K.mul d s)) (om K (K.mul d s)))) (sN K (LibRSChiSq.ws K (LibRSChiSq.w2 K t d) s) n)) := by
  have hr0 : O.le K.zero (K.mul d s) := O.mul_nonneg _ _ hd hs
  have hk : ∀ k, Bnd K O (wt K K.one (K.add K.one K.one) K.one (K.mul d s) k) (LibRSChiSq.ws K (LibRSChiSq.w2 K t d) s k) := by
    intro k
    have hb := ram_sq K O t d h hd h01 k
    have hx : O.le K.zero (K.mul (LibSU2Char.chi K t d k) (LibSU2Char.chi K t d k)) := LibChiPell.sq_nn K O _
    have h1 := bnd_scale K O (pow_nn K O s hs h01 k) (bnd_of_sq_le K O hx hb)
    have e1 : K.mul (LibRing.pw K s k) (K.mul (LibSU2Char.chi K t d k) (LibSU2Char.chi K t d k)) = LibRSChiSq.ws K (LibRSChiSq.w2 K t d) s k := by
      unfold LibRSChiSq.ws LibRSChiSq.w2; lib_ring
    have e2 : K.mul (LibRing.pw K s k) (K.mul (K.mul (castN K (k + 1)) (castN K (k + 1))) (LibRing.pw K d k))
        = wt K K.one (K.add K.one K.one) K.one (K.mul d s) k := by
      unfold wt LibORingMom.mt mt2; rw [LibORingRecGeo.pw_mul]
      show K.mul (LibRing.pw K s k) (K.mul (K.mul (K.add K.one (castN K k)) (K.add K.one (castN K k))) (LibRing.pw K d k)) = _
      lib_ring
    rw [e1, e2] at h1; exact h1
  have hd' := poly_dom K O K.one (K.add K.one K.one) K.one (K.mul d s) _ h01
    (le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h01 h01)) h01 hr0 hr h01 hk n
  have e : K.add (K.add (K.mul K.one (K.mul (om K (K.mul d s)) (om K (K.mul d s))))
        (K.mul (K.add K.one K.one) (K.mul (K.mul d s) (om K (K.mul d s)))))
        (K.mul K.one (K.mul (K.mul d s) (K.add K.one (K.mul d s)))) = K.add K.one (K.mul d s) := by
    unfold om; lib_ring
  rw [e] at hd'; exact hd'

/-- **Adams-sum series under the Deligne bound.** -/
theorem pa_bnd (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ t s : R) (hσ : O.le K.zero σ) (ht : Bnd K O (K.add σ σ) t)
    (hs : O.le K.zero s) (hr : O.le (K.mul σ s) K.one) (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.add σ σ) (K.mul (K.add K.one (K.neg (K.mul σ s)))
      (sN K (fun k => K.mul (pa K t (K.mul σ σ) (k + 1)) (LibRing.pw K s k)) n)) := by
  have hr0 : O.le K.zero (K.mul σ s) := O.mul_nonneg _ _ hσ hs
  have hk : ∀ k, Bnd K O (K.mul (K.add σ σ) (LibRing.pw K (K.mul σ s) k)) (K.mul (pa K t (K.mul σ σ) (k + 1)) (LibRing.pw K s k)) := by
    intro k
    have h := bnd_scale K O (pow_nn K O s hs h01 k) (pa_lin K O hdec σ t hσ ht h01 k)
    have e1 : K.mul (LibRing.pw K s k) (pa K t (K.mul σ σ) (k + 1)) = K.mul (pa K t (K.mul σ σ) (k + 1)) (LibRing.pw K s k) := by lib_ring
    have e2 : K.mul (LibRing.pw K s k) (K.add (LibRing.pw K σ (k + 1)) (LibRing.pw K σ (k + 1)))
        = K.mul (K.add σ σ) (LibRing.pw K (K.mul σ s) k) := by
      rw [LibORingRecGeo.pw_mul]; show K.mul _ (K.add (K.mul (LibRing.pw K σ k) σ) (K.mul (LibRing.pw K σ k) σ)) = _; lib_ring
    rw [e1, e2] at h; exact h
  exact geo_dom K O (K.add σ σ) (K.mul σ s) _ (le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hσ hσ)) hr0 hr h01 hk n
end

open LibRat LibRatORing in
theorem qlf_bnd (σ t s : Q) (hσ : ratO.le ratR.zero σ) (ht : Bnd ratR ratO (ratR.add σ σ) t) (hs : ratO.le ratR.zero s)
    (hr : ratO.le (ratR.mul σ s) ratR.one) (n : Nat) :
    Bnd ratR ratO ratR.one (ratR.mul (ratR.mul (om ratR (ratR.mul σ s)) (om ratR (ratR.mul σ s))) (sN ratR (LibChiEuler.cs ratR t (ratR.mul σ σ) s) n)) :=
  lf_bnd ratR ratO rat_dec σ t s hσ ht hs hr LibQBnd.q01 n

open LibRat LibRatORing in
theorem qrs_bnd (t d s : Q) (h : ratO.le (ratR.mul t t) (ratR.add (ratR.add d d) (ratR.add d d))) (hd : ratO.le ratR.zero d)
    (hs : ratO.le ratR.zero s) (hr : ratO.le (ratR.mul d s) ratR.one) (n : Nat) :
    Bnd ratR ratO (ratR.add ratR.one (ratR.mul d s))
      (ratR.mul (ratR.mul (om ratR (ratR.mul d s)) (ratR.mul (om ratR (ratR.mul d s)) (om ratR (ratR.mul d s)))) (sN ratR (LibRSChiSq.ws ratR (LibRSChiSq.w2 ratR t d) s) n)) :=
  rs_bnd ratR ratO t d s h hd hs hr LibQBnd.q01 n

end LibChiLBound

#print axioms LibChiLBound.bnd_of_sq_le
#print axioms LibChiLBound.lf_bnd
#print axioms LibChiLBound.rs_bnd
#print axioms LibChiLBound.pa_bnd
#print axioms LibChiLBound.qlf_bnd
#print axioms LibChiLBound.qrs_bnd
