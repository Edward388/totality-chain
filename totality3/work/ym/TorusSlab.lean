/-
  ym/TorusSlab — T45C-g5 step 9 (route (2)): the far-apart hypothesis for observables supported on finite sets of
  box plaquettes.  For plaquette sets S, S′ with masks p = ⋃_{b∈S} V b, q = ⋃_{b′∈S′} V b′ (V = link vector of a
  plaquette) and every pair at periodic distance > 2R + 2 (¬ dT H (2R + 2) b b′), no element of the R-ball around p
  in the touch graph touches q: the hypothesis hfar of ym/GapWilsonG / ym/GapWilsonLimG.
    maskOf       the union mask of a plaquette set
    touch_nil    touch r [] = false
    touch_mask   touching the union mask means touching a member
    far_slab     the hypothesis hfar (via ym/TorusFarS.far_genS with Dset k a = ∃ b ∈ S, dT H k a b)
    far_slabPV   the same in the exact form of GapWilsonG (list PV H0, L = nLinks H0)
  Lean 4 core only, no axioms.
-/
import ym.TorusFarS
import ym.TouchCount
import ym.GapWilson

namespace TorusSlab

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds InjCount Degree Reach Open.YangMills Open.YangMillsC TorusIdx TorusSh TorusSites
  TorusDeg TorusFar TorusFarS

/-- the union mask of a set of plaquettes -/
def maskOf (H L : Nat) : List (Site × (Dir × Dir)) → List Nat
  | [] => []
  | b :: t => GKS.zadd (vecT L (quadOf H b)) (maskOf H L t)

theorem touch_nil : ∀ r : List Nat, touch r [] = false
  | [] => rfl
  | _ :: _ => rfl

theorem touch_mask (H L : Nat) (r : List Nat) : ∀ S : List (Site × (Dir × Dir)), touch r (maskOf H L S) = true →
    ∃ b, memL b S ∧ touch r (vecT L (quadOf H b)) = true
  | [], h => by
    have e : touch r (maskOf H L []) = false := touch_nil r
    rw [e] at h; exact absurd h Bool.noConfusion
  | b :: t, h => by
    have e : touch r (maskOf H L (b :: t)) = (touch r (vecT L (quadOf H b)) || touch r (maskOf H L t)) :=
      TouchCount.touch_zadd r _ _
    rw [e] at h
    cases e1 : touch r (vecT L (quadOf H b)) with
    | true => exact ⟨b, Or.inl rfl, e1⟩
    | false =>
      rw [e1] at h
      obtain ⟨b', hb', hb't⟩ := touch_mask H L r t h
      exact ⟨b', Or.inr hb', hb't⟩

theorem touch_comm : ∀ x y : List Nat, touch x y = touch y x
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: x, b :: y => by
    show ((nzb a && nzb b) || touch x y) = ((nzb b && nzb a) || touch y x)
    rw [touch_comm x y]
    cases nzb a <;> cases nzb b <;> rfl

/-- **the far-apart hypothesis for plaquette-set supports** -/
theorem far_slab (H L : Nat) (d0 : Site × (Dir × Dir)) (S S' : List (Site × (Dir × Dir))) (hS : ∀ b, memL b S → InBoxB H b.1)
    (hS' : ∀ b, memL b S' → InBoxB H b.1) (R : Nat)
    (hsep : ∀ b b', memL b S → memL b' S' → ¬ dT H (2 * R + 2) b.1 b'.1) :
    ∀ i, i < ((PL H).map (fun p => vecT L (quadOf H p))).length →
      nthB (ball (fun r => touch r (maskOf H L S)) ((PL H).map (fun p => vecT L (quadOf H p))) R) i = true →
      touch (nthL ((PL H).map (fun p => vecT L (quadOf H p))) i) (maskOf H L S') = false :=
  far_genS (fun p => vecT L (quadOf H p)) d0
    (fun k a b => dT H k a.1 b.1) (fun k a => ∃ b, memL b S ∧ dT H k a.1 b.1) (fun a => InBoxB H a.1) 2 (maskOf H L S)
    (fun k m a hkm ⟨b, hb, hd⟩ => ⟨b, hb, dT_mono H k m a.1 b.1 hkm hd⟩)
    (fun k a b h1 ⟨e, he, hd⟩ => ⟨e, he, dT_trans H 2 k a.1 b.1 e.1 h1 hd⟩)
    (fun a b ha hb h => touch_dT H L a b ha hb h)
    (fun a ha h => by
      obtain ⟨b, hb, hbt⟩ := touch_mask H L _ S h
      exact ⟨b, hb, touch_dT H L a b ha (hS b hb) hbt⟩)
    (PL H) (fun a ha => mem_sites H a.1 (mem_PL H a ha).1) (maskOf H L S') R
    (fun a ha ⟨b, hb, hd⟩ => by
      cases e : touch (vecT L (quadOf H a)) (maskOf H L S') with
      | false => rfl
      | true =>
        obtain ⟨b', hb', hbt⟩ := touch_mask H L _ S' e
        have d2 := touch_dT H L a b' ha (hS' b' hb') hbt
        have d3 := dT_trans H (2 * R) 2 b.1 a.1 b'.1 (dT_symm H _ a.1 b.1 hd) d2
        exact absurd d3 (hsep b b' hb hb'))

/-- **far_slab in the PV H0 form used by GapWilsonG / GapWilsonLimG** -/
theorem far_slabPV (H0 : Nat) (d0 : Site × (Dir × Dir)) (S S' : List (Site × (Dir × Dir)))
    (hS : ∀ b, memL b S → InBoxB H0 b.1) (hS' : ∀ b, memL b S' → InBoxB H0 b.1) (R : Nat)
    (hsep : ∀ b b', memL b S → memL b' S' → ¬ dT H0 (2 * R + 2) b.1 b'.1) :
    ∀ i, i < (GapWilson.PV H0).length →
      nthB (ball (fun r => touch r (maskOf H0 (nLinks H0) S)) (GapWilson.PV H0) R) i = true →
      touch (nthL (GapWilson.PV H0) i) (maskOf H0 (nLinks H0) S') = false := by
  rw [GapWilson.PV_eq]
  exact far_slab H0 (nLinks H0) d0 S S' hS hS' R hsep

end TorusSlab

#print axioms TorusSlab.touch_nil
#print axioms TorusSlab.touch_mask
#print axioms TorusSlab.touch_comm
#print axioms TorusSlab.far_slab
#print axioms TorusSlab.far_slabPV
