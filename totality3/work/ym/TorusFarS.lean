/-
  ym/TorusFarS — T45C-g5 step 9 (route (2)): the far-apart hypothesis of the clustering bound for observables with
  general link supports (masks p, q), not only single plaquettes.  Instead of a distance to one plaquette, a
  predicate Dset k a ("a is within k of the support of p") with
      Dset monotone in k,   D c a b ∧ Dset k b ⇒ Dset (c + k) a,   a touching p ⇒ Dset c a,
  gives: every element of the R-ball around p (in the touch graph) is within c·R of p; so if no element within
  c·R of p touches q, the hypothesis hfar of ym/GapWilsonG holds.
    ball_genS   balls of closure steps stay Dset-close to the support of p
    far_genS    the hypothesis hfar
  Lean 4 core only, no axioms.
-/
import ym.TorusFar

namespace TorusFarS

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds InjCount Degree Reach Open.YangMills Open.YangMillsC TorusIdx TorusSh TorusSites
  TorusDeg TorusFar

section gen

variable {A : Type} (V : A → List Nat) (d0 : A)
variable (D : Nat → A → A → Prop) (Dset : Nat → A → Prop) (Good : A → Prop) (c : Nat) (p : List Nat)
  (hmonoS : ∀ k m a, k ≤ m → Dset k a → Dset m a)
  (hstep : ∀ k a b, D c a b → Dset k b → Dset (c + k) a)
  (ht : ∀ a b, Good a → Good b → touch (V a) (V b) = true → D c a b)
  (hstart : ∀ a, Good a → touch (V a) p = true → Dset c a)

include d0 hmonoS hstep ht hstart in
/-- **balls of closure steps around a support stay close to it** -/
theorem ball_genS (Pn : List A) (hG : ∀ a, memL a Pn → Good a) :
    ∀ (k i : Nat), i < Pn.length →
      nthB (iter (Vs (fun r => touch r p) (Pn.map V)) (Pn.map V).length
        (AreaUpper.tr (Pn.map V).length) k) i = true → Dset (c * k) (getA d0 Pn i)
  | 0, i, _, h => by
    have : nthB (fz (Pn.map V).length) i = false := nth_fz _ i
    exact absurd (this ▸ h) Bool.noConfusion
  | k + 1, i, hi, h => by
    let σ : List Nat → Bool := fun r => touch r p
    let P := Pn.map V
    have hiP : i < P.length := by rw [len_map']; exact hi
    rw [iter_nth σ P (AreaUpper.tr P.length) (AreaUpper.len_tr _) k i hiP] at h
    have hq : nthL P i = V (getA d0 Pn i) := nthL_mapA V d0 Pn i hi
    have gi : Good (getA d0 Pn i) := hG _ (getA_mem d0 Pn i hi)
    cases e1 : nthB (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) i with
    | true => exact hmonoS _ _ _ (Nat.le_add_right (c * k) c) (ball_genS Pn hG k i hi e1)
    | false =>
      rw [e1] at h
      cases e2 : σ (nthL P i) with
      | true =>
        have t : touch (V (getA d0 Pn i)) p = true := by rw [← hq]; exact e2
        exact hmonoS _ _ _ (Nat.le_add_left c (c * k)) (hstart _ gi t)
      | false =>
        rw [e2] at h
        have h' : anyT P (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) (nthL P i) = true := by
          cases ea : anyT P (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) (nthL P i)
          · rw [ea] at h; cases e3 : nthB (AreaUpper.tr P.length) i <;> rw [e3] at h <;> exact absurd h (by decide)
          · rfl
        obtain ⟨j, hj, hj1, hj2⟩ := anyT_ex P _ _ h'
        have hjn : j < Pn.length := by rw [← len_map' V Pn]; exact hj
        rw [hq, nthL_mapA V d0 Pn j hjn] at hj2
        have d1 := ht _ _ gi (hG _ (getA_mem d0 Pn j hjn)) hj2
        have d2 := ball_genS Pn hG k j hjn hj1
        have := hstep _ _ _ d1 d2
        rw [Nat.add_comm] at this
        exact this

include d0 hmonoS hstep ht hstart in
/-- **the far-apart hypothesis for general supports** -/
theorem far_genS (Pn : List A) (hG : ∀ a, memL a Pn → Good a) (q : List Nat) (R : Nat)
    (hfarS : ∀ a, Good a → Dset (c * R) a → touch (V a) q = false) :
    ∀ i, i < (Pn.map V).length →
      nthB (ball (fun r => touch r p) (Pn.map V) R) i = true →
      touch (nthL (Pn.map V) i) q = false := by
  intro i hi hb
  have hin : i < Pn.length := by rw [← len_map' V Pn]; exact hi
  rw [nthL_mapA V d0 Pn i hin]
  exact hfarS _ (hG _ (getA_mem d0 Pn i hin)) (ball_genS V d0 D Dset Good c p hmonoS hstep ht hstart Pn hG R i hin hb)

end gen

end TorusFarS

#print axioms TorusFarS.ball_genS
#print axioms TorusFarS.far_genS
