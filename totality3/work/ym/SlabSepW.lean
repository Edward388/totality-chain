/-
  ym/SlabSepW — T45C-g5 step g5-8 (clustering of families): the separation hypothesis of ym/SlabSep for two plaquette
  sets lying in two time slabs of width w, [a, a + w] and [a + D, a + D + w], of the periodic box with
  2R + 2 + w < D and D + w + 2R + 2 < 2H (far in both directions of the time circle).  This is the form needed for an
  observable F₀ of time width w and its translate (ym/FamObs).
    AtTimeW        the plaquette b sits on a time slice a + i with i ≤ w
    slab_sepW      every b in the first slab, every b′ in the second  ⇒  ¬ dT H (2R + 2) b b′
    slab_farW      the hypothesis hfar of ym/GapWilsonG for such sets
  Lean 4 core only, no axioms.
-/
import ym.SlabSep

namespace SlabSepW

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds InjCount Degree Reach Open.YangMills Open.YangMillsC TorusIdx TorusSh TorusSites
  TorusDeg TorusFar TorusFarS TorusSlab SiteSum TimeFar SlabSep

/-- the plaquette b sits on a time slice a + i with i ≤ w -/
def AtTimeW (H a w : Nat) (b : Site × (Dir × Dir)) : Prop := ∃ i, i ≤ w ∧ AtTime H (a + i) b

/-- a + b ≤ c + b ⇒ a ≤ c, by recursion on b -/
theorem le_cancel {a c : Nat} : ∀ b, a + b ≤ c + b → a ≤ c
  | 0, h => h
  | b + 1, h => le_cancel b (Nat.le_of_succ_le_succ h)

/-- the time distance between the slices a + i and a + D + j, written as a + i + E -/
theorem slab_gap (a D R w i j : Nat) (hi : i ≤ w) (hj : j ≤ w) (h1 : 2 * R + 2 + w < D) :
    ∃ E, a + D + j = a + i + E ∧ 2 * R + 2 < E ∧ E ≤ D + w := by
  have hwD : w < D := Nat.lt_of_le_of_lt (Nat.le_add_left w (2 * R + 2)) h1
  have hiD : i ≤ D + j := Nat.le_trans hi (Nat.le_trans (Nat.le_of_lt hwD) (Nat.le_add_right D j))
  obtain ⟨E, hE⟩ := LibNatSub.le_ex hiD
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [Nat.add_assoc a D j, hE, Nat.add_assoc a i E]
  · have k1 : 2 * R + 2 + 1 + i ≤ 2 * R + 2 + 1 + w := Nat.add_le_add_left hi _
    have k2 : 2 * R + 2 + 1 + w = 2 * R + 2 + w + 1 := Nat.add_right_comm (2 * R + 2) 1 w
    have k3 : 2 * R + 2 + w + 1 ≤ D + j := Nat.le_trans h1 (Nat.le_add_right D j)
    have k4 : D + j = E + i := hE.trans (Nat.add_comm i E)
    have k5 : 2 * R + 2 + 1 + i ≤ E + i := by
      rw [← k4]; rw [k2] at k1; exact Nat.le_trans k1 k3
    exact le_cancel i k5
  · have k6 : E ≤ D + j := by rw [hE]; exact Nat.le_add_left E i
    exact Nat.le_trans k6 (Nat.add_le_add_left hj D)

/-- **two time slabs far apart give the separation hypothesis** -/
theorem slab_sepW (H a D R w : Nat) (S S' : List (Site × (Dir × Dir)))
    (hS : ∀ b, memL b S → AtTimeW H a w b) (hS' : ∀ b, memL b S' → AtTimeW H (a + D) w b)
    (h1 : 2 * R + 2 + w < D) (h2 : D + w + (2 * R + 2) < 2 * H) :
    ∀ b b', memL b S → memL b' S' → ¬ dT H (2 * R + 2) b.1 b'.1 := by
  intro b b' hb hb'
  obtain ⟨i, hi, c1, c2, c3, e⟩ := hS b hb
  obtain ⟨j, hj, d1, d2, d3, e'⟩ := hS' b' hb'
  obtain ⟨E, eE, hE1, hE2⟩ := slab_gap a D R w i j hi hj h1
  rw [e, e', eE]
  exact time_far_site H (2 * R + 2) (a + i) E c1 c2 c3 d1 d2 d3 hE1
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right hE2 (2 * R + 2)) h2)

/-- **the far-apart hypothesis of GapWilsonG for observables on two far time slabs** -/
theorem slab_farW (H0 a D R w : Nat) (d0 : Site × (Dir × Dir)) (S S' : List (Site × (Dir × Dir)))
    (hB : ∀ b, memL b S → InBoxB H0 b.1) (hB' : ∀ b, memL b S' → InBoxB H0 b.1)
    (hS : ∀ b, memL b S → AtTimeW H0 a w b) (hS' : ∀ b, memL b S' → AtTimeW H0 (a + D) w b)
    (h1 : 2 * R + 2 + w < D) (h2 : D + w + (2 * R + 2) < 2 * H0) :
    ∀ i, i < (GapWilson.PV H0).length →
      nthB (ball (fun r => touch r (maskOf H0 (nLinks H0) S)) (GapWilson.PV H0) R) i = true →
      touch (nthL (GapWilson.PV H0) i) (maskOf H0 (nLinks H0) S') = false :=
  far_slabPV H0 d0 S S' hB hB' R (slab_sepW H0 a D R w S S' hS hS' h1 h2)

end SlabSepW

#print axioms SlabSepW.le_cancel
#print axioms SlabSepW.slab_gap
#print axioms SlabSepW.slab_sepW
#print axioms SlabSepW.slab_farW
