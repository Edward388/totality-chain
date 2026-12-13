/-
  ym/SlabSep — T45C-g5 step 9 (route (2)): the separation hypothesis `hsep` of ym/TorusSlab.far_slab for two
  plaquette sets lying on two time slices a and a + D of the periodic box with 2R + 2 < D and D + 2R + 2 < 2H.
    slab_sep       every b ∈ S at time a, every b′ ∈ S′ at time a + D  ⇒  ¬ dT H (2R + 2) b b′
    slab_far       the hypothesis hfar of GapWilsonG for such sets (far_slabPV ∘ slab_sep)
  Lean 4 core only, no axioms.
-/
import ym.TorusSlab
import ym.TimeFar

namespace SlabSep

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds InjCount Degree Reach Open.YangMills Open.YangMillsC TorusIdx TorusSh TorusSites
  TorusDeg TorusFar TorusFarS TorusSlab SiteSum TimeFar

/-- the plaquette b sits on time slice a -/
def AtTime (H a : Nat) (b : Site × (Dir × Dir)) : Prop := ∃ c1 c2 c3 : Nat, b.1 = site H a c1 c2 c3

/-- **two time slices far apart give the separation hypothesis** -/
theorem slab_sep (H a D R : Nat) (S S' : List (Site × (Dir × Dir)))
    (hS : ∀ b, memL b S → AtTime H a b) (hS' : ∀ b, memL b S' → AtTime H (a + D) b)
    (h1 : 2 * R + 2 < D) (h2 : D + (2 * R + 2) < 2 * H) :
    ∀ b b', memL b S → memL b' S' → ¬ dT H (2 * R + 2) b.1 b'.1 := by
  intro b b' hb hb'
  obtain ⟨c1, c2, c3, e⟩ := hS b hb
  obtain ⟨d1, d2, d3, e'⟩ := hS' b' hb'
  rw [e, e']
  exact time_far_site H (2 * R + 2) a D c1 c2 c3 d1 d2 d3 h1 h2

/-- **the far-apart hypothesis of GapWilsonG for observables on two far time slices** -/
theorem slab_far (H0 a D R : Nat) (d0 : Site × (Dir × Dir)) (S S' : List (Site × (Dir × Dir)))
    (hB : ∀ b, memL b S → InBoxB H0 b.1) (hB' : ∀ b, memL b S' → InBoxB H0 b.1)
    (hS : ∀ b, memL b S → AtTime H0 a b) (hS' : ∀ b, memL b S' → AtTime H0 (a + D) b)
    (h1 : 2 * R + 2 < D) (h2 : D + (2 * R + 2) < 2 * H0) :
    ∀ i, i < (GapWilson.PV H0).length →
      nthB (ball (fun r => touch r (maskOf H0 (nLinks H0) S)) (GapWilson.PV H0) R) i = true →
      touch (nthL (GapWilson.PV H0) i) (maskOf H0 (nLinks H0) S') = false :=
  far_slabPV H0 d0 S S' hB hB' R (slab_sep H0 a D R S S' hS hS' h1 h2)

end SlabSep

#print axioms SlabSep.slab_sep
#print axioms SlabSep.slab_far
