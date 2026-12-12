/-
  ym/LatPlaq2 — T45C-g5 step 6a-3: the two-sided torus time reflection θ' (ThetaInv.ρL2) on the plaquettes.
  Every plaquette at ρL2 has the value of its mirror plaquette at ρ, in both halves:
    time_lo    a < H, a + b + 1 = 2H: the time-like plaquette with base time a ↦ the one with base time b
    time_hi    the time-like plaquette with base time b ↦ the one with base time a
    space_lo   0 < a < H, a + b = 2H: a space-like plaquette at time a ↦ the one at time b
    space_hi   a space-like plaquette at time b ↦ the one at time a
    plane      a space-like plaquette at time 0 or H keeps its value
  (For the one-sided reflection LatEv.ρL only the lower half has this property: ym/LatPlaq.)
  Lean 4 core only, no axioms.
-/
import ym.LatPlaq
import ym.ThetaInv

namespace LatPlaq2

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqEv PlaqRefl TorusRefl LatPlaq
  ThetaInv

/-- **the reflected lower time-like plaquette** -/
theorem time_lo (N H : Nat) (ρ : Nat → Q) (a b : Nat) (ha : a < H) (e : a + b + 1 = 2 * H)
    (c1 c2 c3 d1 d2 d3 ν : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (k1 : d1 < 2 * H) (k2 : d2 < 2 * H) (k3 : d3 < 2 * H) (hν0 : ν ≠ 0) (hν : ν < 4) :
    evP (ρL2 N H ρ) (reTr N (plaqCM N (LatPlaq.LM N H a c1 c2 c3 0) (LatPlaq.LM N H (TorusSh.nxt H a) c1 c2 c3 ν)
        (LatPlaq.LM N H a d1 d2 d3 0) (LatPlaq.LM N H a c1 c2 c3 ν))) =
      evP ρ (reTr N (plaqCM N (LatPlaq.LM N H b c1 c2 c3 0) (LatPlaq.LM N H (TorusSh.nxt H b) c1 c2 c3 ν)
        (LatPlaq.LM N H b d1 d2 d3 0) (LatPlaq.LM N H b c1 c2 c3 ν))) := by
  have hH := H_lt H a ha
  have ha1 : a + 1 < 2 * H := Nat.lt_of_le_of_lt ha hH
  refine plaq_reflB ρ (ρL2 N H ρ) N _ _ _ _ _ _ _ _ (fun i j hi hj => ev2_lo N H ρ a b c1 c2 c3 ha e h1 h2 h3 i j hi hj)
    (fun i j hi hj => ?_) (fun i j hi hj => ev2_lo N H ρ a b d1 d2 d3 ha e k1 k2 k3 i j hi hj) (fun i j hi hj => ?_)
  · unfold LatPlaq.LM
    rw [nxt_succ H a ha1]
    cases Nat.lt_or_ge (a + 1) H with
    | inl hlt =>
      exact ev2_sl N H ρ (a + 1) b c1 c2 c3 ν (Nat.succ_pos a) hlt
        ((show a + 1 + b = a + b + 1 by lib_nat).trans e) hν0 hν h1 h2 h3 i j hi hj
    | inr hge =>
      have eH : a + 1 = H := Nat.le_antisymm ha hge
      have eb : b = H := TorusIdx.add_right_cancel' H
        ((show b + H = a + b + 1 by rw [← eH]; lib_nat).trans (e.trans (by lib_nat)))
      rw [eH, eb]
      exact ev2_plane N H ρ H c1 c2 c3 ν (Or.inr rfl) hν0 hν h1 h2 h3 i j hi hj
  · unfold LatPlaq.LM
    cases a with
    | zero =>
      have eb : b + 1 = 2 * H := (show b + 1 = 0 + b + 1 by lib_nat).trans e
      rw [nxt_zero H b eb]
      exact ev2_plane N H ρ 0 c1 c2 c3 ν (Or.inl rfl) hν0 hν h1 h2 h3 i j hi hj
    | succ a' =>
      have e' : a' + 1 + (b + 1) = 2 * H := (show a' + 1 + (b + 1) = a' + 1 + b + 1 by lib_nat).trans e
      have hb : b + 1 < 2 * H := by
        rw [← e', show a' + 1 + (b + 1) = (b + 1) + (a' + 1) by lib_nat]
        exact lt_add_pos _ _ (Nat.succ_pos a')
      rw [nxt_succ H b hb]
      exact ev2_sl N H ρ (a' + 1) (b + 1) c1 c2 c3 ν (Nat.succ_pos a') ha e' hν0 hν h1 h2 h3 i j hi hj

/-- **the reflected upper time-like plaquette** -/
theorem time_hi (N H : Nat) (ρ : Nat → Q) (a b : Nat) (ha : a < H) (e : a + b + 1 = 2 * H)
    (c1 c2 c3 d1 d2 d3 ν : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (k1 : d1 < 2 * H) (k2 : d2 < 2 * H) (k3 : d3 < 2 * H) (hν0 : ν ≠ 0) (hν : ν < 4) :
    evP (ρL2 N H ρ) (reTr N (plaqCM N (LatPlaq.LM N H b c1 c2 c3 0) (LatPlaq.LM N H (TorusSh.nxt H b) c1 c2 c3 ν)
        (LatPlaq.LM N H b d1 d2 d3 0) (LatPlaq.LM N H b c1 c2 c3 ν))) =
      evP ρ (reTr N (plaqCM N (LatPlaq.LM N H a c1 c2 c3 0) (LatPlaq.LM N H (TorusSh.nxt H a) c1 c2 c3 ν)
        (LatPlaq.LM N H a d1 d2 d3 0) (LatPlaq.LM N H a c1 c2 c3 ν))) := by
  have hH := H_lt H a ha
  have ha1 : a + 1 < 2 * H := Nat.lt_of_le_of_lt ha hH
  refine plaq_reflB ρ (ρL2 N H ρ) N _ _ _ _ _ _ _ _ (fun i j hi hj => ev2_hi N H ρ a b c1 c2 c3 ha e h1 h2 h3 i j hi hj)
    (fun i j hi hj => ?_) (fun i j hi hj => ev2_hi N H ρ a b d1 d2 d3 ha e k1 k2 k3 i j hi hj) (fun i j hi hj => ?_)
  · -- the space-like link at time b + 1 goes to the one at time a
    unfold LatPlaq.LM
    cases a with
    | zero =>
      have eb : b + 1 = 2 * H := (show b + 1 = 0 + b + 1 by lib_nat).trans e
      rw [nxt_zero H b eb]
      exact ev2_plane N H ρ 0 c1 c2 c3 ν (Or.inl rfl) hν0 hν h1 h2 h3 i j hi hj
    | succ a' =>
      have e' : a' + 1 + (b + 1) = 2 * H := (show a' + 1 + (b + 1) = a' + 1 + b + 1 by lib_nat).trans e
      have hb : b + 1 < 2 * H := by
        rw [← e', show a' + 1 + (b + 1) = (b + 1) + (a' + 1) by lib_nat]
        exact lt_add_pos _ _ (Nat.succ_pos a')
      rw [nxt_succ H b hb]
      exact ev2_sh N H ρ (a' + 1) (b + 1) c1 c2 c3 ν (Nat.succ_pos a') ha e' hν0 hν h1 h2 h3 i j hi hj
  · -- the space-like link at time b goes to the one at time a + 1
    unfold LatPlaq.LM
    rw [nxt_succ H a ha1]
    cases Nat.lt_or_ge (a + 1) H with
    | inl hlt =>
      exact ev2_sh N H ρ (a + 1) b c1 c2 c3 ν (Nat.succ_pos a) hlt
        ((show a + 1 + b = a + b + 1 by lib_nat).trans e) hν0 hν h1 h2 h3 i j hi hj
    | inr hge =>
      have eH : a + 1 = H := Nat.le_antisymm ha hge
      have eb : b = H := TorusIdx.add_right_cancel' H
        ((show b + H = a + b + 1 by rw [← eH]; lib_nat).trans (e.trans (by lib_nat)))
      rw [eH, eb]
      exact ev2_plane N H ρ H c1 c2 c3 ν (Or.inr rfl) hν0 hν h1 h2 h3 i j hi hj

/-- **the reflected lower space-like plaquette (off the planes)** -/
theorem space_lo (N H : Nat) (ρ : Nat → Q) (a b : Nat) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H)
    (μ ν : Nat) (hμ0 : μ ≠ 0) (hμ : μ < 4) (hν0 : ν ≠ 0) (hν : ν < 4)
    (c1 c2 c3 p1 p2 p3 q1 q2 q3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (k1 : p1 < 2 * H) (k2 : p2 < 2 * H) (k3 : p3 < 2 * H) (l1 : q1 < 2 * H) (l2 : q2 < 2 * H) (l3 : q3 < 2 * H) :
    evP (ρL2 N H ρ) (reTr N (plaqCM N (LatPlaq.LM N H a c1 c2 c3 μ) (LatPlaq.LM N H a p1 p2 p3 ν)
        (LatPlaq.LM N H a q1 q2 q3 μ) (LatPlaq.LM N H a c1 c2 c3 ν))) =
      evP ρ (reTr N (plaqCM N (LatPlaq.LM N H b c1 c2 c3 μ) (LatPlaq.LM N H b p1 p2 p3 ν)
        (LatPlaq.LM N H b q1 q2 q3 μ) (LatPlaq.LM N H b c1 c2 c3 ν))) :=
  plaq_same ρ (ρL2 N H ρ) N _ _ _ _ _ _ _ _
    (fun i j hi hj => ev2_sl N H ρ a b c1 c2 c3 μ h0 ha e hμ0 hμ h1 h2 h3 i j hi hj)
    (fun i j hi hj => ev2_sl N H ρ a b p1 p2 p3 ν h0 ha e hν0 hν k1 k2 k3 i j hi hj)
    (fun i j hi hj => ev2_sl N H ρ a b q1 q2 q3 μ h0 ha e hμ0 hμ l1 l2 l3 i j hi hj)
    (fun i j hi hj => ev2_sl N H ρ a b c1 c2 c3 ν h0 ha e hν0 hν h1 h2 h3 i j hi hj)

/-- **the reflected upper space-like plaquette (off the planes)** -/
theorem space_hi (N H : Nat) (ρ : Nat → Q) (a b : Nat) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H)
    (μ ν : Nat) (hμ0 : μ ≠ 0) (hμ : μ < 4) (hν0 : ν ≠ 0) (hν : ν < 4)
    (c1 c2 c3 p1 p2 p3 q1 q2 q3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (k1 : p1 < 2 * H) (k2 : p2 < 2 * H) (k3 : p3 < 2 * H) (l1 : q1 < 2 * H) (l2 : q2 < 2 * H) (l3 : q3 < 2 * H) :
    evP (ρL2 N H ρ) (reTr N (plaqCM N (LatPlaq.LM N H b c1 c2 c3 μ) (LatPlaq.LM N H b p1 p2 p3 ν)
        (LatPlaq.LM N H b q1 q2 q3 μ) (LatPlaq.LM N H b c1 c2 c3 ν))) =
      evP ρ (reTr N (plaqCM N (LatPlaq.LM N H a c1 c2 c3 μ) (LatPlaq.LM N H a p1 p2 p3 ν)
        (LatPlaq.LM N H a q1 q2 q3 μ) (LatPlaq.LM N H a c1 c2 c3 ν))) :=
  plaq_same ρ (ρL2 N H ρ) N _ _ _ _ _ _ _ _
    (fun i j hi hj => ev2_sh N H ρ a b c1 c2 c3 μ h0 ha e hμ0 hμ h1 h2 h3 i j hi hj)
    (fun i j hi hj => ev2_sh N H ρ a b p1 p2 p3 ν h0 ha e hν0 hν k1 k2 k3 i j hi hj)
    (fun i j hi hj => ev2_sh N H ρ a b q1 q2 q3 μ h0 ha e hμ0 hμ l1 l2 l3 i j hi hj)
    (fun i j hi hj => ev2_sh N H ρ a b c1 c2 c3 ν h0 ha e hν0 hν h1 h2 h3 i j hi hj)

/-- **a space-like plaquette on a fixed plane keeps its value** -/
theorem plane (N H : Nat) (ρ : Nat → Q) (a : Nat) (ha : a = 0 ∨ a = H)
    (μ ν : Nat) (hμ0 : μ ≠ 0) (hμ : μ < 4) (hν0 : ν ≠ 0) (hν : ν < 4)
    (c1 c2 c3 p1 p2 p3 q1 q2 q3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (k1 : p1 < 2 * H) (k2 : p2 < 2 * H) (k3 : p3 < 2 * H) (l1 : q1 < 2 * H) (l2 : q2 < 2 * H) (l3 : q3 < 2 * H) :
    evP (ρL2 N H ρ) (reTr N (plaqCM N (LatPlaq.LM N H a c1 c2 c3 μ) (LatPlaq.LM N H a p1 p2 p3 ν)
        (LatPlaq.LM N H a q1 q2 q3 μ) (LatPlaq.LM N H a c1 c2 c3 ν))) =
      evP ρ (reTr N (plaqCM N (LatPlaq.LM N H a c1 c2 c3 μ) (LatPlaq.LM N H a p1 p2 p3 ν)
        (LatPlaq.LM N H a q1 q2 q3 μ) (LatPlaq.LM N H a c1 c2 c3 ν))) :=
  plaq_same ρ (ρL2 N H ρ) N _ _ _ _ _ _ _ _
    (fun i j hi hj => ev2_plane N H ρ a c1 c2 c3 μ ha hμ0 hμ h1 h2 h3 i j hi hj)
    (fun i j hi hj => ev2_plane N H ρ a p1 p2 p3 ν ha hν0 hν k1 k2 k3 i j hi hj)
    (fun i j hi hj => ev2_plane N H ρ a q1 q2 q3 μ ha hμ0 hμ l1 l2 l3 i j hi hj)
    (fun i j hi hj => ev2_plane N H ρ a c1 c2 c3 ν ha hν0 hν h1 h2 h3 i j hi hj)

end LatPlaq2

#print axioms LatPlaq2.time_lo
#print axioms LatPlaq2.time_hi
#print axioms LatPlaq2.space_lo
#print axioms LatPlaq2.space_hi
#print axioms LatPlaq2.plane
