/-
  ym/LatPlaq — T45C-g7d step 3e: the torus time reflection on the plaquettes.  With LM t c μ the matrix of variables
  of the link (t, c₁, c₂, c₃, μ) and ρL the reflected evaluation (LatEv):
    time_plaq    a < H, a + b + 1 = 2H: the time-like plaquette with base time a at ρL has the value of the
                 plaquette with base time b at ρ (spatial site c, its neighbour c′ in direction ν)
    space_plaq   0 < a < H, a + b = 2H: a space-like plaquette at time a at ρL has the value of the one at time b
    plane_plaq   a space-like plaquette at time 0 or H keeps its value
  Lean 4 core only, no axioms.
-/
import ym.LatEv
import ym.PlaqRefl
import ym.TorusSh

namespace LatPlaq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqEv PlaqRefl TorusRefl LatEv

/-- the matrix of variables of the link (t, c₁, c₂, c₃, μ) -/
def LM (N H t c1 c2 c3 μ : Nat) : CM := cmVar N (idxL H t c1 c2 c3 μ * (2 * N * N))

theorem lt_add_pos (n : Nat) : ∀ k, 0 < k → n < n + k
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | k + 1, _ => Nat.lt_succ_of_le (Nat.le_add_right n k)

theorem nxt_succ (H c : Nat) (h : c + 1 < 2 * H) : TorusSh.nxt H c = c + 1 := by
  unfold TorusSh.nxt; rw [if_neg (Nat.ne_of_lt h)]

theorem nxt_zero (H c : Nat) (h : c + 1 = 2 * H) : TorusSh.nxt H c = 0 := by
  unfold TorusSh.nxt; rw [if_pos h]

theorem H_lt (H a : Nat) (ha : a < H) : H < 2 * H := by
  rw [show 2 * H = H + H by lib_nat]
  exact lt_add_pos H H (Nat.lt_of_le_of_lt (Nat.zero_le a) ha)

/-- **the reflected time-like plaquette** -/
theorem time_plaq (N H : Nat) (ρ : Nat → Q) (a b : Nat) (ha : a < H) (e : a + b + 1 = 2 * H)
    (c1 c2 c3 d1 d2 d3 ν : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (k1 : d1 < 2 * H) (k2 : d2 < 2 * H) (k3 : d3 < 2 * H) (hν0 : ν ≠ 0) (hν : ν < 4) :
    evP (ρL N H ρ) (reTr N (plaqCM N (LM N H a c1 c2 c3 0) (LM N H (TorusSh.nxt H a) c1 c2 c3 ν)
        (LM N H a d1 d2 d3 0) (LM N H a c1 c2 c3 ν))) =
      evP ρ (reTr N (plaqCM N (LM N H b c1 c2 c3 0) (LM N H (TorusSh.nxt H b) c1 c2 c3 ν)
        (LM N H b d1 d2 d3 0) (LM N H b c1 c2 c3 ν))) := by
  have hH := H_lt H a ha
  have ha1 : a + 1 < 2 * H := Nat.lt_of_le_of_lt ha hH
  refine plaq_reflB ρ (ρL N H ρ) N _ _ _ _ _ _ _ _ (fun i j hi hj => ev_time N H ρ a b c1 c2 c3 ha e h1 h2 h3 i j hi hj)
    (fun i j hi hj => ?_) (fun i j hi hj => ev_time N H ρ a b d1 d2 d3 ha e k1 k2 k3 i j hi hj) (fun i j hi hj => ?_)
  · -- the space-like link at time a + 1 goes to the one at time b
    unfold LM
    rw [nxt_succ H a ha1]
    cases Nat.lt_or_ge (a + 1) H with
    | inl hlt =>
      exact ev_space N H ρ (a + 1) b c1 c2 c3 ν (Nat.succ_pos a) hlt
        ((show a + 1 + b = a + b + 1 by lib_nat).trans e) hν0 hν h1 h2 h3 i j hi hj
    | inr hge =>
      have eH : a + 1 = H := Nat.le_antisymm ha hge
      have eb : b = H := TorusIdx.add_right_cancel' H
        ((show b + H = a + b + 1 by rw [← eH]; lib_nat).trans (e.trans (by lib_nat)))
      rw [eH, eb]
      exact ev_plane N H ρ H c1 c2 c3 ν (Or.inr rfl) hν0 hν h1 h2 h3 i j hi hj
  · -- the space-like link at time a goes to the one at time b + 1
    unfold LM
    cases a with
    | zero =>
      have eb : b + 1 = 2 * H := (show b + 1 = 0 + b + 1 by lib_nat).trans e
      rw [nxt_zero H b eb]
      exact ev_plane N H ρ 0 c1 c2 c3 ν (Or.inl rfl) hν0 hν h1 h2 h3 i j hi hj
    | succ a' =>
      have e' : a' + 1 + (b + 1) = 2 * H := (show a' + 1 + (b + 1) = a' + 1 + b + 1 by lib_nat).trans e
      have hb : b + 1 < 2 * H := by
        rw [← e', show a' + 1 + (b + 1) = (b + 1) + (a' + 1) by lib_nat]
        exact lt_add_pos _ _ (Nat.succ_pos a')
      rw [nxt_succ H b hb]
      exact ev_space N H ρ (a' + 1) (b + 1) c1 c2 c3 ν (Nat.succ_pos a') ha e' hν0 hν h1 h2 h3 i j hi hj

/-- **the reflected space-like plaquette (lower, off the planes)** -/
theorem space_plaq (N H : Nat) (ρ : Nat → Q) (a b : Nat) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H)
    (μ ν : Nat) (hμ0 : μ ≠ 0) (hμ : μ < 4) (hν0 : ν ≠ 0) (hν : ν < 4)
    (c1 c2 c3 p1 p2 p3 q1 q2 q3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (k1 : p1 < 2 * H) (k2 : p2 < 2 * H) (k3 : p3 < 2 * H) (l1 : q1 < 2 * H) (l2 : q2 < 2 * H) (l3 : q3 < 2 * H) :
    evP (ρL N H ρ) (reTr N (plaqCM N (LM N H a c1 c2 c3 μ) (LM N H a p1 p2 p3 ν) (LM N H a q1 q2 q3 μ)
        (LM N H a c1 c2 c3 ν))) =
      evP ρ (reTr N (plaqCM N (LM N H b c1 c2 c3 μ) (LM N H b p1 p2 p3 ν) (LM N H b q1 q2 q3 μ)
        (LM N H b c1 c2 c3 ν))) :=
  plaq_same ρ (ρL N H ρ) N _ _ _ _ _ _ _ _
    (fun i j hi hj => ev_space N H ρ a b c1 c2 c3 μ h0 ha e hμ0 hμ h1 h2 h3 i j hi hj)
    (fun i j hi hj => ev_space N H ρ a b p1 p2 p3 ν h0 ha e hν0 hν k1 k2 k3 i j hi hj)
    (fun i j hi hj => ev_space N H ρ a b q1 q2 q3 μ h0 ha e hμ0 hμ l1 l2 l3 i j hi hj)
    (fun i j hi hj => ev_space N H ρ a b c1 c2 c3 ν h0 ha e hν0 hν h1 h2 h3 i j hi hj)

/-- **a space-like plaquette on a fixed plane keeps its value** -/
theorem plane_plaq (N H : Nat) (ρ : Nat → Q) (a : Nat) (ha : a = 0 ∨ a = H)
    (μ ν : Nat) (hμ0 : μ ≠ 0) (hμ : μ < 4) (hν0 : ν ≠ 0) (hν : ν < 4)
    (c1 c2 c3 p1 p2 p3 q1 q2 q3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (k1 : p1 < 2 * H) (k2 : p2 < 2 * H) (k3 : p3 < 2 * H) (l1 : q1 < 2 * H) (l2 : q2 < 2 * H) (l3 : q3 < 2 * H) :
    evP (ρL N H ρ) (reTr N (plaqCM N (LM N H a c1 c2 c3 μ) (LM N H a p1 p2 p3 ν) (LM N H a q1 q2 q3 μ)
        (LM N H a c1 c2 c3 ν))) =
      evP ρ (reTr N (plaqCM N (LM N H a c1 c2 c3 μ) (LM N H a p1 p2 p3 ν) (LM N H a q1 q2 q3 μ)
        (LM N H a c1 c2 c3 ν))) :=
  plaq_same ρ (ρL N H ρ) N _ _ _ _ _ _ _ _
    (fun i j hi hj => ev_plane N H ρ a c1 c2 c3 μ ha hμ0 hμ h1 h2 h3 i j hi hj)
    (fun i j hi hj => ev_plane N H ρ a p1 p2 p3 ν ha hν0 hν k1 k2 k3 i j hi hj)
    (fun i j hi hj => ev_plane N H ρ a q1 q2 q3 μ ha hμ0 hμ l1 l2 l3 i j hi hj)
    (fun i j hi hj => ev_plane N H ρ a c1 c2 c3 ν ha hν0 hν h1 h2 h3 i j hi hj)

end LatPlaq

#print axioms LatPlaq.lt_add_pos
#print axioms LatPlaq.nxt_succ
#print axioms LatPlaq.nxt_zero
#print axioms LatPlaq.H_lt
#print axioms LatPlaq.time_plaq
#print axioms LatPlaq.space_plaq
#print axioms LatPlaq.plane_plaq
