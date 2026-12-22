/-
  ym/StrongSU2 — T45C-g5: the strong-coupling mass gap of ym/StrongGap for the gauge group SU(2) with its Haar integral
  (stmt/clay/HaarOKSU2).  All hypotheses of the general statement are discharged, so the general statement is not
  empty: SU(2) is a gauge group, its equations involve only the matrix entries, its Haar integral exists, and the
  time-like plaquette is a local observable (ym/LocWit).
    chkP, chkP_ok   a Boolean test that polynomials involve only the matrix entries
    su2_only        the equations of SU(2) pass it
    plaq_isLoc      the plaquette is a local observable (IsLoc)
    su2_gap         **the gap for every finite family of local observables of the SU(2) theory**
    su2_plaq        the gap for the plaquette
  Lean 4 core only, no axioms.
-/
import ym.StrongGap
import ym.LocWit
import stmt.clay.T45CWit

namespace StrongSU2

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP LinkIntegral
  LocFam LocAlg LocVac GapInf StrongGap HaarOKSU2 T45CWit

def chkM (N : Nat) : List Nat → Bool
  | [] => true
  | v :: r => cond (isX N v) (chkM N r) false

def chkP (N : Nat) : MP → Bool
  | [] => true
  | t :: r => cond (chkM N t.2) (chkP N r) false

def chkL (N : Nat) : List MP → Bool
  | [] => true
  | p :: r => cond (chkP N p) (chkL N r) false

theorem cond_split : ∀ a b : Bool, cond a b false = true → a = true ∧ b = true
  | true, _, h => ⟨rfl, h⟩
  | false, _, h => Bool.noConfusion h

theorem chkM_ok (N : Nat) : ∀ m : List Nat, chkM N m = true → ∀ v, v ∈ m → isX N v = true
  | [], _, _, hv => nomatch hv
  | w :: r, h, v, hv => by
    have s := cond_split _ _ h
    cases hv with
    | head => exact s.1
    | tail _ h' => exact chkM_ok N r s.2 v h'

theorem chkP_ok (N : Nat) : ∀ p : MP, chkP N p = true → OnlyX N p
  | [], _ => fun _ ht => nomatch ht
  | t :: r, h => fun t' ht => by
    have s := cond_split _ _ h
    cases ht with
    | head => exact chkM_ok N t.2 s.1
    | tail _ h' => exact chkP_ok N r s.2 t' h'

theorem chkL_ok (N : Nat) : ∀ l : List MP, chkL N l = true → ∀ p, p ∈ l → OnlyX N p
  | [], _, _, hp => nomatch hp
  | q :: r, h, p, hp => by
    have s := cond_split _ _ h
    cases hp with
    | head => exact chkP_ok N q s.1
    | tail _ h' => exact chkL_ok N r s.2 p h'

/-- **the equations of SU(2) involve only the matrix entries** -/
theorem su2_only : ∀ f, f ∈ SU2.all → OnlyX SU2.N f := chkL_ok SU2.N SU2.all (by decide +kernel)

/-- the time-like plaquette is a local observable -/
theorem plaq_isLoc (G : GG) (h : MP → Q) (hh : HaarOK G h) (hN : 0 < G.N) (w c1 c2 c3 ν d1 d2 d3 : Nat) (hw : 2 ≤ w)
    (c : LatQuad.Cd w c1 c2 c3 ν d1 d2 d3) : IsLoc G h hh (fun H => CSPlaq.wT G.N H 0 c1 c2 c3 ν d1 d2 d3) := by
  have l := LocWit.plaq_loc G h hh hN w c1 c2 c3 ν d1 d2 d3 hw c
  exact ⟨ratR.one, w, 1, _, one_nn, ⟨l.lb, l.vars, l.bd, l.same⟩⟩

/-- **the mass gap of the SU(2) lattice theory at strong coupling, for every finite family of local observables** -/
theorem su2_gap : ∃ β0, qpos β0 ∧ ∀ β, ratO.le ratR.zero β → ratO.le β β0 →
    ∀ fam : List (Q × List (Nat → MP)), (∀ t, t ∈ fam → ∀ F, F ∈ t.2 → IsLoc SU2 haarSU2 haar_ok F) →
      ∃ w m : Nat, ∀ a0 t : Nat,
        let F : Nat → MP := fun H => famF H fam
        RNonneg (rSub (rScale (pwR ratR r3 t)
            (Cvac SU2 haarSU2 haar_ok β (w + m + (a0 + 2) + t + 2) (lo SU2 F (a0 + 2)) (mir SU2 F (a0 + 2)) (lo SU2 F 0)))
          (Cvac SU2 haarSU2 haar_ok β (w + m + (a0 + 2) + t + 2) (lo SU2 F (a0 + 2)) (mir SU2 F (a0 + 2 + t)) (lo SU2 F 0))) := by
  obtain ⟨β0, hβ0, H⟩ := strong_gap_holds
  exact ⟨β0, hβ0, fun β hβ hββ => H SU2 su2_gauge_haar.1 su2_only haarSU2 haar_ok β hβ hββ⟩

/-- the same for the plaquette -/
theorem su2_plaq (c1 c2 c3 ν d1 d2 d3 w : Nat) (hw : 2 ≤ w) (c : LatQuad.Cd w c1 c2 c3 ν d1 d2 d3) :
    ∃ β0, qpos β0 ∧ ∀ β, ratO.le ratR.zero β → ratO.le β β0 → ∃ w' m : Nat, ∀ a0 t : Nat,
      let F : Nat → MP := fun H => famF H [(ratR.one, [fun H => CSPlaq.wT SU2.N H 0 c1 c2 c3 ν d1 d2 d3])]
      RNonneg (rSub (rScale (pwR ratR r3 t)
          (Cvac SU2 haarSU2 haar_ok β (w' + m + (a0 + 2) + t + 2) (lo SU2 F (a0 + 2)) (mir SU2 F (a0 + 2)) (lo SU2 F 0)))
        (Cvac SU2 haarSU2 haar_ok β (w' + m + (a0 + 2) + t + 2) (lo SU2 F (a0 + 2)) (mir SU2 F (a0 + 2 + t)) (lo SU2 F 0))) := by
  obtain ⟨β0, hβ0, H⟩ := su2_gap
  refine ⟨β0, hβ0, fun β hβ hββ => H β hβ hββ _ (fun t ht F hF => ?_)⟩
  cases ht with
  | head =>
    cases hF with
    | head => exact plaq_isLoc SU2 haarSU2 haar_ok (Nat.succ_pos 1) w c1 c2 c3 ν d1 d2 d3 hw c
    | tail _ h => exact nomatch h
  | tail _ h => exact nomatch h

end StrongSU2

#print axioms StrongSU2.su2_only
#print axioms StrongSU2.plaq_isLoc
#print axioms StrongSU2.su2_gap
#print axioms StrongSU2.su2_plaq
