/-
  T330 piece 773. found/Pnp773 -- checking a whole run record locally (route (a)-2, step (ix-3):
  the run-record check behind the linear-overhead simulation of Santhanam's Lemmas 2.1 and 2.2).

  With J the set of all blocks, Pnp770.ppst_iff needs no recomputation: the guessed value of every
  block is checked against the local rule applied to the guessed values of its predecessors.
  So acceptance on block N holds iff there are a skeleton H with the true first entry and a record
  g of all block values such that for every j < N + 1 the value g j is the local rule on the
  record entries at prH b k H j, for every j < N the skeleton entry H (j + 1) is the one stored in
  g j, and g N is accepted (record_iff). Each universal branch reads only the entries at the
  predecessor list of one block (at most 2 k + 1 entries, Pnp762).
    * uJ_all, look_uJ_all, record_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp770

namespace Found.Pnp773

open Found.Pnp20 (Ins Cfg)
open Found.Pnp57 (ProgOK)
open Found.Pnp690 (look look_congr)
open Found.Pnp740 (skT)
open Found.Pnp741 (prH)
open Found.Pnp752 (V2 F2 v2)
open Found.Pnp755 (uJ)
open Found.Pnp770 (ppst_iff)

theorem uJ_all {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (g : Nat -> α) (j : Nat) :
    uJ d pr F (fun _ => true) g j = g j := rfl

theorem look_uJ_all {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (g : Nat -> α)
    (is : List Nat) : look (uJ d pr F (fun _ => true) g) is = look g is :=
  look_congr _ _ is (fun i _ => uJ_all d pr F g i)

/-- Acceptance iff some skeleton and some record of all block values pass every local check. -/
theorem record_iff (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k : Nat) (hok : ProgOK p k) (d : V2)
    (N : Nat) (Acc : V2 -> Bool) :
    Acc (v2 p b c k N) = true <->
      Exists fun H : Nat -> List (Prod Nat Nat) => Exists fun g : Nat -> V2 =>
        H 0 = skT p b c k 0 /\
        (forall j, j < N + 1 -> g j = F2 p b c k H j (look g (prH b k H j))) /\
        (forall j, j < N -> H (j + 1) = (g j).2) /\
        Acc (g N) = true := by
  refine (ppst_iff p b hb c k hok d (fun _ => true) N Acc).trans (Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨H, g, h0, hJ, hS, hA⟩ := h
    refine ⟨H, g, h0, fun j hj => ?_, fun j hj => hS j hj, hA⟩
    rw [hJ j hj rfl, look_uJ_all]
  · obtain ⟨H, g, h0, hJ, hS, hA⟩ := h
    refine ⟨H, g, h0, fun j hj _ => ?_, fun j hj => hS j hj, hA⟩
    rw [look_uJ_all]
    exact hJ j hj

end Found.Pnp773

#print axioms Found.Pnp773.uJ_all
#print axioms Found.Pnp773.look_uJ_all
#print axioms Found.Pnp773.record_iff
