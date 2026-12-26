/-
  T330 piece 2690. found/Pnp2690 -- H67 path (i), piece K6d-13s: prefix search finds a member.
  An oracle A u k that answers "u extends by k more bits to a word with property P" (the shape of Pnp2689.pre_iff)
  lets one build a word bit by bit: try u ++ [false], else take u ++ [true] (goS). If some word of length k extends
  u with P, the search ends with a word of length |u| + k that has P (goS_ok). With the oracle PreL of Pnp2689 this
  finds the code consistent with f on the points met; it asks k questions, so under NP_RM in P/poly it is done by
  k circuits of the size given by the hypothesis.
    * goS, len_goS, goS_ok, pre_search.
  CIC dependence: none.
-/
import found.Pnp2689
namespace Found.Pnp2690
set_option autoImplicit false
open Found.Pnp8 (InL)
open Found.Owf140 (app_assoc')
open Found.Pnp2665 (CdW)
open Found.Pnp2679 (Qof)

/-- Bit-by-bit search with the oracle A. -/
def goS (A : List Bool -> Nat -> Bool) : Nat -> List Bool -> List Bool
  | 0, u => u
  | k + 1, u => cond (A (u ++ [false]) k) (goS A k (u ++ [false])) (goS A k (u ++ [true]))

theorem len_app1 (u : List Bool) (b : Bool) : (u ++ [b]).length = u.length + 1 :=
  Found.Pnp2621.len_app' u [b]

theorem len_goS (A : List Bool -> Nat -> Bool) : forall (k : Nat) (u : List Bool), (goS A k u).length = u.length + k
  | 0, _ => rfl
  | k + 1, u => by
    show (cond (A (u ++ [false]) k) (goS A k (u ++ [false])) (goS A k (u ++ [true]))).length = u.length + (k + 1)
    cases A (u ++ [false]) k with
    | true => show (goS A k (u ++ [false])).length = _; rw [len_goS A k, len_app1, Nat.add_right_comm, Nat.add_assoc]
    | false => show (goS A k (u ++ [true])).length = _; rw [len_goS A k, len_app1, Nat.add_right_comm, Nat.add_assoc]

/-- **The search succeeds.** -/
theorem goS_ok (P : List Bool -> Prop) (A : List Bool -> Nat -> Bool)
    (hA : forall u k, A u k = true <-> Exists fun w : List Bool => w.length = k /\ P (u ++ w)) :
    forall (k : Nat) (u : List Bool), (Exists fun w : List Bool => w.length = k /\ P (u ++ w)) -> P (goS A k u)
  | 0, u, ⟨w, hw, hp⟩ => by
    cases w with
    | nil => show P u; rw [Found.Owf125.app_nil' u] at hp; exact hp
    | cons _ _ => exact Nat.noConfusion hw
  | k + 1, u, ⟨w, hw, hp⟩ => by
    show P (cond (A (u ++ [false]) k) (goS A k (u ++ [false])) (goS A k (u ++ [true])))
    cases ea : A (u ++ [false]) k with
    | true => exact goS_ok P A hA k _ ((hA _ k).mp ea)
    | false =>
      cases w with
      | nil => exact Nat.noConfusion hw
      | cons b w' =>
        have hw' : w'.length = k := Nat.succ.inj hw
        cases b with
        | false =>
          have : A (u ++ [false]) k = true := (hA _ k).mpr ⟨w', hw', by rw [app_assoc']; exact hp⟩
          rw [ea] at this; exact Bool.noConfusion this
        | true => exact goS_ok P A hA k _ ⟨w', hw', by rw [app_assoc']; exact hp⟩

/-- **The prefix search with PreL finds a consistent code.** -/
theorem pre_search (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool))
    (h : Exists fun w : List Bool => w.length = L /\ InL w (CdW n L L f q)) :
    InL (goS (fun u k => Found.Pnp2689.PreL (Found.Pnp2689.pIn u k n L (Qof f q))) L []) (CdW n L L f q) :=
  goS_ok (fun w => InL w (CdW n L L f q)) _ (fun u k => Found.Pnp2689.pre_iff u k n L f q) L [] h

end Found.Pnp2690

#print axioms Found.Pnp2690.len_app1
#print axioms Found.Pnp2690.len_goS
#print axioms Found.Pnp2690.goS_ok
#print axioms Found.Pnp2690.pre_search
