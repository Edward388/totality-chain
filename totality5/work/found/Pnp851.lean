/-
  T330 piece 851. found/Pnp851 -- the tableau check as a family of local checks (route (a)-3: the
  witness of the circuit form of the method is the computation tableau, and checking it is a
  check per short index (t, j, b, p) that reads a constant number of table cells; this is the
  index set of the violation circuit of Pnp842 and Pnp848).

  A CNF is satisfied exactly when each of its clauses is (cnfv_iff). The window clauses of the
  tableau (Pnp9.windows) are satisfied by an assignment s exactly when for every t < T, j < W,
  b < k and p in {0,1}^(3k) the clause scl t j b p is (windows_iff); by Pnp237.scl_local each such
  clause reads only cells leftIdx W j, j, j + 1 at time t and the cell (t + 1, j, b).
    * and_true_l, and_true_r, cnfv_iff, windows_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp237

namespace Found.Pnp851

open Found.Pnp8 (clv cnfv allBits InL)
open Found.Pnp9 (V windows)
open Found.Pnp237 (Mem scl windows_succ succ_windows)

theorem and_true_l (a b : Bool) (h : (a && b) = true) : a = true := by
  cases a with
  | false => cases h
  | true => rfl

theorem and_true_r (a b : Bool) (h : (a && b) = true) : b = true := by
  cases a with
  | false => cases h
  | true => exact h

theorem cnfv_iff {α : Type} (s : α -> Bool) :
    forall F : List (List (Bool × α)), cnfv s F = true <-> forall c, Mem c F -> clv s c = true
  | [] => ⟨fun _ _ h => False.elim h, fun _ => rfl⟩
  | c :: F => by
    constructor
    · intro h c' hm
      have h1 := and_true_l _ _ h
      have h2 := and_true_r _ _ h
      cases hm with
      | inl e => rw [e]; exact h1
      | inr hm' => exact (cnfv_iff s F).1 h2 c' hm'
    · intro h
      show (clv s c && cnfv s F) = true
      rw [h c (Or.inl rfl), (cnfv_iff s F).2 (fun c' hm => h c' (Or.inr hm))]
      rfl

theorem windows_iff (delta : List Bool -> Nat -> Bool) (k W T : Nat) (s : V -> Bool) :
    cnfv s (windows delta k W T) = true <->
      forall t j b p, t < T -> j < W -> b < k -> InL p (allBits (k + (k + k))) -> clv s (scl delta k W t j b p) = true := by
  constructor
  · intro h t j b p ht hj hb hp
    exact (cnfv_iff s _).1 h _ (succ_windows delta k W T t j b p ht hj hb hp)
  · intro h
    refine (cnfv_iff s _).2 (fun c hm => ?_)
    match windows_succ delta k W T c hm with
    | ⟨t, j, b, p, ht, hj, hb, hp, e⟩ => rw [e]; exact h t j b p ht hj hb hp

end Found.Pnp851

#print axioms Found.Pnp851.and_true_l
#print axioms Found.Pnp851.and_true_r
#print axioms Found.Pnp851.cnfv_iff
#print axioms Found.Pnp851.windows_iff
