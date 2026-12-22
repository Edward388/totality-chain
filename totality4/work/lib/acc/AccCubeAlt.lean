/-
  lib/acc/AccCubeAlt.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 198 (wall W34a, the
  Tardos–Barrington route, step A1): the exact alternating identity on the Boolean cube. For a gate with subset
  coefficients a (value gv0 a Y d on the true set Y, lib/acc/AccCube2), the values summed over the even subsets
  of U equal the values summed over the odd subsets whenever d < |U| (alt_eq) — the integer form of "a polynomial
  of degree below m has zero top Möbius coefficient", with no subtraction. Splitting off the first element
  exchanges the two parities and leaves a degree-(d−1) identity for the link (EO_cons).
    pw2, EvS, OdS, EO_cons, gv0_zero_cons, EO_zero, alt_eq, alt_mod
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCube2

namespace LibAccCubeAlt
open LibMod LibAccSubs LibAccDegDSym LibAccCube2

/-- (even subsets, odd subsets) of a list. -/
def pw2 : List Nat → List (List Nat) × List (List Nat)
  | [] => ([[]], [])
  | x :: l => ((pw2 l).1 ++ (pw2 l).2.map (List.cons x), (pw2 l).2 ++ (pw2 l).1.map (List.cons x))

def EvS (a : List Nat → Nat) (U : List Nat) (d : Nat) : Nat := sumLL (fun Y => gv0 a Y d) (pw2 U).1

def OdS (a : List Nat → Nat) (U : List Nat) (d : Nat) : Nat := sumLL (fun Y => gv0 a Y d) (pw2 U).2

theorem EO_cons (a : List Nat → Nat) (x : Nat) (U : List Nat) (d : Nat) :
    EvS a (x :: U) (d + 1) = EvS a U (d + 1) + (OdS a U (d + 1) + OdS (fun T => a (x :: T)) U d) ∧
    OdS a (x :: U) (d + 1) = OdS a U (d + 1) + (EvS a U (d + 1) + EvS (fun T => a (x :: T)) U d) := by
  constructor
  · show sumLL (fun Y => gv0 a Y (d + 1)) ((pw2 U).1 ++ (pw2 U).2.map (List.cons x)) = _
    rw [sumL_app, sumL_map,
      sumL_congr (fun T => gv0 a (x :: T) (d + 1)) (fun T => gv0 a T (d + 1) + gv0 (fun T => a (x :: T)) T d) _
        (fun T _ => gv0_cons a x T d), sumL_add]
    rfl
  · show sumLL (fun Y => gv0 a Y (d + 1)) ((pw2 U).2 ++ (pw2 U).1.map (List.cons x)) = _
    rw [sumL_app, sumL_map,
      sumL_congr (fun T => gv0 a (x :: T) (d + 1)) (fun T => gv0 a T (d + 1) + gv0 (fun T => a (x :: T)) T d) _
        (fun T _ => gv0_cons a x T d), sumL_add]
    rfl

theorem gv0_zero_cons (a : List Nat → Nat) (x : Nat) (T : List Nat) : gv0 a (x :: T) 0 = gv0 a T 0 := by
  show sumLL a (subs 0 (x :: T)) = sumLL a (subs 0 T)
  rw [subs_zero, subs_zero]

theorem EO_zero (a : List Nat → Nat) (x : Nat) (U : List Nat) :
    EvS a (x :: U) 0 = EvS a U 0 + OdS a U 0 ∧ OdS a (x :: U) 0 = OdS a U 0 + EvS a U 0 := by
  constructor
  · show sumLL (fun Y => gv0 a Y 0) ((pw2 U).1 ++ (pw2 U).2.map (List.cons x)) = _
    rw [sumL_app, sumL_map, sumL_congr (fun T => gv0 a (x :: T) 0) (fun T => gv0 a T 0) _
      (fun T _ => gv0_zero_cons a x T)]
    rfl
  · show sumLL (fun Y => gv0 a Y 0) ((pw2 U).2 ++ (pw2 U).1.map (List.cons x)) = _
    rw [sumL_app, sumL_map, sumL_congr (fun T => gv0 a (x :: T) 0) (fun T => gv0 a T 0) _
      (fun T _ => gv0_zero_cons a x T)]
    rfl

/-- **Alternating identity.** Even-subset sum = odd-subset sum for a gate of degree below |U|. -/
theorem alt_eq : ∀ (U : List Nat) (a : List Nat → Nat) (d : Nat), d < U.length → EvS a U d = OdS a U d
  | [], _, d, h => absurd h (Nat.not_lt_zero d)
  | x :: U, a, 0, _ => by
    rw [(EO_zero a x U).1, (EO_zero a x U).2]
    exact Nat.add_comm _ _
  | x :: U, a, d + 1, h => by
    rw [(EO_cons a x U d).1, (EO_cons a x U d).2, alt_eq U (fun T => a (x :: T)) d (Nat.lt_of_succ_lt_succ h)]
    generalize EvS a U (d + 1) = p; generalize OdS a U (d + 1) = q
    generalize OdS (fun T => a (x :: T)) U d = r
    lib_nat

/-- the identity read modulo any m. -/
theorem alt_mod (m : Nat) (U : List Nat) (a : List Nat → Nat) (d : Nat) (h : d < U.length) :
    md m (EvS a U d) = md m (OdS a U d) := congrArg (md m) (alt_eq U a d h)

end LibAccCubeAlt

#print axioms LibAccCubeAlt.EO_cons
#print axioms LibAccCubeAlt.gv0_zero_cons
#print axioms LibAccCubeAlt.EO_zero
#print axioms LibAccCubeAlt.alt_eq
#print axioms LibAccCubeAlt.alt_mod
