/-
  T333 piece Mot91. found/Mot91 -- the variables of F[x_1, ..., x_k] as elements, and substituting
  the variables for themselves is the identity (evG_vars).

  vars (k + 1) = x_(k+1) :: (vars k lifted as constants). At level k + 1, substituting vars maps
  each coefficient q (in level k) to the constant of q (Mot90 evG_nat with the constant map cH and
  induction), and Horner evaluation at x of the constants of p gives p back (Mot62 horner, Mot60
  mk_val).
    * vars; vars_len, evG_vars.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot90

namespace Found.Mot91

open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot60 (mk_val)
open Found.Mot62 (cH X horner)
open Found.Mot88 (tow)
open Found.Mot90 (evG cT evG_succ evG_nat map_pt)

section
variable {R : Type} (F : Fld R)

/-- The variables [x_k, ..., x_1] of level k. -/
def vars : (k : Nat) -> List (tow F k).T
  | 0 => []
  | k + 1 => X (tow F k).K (tow F k).Z :: (vars k).map (cH (tow F k).K (tow F k).Z).f

theorem vars_len : forall k, (vars F k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ ((DetN.len_map' _ (vars F k)).trans (vars_len k))

/-- Substituting the variables for themselves is the identity. -/
theorem evG_vars : forall (k : Nat) (p : (tow F k).T), (evG F k (tow F k) (cT F k) (vars F k)).f p = p
  | 0, _ => rfl
  | k + 1, p => by
    have e : p.1.map (evG F k (tow F (k + 1)) (cT F (k + 1)) ((vars F k).map (cH (tow F k).K (tow F k).Z).f)).f =
        p.1.map (cH (tow F k).K (tow F k).Z).f :=
      map_pt _ _ (fun q =>
        (evG_nat F (tow F k) (tow F (k + 1)) (cH (tow F k).K (tow F k).Z) k (cT F k) (vars F k) q).symm.trans
          (congrArg (cH (tow F k).K (tow F k).Z).f (evG_vars k q))) p.1
    have h1 := evG_succ F k (tow F (k + 1)) (cT F (k + 1)) (X (tow F k).K (tow F k).Z)
      ((vars F k).map (cH (tow F k).K (tow F k).Z).f) p
    rw [e] at h1
    exact h1.trans ((horner (tow F k).K (tow F k).Z p.1).trans (mk_val (tow F k).K (tow F k).Z p))

end

end Found.Mot91

#print axioms Found.Mot91.vars_len
#print axioms Found.Mot91.evG_vars
