/-
  T330 piece 2287. found/Pnp2287 -- cell 3 bridge M2: satisfiability over a function zero outside the first m
  variables is satisfiability over a bit string of length m.

  The value of an ACC0 formula depends only on the values of the assignment (evA_ext, with allA_ext, anyA_ext
  and cntM_ext, by mutual structural recursion, pointwise and without function extensionality). The bit string
  of the first m values of x read through asg gives x at every position below m and false above (asg_posR,
  asg_posR_hi). So a formula has a satisfying function that is false outside the first m variables exactly when
  it has a satisfying bit string of length m read through asg (sat_asg): the input form of the satisfiability
  decision (window 4, sat_dec) is the input form of the truth tables of Pnp824 (tabA m f, from asg y).
    * evA_ext, allA_ext, anyA_ext, cntM_ext, asg_posR, asg_hi, len_mapP, asg_posR_hi, sat_asg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2286
import found.Pnp827

namespace Found.Pnp2287

set_option autoImplicit false

open Found.Pnp815 (AF AFL evA allA anyA cntM)
open Found.Pnp191 (asg)
open Found.Pnp2278 (posR len_posR)

mutual
theorem evA_ext (x x' : Nat -> Bool) (h : forall i, x i = x' i) : forall f : AF, evA x f = evA x' f
  | .var i => h i
  | .neg f => by
    unfold evA
    rw [evA_ext x x' h f]
  | .andG l => by
    unfold evA
    exact allA_ext x x' h l
  | .orG l => by
    unfold evA
    exact anyA_ext x x' h l
  | .modG m l => by
    unfold evA
    rw [cntM_ext x x' h m l]
theorem allA_ext (x x' : Nat -> Bool) (h : forall i, x i = x' i) : forall l : AFL, allA x l = allA x' l
  | .nil => rfl
  | .cons f l => by
    unfold allA
    rw [evA_ext x x' h f, allA_ext x x' h l]
theorem anyA_ext (x x' : Nat -> Bool) (h : forall i, x i = x' i) : forall l : AFL, anyA x l = anyA x' l
  | .nil => rfl
  | .cons f l => by
    unfold anyA
    rw [evA_ext x x' h f, anyA_ext x x' h l]
theorem cntM_ext (x x' : Nat -> Bool) (h : forall i, x i = x' i) (m : Nat) : forall l : AFL, cntM x m l = cntM x' m l
  | .nil => rfl
  | .cons f l => by
    unfold cntM
    rw [evA_ext x x' h f, cntM_ext x x' h m l]
end

theorem asg_posR (x : Nat -> Bool) : forall (s p i : Nat), i < s -> asg ((posR p s).map x) i = x (p + i)
  | 0, _, _, h => nomatch h
  | _ + 1, p, 0, _ => rfl
  | s + 1, p, i + 1, h => by
    show asg ((posR (p + 1) s).map x) i = x (p + (i + 1))
    rw [asg_posR x s (p + 1) i (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm, Nat.add_assoc]

theorem asg_hi : forall (y : List Bool) (i : Nat), y.length <= i -> asg y i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => nomatch h
  | _ :: y, i + 1, h => asg_hi y i (Nat.le_of_succ_le_succ h)

theorem len_mapP (x : Nat -> Bool) : forall (s p : Nat), ((posR p s).map x).length = s
  | 0, _ => rfl
  | s + 1, p => congrArg Nat.succ (len_mapP x s (p + 1))

theorem asg_posR_hi (x : Nat -> Bool) (s p i : Nat) (h : s <= i) : asg ((posR p s).map x) i = false :=
  asg_hi _ i (by rw [len_mapP x s p]; exact h)

/-- Satisfiable by a function false outside the first m variables iff satisfiable by a bit string of length m. -/
theorem sat_asg (m : Nat) (f : AF) :
    Iff (Exists fun x : Nat -> Bool => (forall i, m <= i -> x i = false) /\ evA x f = true)
      (Exists fun y : List Bool => y.length = m /\ evA (asg y) f = true) := by
  refine Iff.intro (fun hx => ?_) (fun hy => ?_)
  · cases hx with
    | intro x hx =>
      refine Exists.intro ((posR 0 m).map x) (And.intro (len_mapP x m 0) ?_)
      refine (evA_ext _ x (fun i => ?_) f).trans hx.2
      cases Nat.lt_or_ge i m with
      | inl hl => rw [asg_posR x m 0 i hl, Nat.zero_add]
      | inr hg => rw [asg_posR_hi x m 0 i hg, hx.1 i hg]
  · cases hy with
    | intro y hy =>
      exact Exists.intro (asg y) (And.intro (fun i hi => asg_hi y i (by rw [hy.1]; exact hi)) hy.2)

end Found.Pnp2287

#print axioms Found.Pnp2287.evA_ext
#print axioms Found.Pnp2287.allA_ext
#print axioms Found.Pnp2287.anyA_ext
#print axioms Found.Pnp2287.cntM_ext
#print axioms Found.Pnp2287.asg_posR
#print axioms Found.Pnp2287.asg_hi
#print axioms Found.Pnp2287.len_mapP
#print axioms Found.Pnp2287.asg_posR_hi
#print axioms Found.Pnp2287.sat_asg
