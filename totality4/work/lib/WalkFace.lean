/-
  lib/WalkFace.lean — T46 shared library: faces of a shuffle path (agent1 SC S4e, Eilenberg–Zilber is a cochain map).
  For a shuffle w = u ++ s :: s' :: v, the face of walk_w at the vertex between the steps s, s' is:
    corner_face, ssg_swap   (true, false) and (false, true): the same simplex for w and the swapped shuffle,
                            whose signs are opposite (these faces cancel in pairs)
    face_tt                 (true, true): the walk of the face of a without vertex (ntrue u + 1)
    face_ff                 (false, false): the walk of the face of b without vertex (nfalse u + 1)
    face_first_t/f          the first face is the walk from the second vertex
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ShufSign

namespace LibWalkFace
open DetChain LibRing LibSum SimpCup SimpCob LibShufPath LibAWEZ LibShufSign

def nfalse : List Bool → Nat
  | [] => 0
  | true :: w => nfalse w
  | false :: w => nfalse w + 1

variable (pr : Nat → Nat → Nat)

theorem walk_nil_r : ∀ (A : List Nat) (w : List Bool), walk pr A [] w = []
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: _, true :: _ => rfl
  | _ :: _, false :: _ => rfl

theorem walk_nil_l : ∀ (B : List Nat) (w : List Bool), walk pr [] B w = []
  | [], w => walk_nil_r pr [] w
  | _ :: _, [] => rfl
  | _ :: _, _ :: _ => rfl

/-- a corner (true, false) and the swapped corner (false, true) have the same face. -/
theorem corner_face : ∀ (u : List Bool) (v : List Bool) (A B : List Nat),
    del (walk pr A B (u ++ true :: false :: v)) (u.length + 1) = del (walk pr A B (u ++ false :: true :: v)) (u.length + 1)
  | [], v, [], _ => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, _ :: _, [] => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, [_], [_] => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, [_], _ :: _ :: _ => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, _ :: _ :: _, [_] => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, _ :: _ :: _, _ :: _ :: _ => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | _ :: _, _, [], _ => rfl
  | _ :: _, _, _ :: _, [] => rfl
  | true :: u, v, x :: a, y :: b => by
    show pr x y :: del (walk pr a (y :: b) (u ++ true :: false :: v)) (u.length + 1)
      = pr x y :: del (walk pr a (y :: b) (u ++ false :: true :: v)) (u.length + 1)
    rw [corner_face u v a (y :: b)]
  | false :: u, v, x :: a, y :: b => by
    show pr x y :: del (walk pr (x :: a) b (u ++ true :: false :: v)) (u.length + 1)
      = pr x y :: del (walk pr (x :: a) b (u ++ false :: true :: v)) (u.length + 1)
    rw [corner_face u v (x :: a) b]

theorem ntrue_swap : ∀ (u v : List Bool), ntrue (u ++ false :: true :: v) = ntrue (u ++ true :: false :: v)
  | [], _ => rfl
  | true :: u, v => congrArg Nat.succ (ntrue_swap u v)
  | false :: u, v => ntrue_swap u v

variable {R : Type} (K : CRing R)

/-- swapping a corner changes the sign of the shuffle. -/
theorem ssg_swap : ∀ (u v : List Bool), ssg K (u ++ false :: true :: v) = K.neg (ssg K (u ++ true :: false :: v))
  | [], v => by
    show K.mul (K.neg (sg K (ntrue v))) (ssg K v) = K.neg (K.mul (sg K (ntrue v)) (ssg K v))
    lib_ring
  | true :: u, v => ssg_swap u v
  | false :: u, v => by
    show K.mul (sg K (ntrue (u ++ false :: true :: v))) (ssg K (u ++ false :: true :: v))
      = K.neg (K.mul (sg K (ntrue (u ++ true :: false :: v))) (ssg K (u ++ true :: false :: v)))
    rw [ntrue_swap u v, ssg_swap u v]
    lib_ring

/-- two true steps in a row: the face is the walk along the face of a. -/
theorem face_tt : ∀ (u v : List Bool) (A B : List Nat),
    del (walk pr A B (u ++ true :: true :: v)) (u.length + 1) = walk pr (del A (ntrue u + 1)) B (u ++ true :: v)
  | [], v, [], _ => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, _ :: _, [] => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, [_], _ :: _ => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, [_, _], _ :: _ => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, _ :: _ :: _ :: _, _ :: _ => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | _ :: _, _, [], _ => rfl
  | u, v, _ :: a, [] => by
    rw [walk_nil_r, walk_nil_r]
    rfl
  | true :: u, v, x :: a, y :: b => by
    show pr x y :: del (walk pr a (y :: b) (u ++ true :: true :: v)) (u.length + 1)
      = pr x y :: walk pr (del a (ntrue u + 1)) (y :: b) (u ++ true :: v)
    rw [face_tt u v a (y :: b)]
  | false :: u, v, x :: a, y :: b => by
    show pr x y :: del (walk pr (x :: a) b (u ++ true :: true :: v)) (u.length + 1)
      = pr x y :: walk pr (x :: del a (ntrue u)) b (u ++ true :: v)
    rw [face_tt u v (x :: a) b]
    rfl

/-- two false steps in a row: the face is the walk along the face of b. -/
theorem face_ff : ∀ (u v : List Bool) (A B : List Nat),
    del (walk pr A B (u ++ false :: false :: v)) (u.length + 1) = walk pr A (del B (nfalse u + 1)) (u ++ false :: v)
  | u, v, [], B => by rw [walk_nil_l, walk_nil_l]; rfl
  | [], v, _ :: _, [] => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, _ :: _, [_] => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, _ :: _, [_, _] => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | [], v, _ :: _, _ :: _ :: _ :: _ => by cases v with | nil => rfl | cons s v => cases s <;> rfl
  | _ :: _, _, _ :: _, [] => rfl
  | true :: u, v, x :: a, y :: b => by
    show pr x y :: del (walk pr a (y :: b) (u ++ false :: false :: v)) (u.length + 1)
      = walk pr (x :: a) (y :: del b (nfalse u)) (true :: (u ++ false :: v))
    rw [face_ff u v a (y :: b)]
    rfl
  | false :: u, v, x :: a, y :: b => by
    show pr x y :: del (walk pr (x :: a) b (u ++ false :: false :: v)) (u.length + 1)
      = pr x y :: walk pr (x :: a) (del b (nfalse u + 1)) (u ++ false :: v)
    rw [face_ff u v (x :: a) b]

theorem face_first_t (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (v : List Bool) :
    del (walk pr (x :: a) (y :: b) (true :: v)) 0 = walk pr a (y :: b) v := rfl

theorem face_first_f (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (v : List Bool) :
    del (walk pr (x :: a) (y :: b) (false :: v)) 0 = walk pr (x :: a) b v := rfl

end LibWalkFace

#print axioms LibWalkFace.corner_face
#print axioms LibWalkFace.ssg_swap
#print axioms LibWalkFace.face_tt
#print axioms LibWalkFace.face_ff
#print axioms LibWalkFace.face_first_t
#print axioms LibWalkFace.face_first_f

#print axioms LibWalkFace.walk_nil_r
#print axioms LibWalkFace.walk_nil_l
#print axioms LibWalkFace.ntrue_swap
