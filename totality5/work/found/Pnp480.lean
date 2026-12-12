/-
  T330 piece 480. found/Pnp480 -- counting the assignments consistent with a restriction by the
  assignments of its stars (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012,
  Section 3, the count of a region is a count on the free variables).

  Assignments of N variables are the bit lists of Pnp439 BL N. consB v as checks that the bits as
  agree with the fixed places of the restriction vector v; extL v cs puts the bits cs at the stars
  of v and the fixed values elsewhere. For every Boolean predicate P,
      #{as in BL |v| : as agrees with v and P as} = #{cs in BL (stars v) : P (extL v cs)}
  (cnt_ext).
    * beqB, consB, extL;
    * cnt_app, cnt_map, cnt_congr, cnt_zero, cnt_ext.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp478
import found.Pnp439
import found.Pnp366

namespace Found.Pnp480

open Found.Pnp366 (stars)
open Found.Pnp439 (BL)
open Found.Pnp478 (cntB bv)

def beqB : Bool -> Bool -> Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

/-- The bits agree with the fixed places of v. -/
def consB : List (Option Bool) -> List Bool -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | none :: v, _ :: as => consB v as
  | some b :: v, x :: as => beqB x b && consB v as

/-- The bits cs at the stars of v, the fixed values elsewhere. -/
def extL : List (Option Bool) -> List Bool -> List Bool
  | [], _ => []
  | some b :: v, cs => b :: extL v cs
  | none :: v, [] => false :: extL v []
  | none :: v, c :: cs => c :: extL v cs

theorem cnt_app {α : Type} (P : α -> Bool) : forall A B : List α, cntB P (A ++ B) = cntB P A + cntB P B
  | [], B => (Nat.zero_add _).symm
  | a :: A, B => by
    show bv (P a) + cntB P (A ++ B) = (bv (P a) + cntB P A) + cntB P B
    rw [cnt_app P A B, Nat.add_assoc]

theorem cnt_map {α β : Type} (P : β -> Bool) (f : α -> β) : forall A : List α,
    cntB P (A.map f) = cntB (fun a => P (f a)) A
  | [] => rfl
  | a :: A => congrArg (fun z => bv (P (f a)) + z) (cnt_map P f A)

theorem cnt_congr {α : Type} (P Q : α -> Bool) : forall A : List α, (forall a, a ∈ A -> P a = Q a) ->
    cntB P A = cntB Q A
  | [], _ => rfl
  | a :: A, h => by
    show bv (P a) + cntB P A = bv (Q a) + cntB Q A
    rw [h a (List.Mem.head _), cnt_congr P Q A (fun b hb => h b (List.Mem.tail _ hb))]

theorem cnt_zero {α : Type} (P : α -> Bool) : forall A : List α, (forall a, a ∈ A -> P a = false) -> cntB P A = 0
  | [], _ => rfl
  | a :: A, h => by
    show bv (P a) + cntB P A = 0
    rw [h a (List.Mem.head _), cnt_zero P A (fun b hb => h b (List.Mem.tail _ hb))]
    try rfl

/-- Consistent assignments are counted by the assignments of the stars. -/
theorem cnt_ext : forall (v : List (Option Bool)) (P : List Bool -> Bool),
    cntB (fun as => consB v as && P as) (BL v.length) = cntB (fun cs => P (extL v cs)) (BL (stars v))
  | [], P => by
    show bv (true && P []) + 0 = bv (P []) + 0
    cases P [] with
    | true => rfl
    | false => rfl
  | none :: v, P => by
    show cntB (fun as => consB (none :: v) as && P as)
        ((BL v.length).map (List.cons false) ++ (BL v.length).map (List.cons true)) =
      cntB (fun cs => P (extL (none :: v) cs))
        ((BL (stars v)).map (List.cons false) ++ (BL (stars v)).map (List.cons true))
    rw [cnt_app, cnt_app, cnt_map, cnt_map, cnt_map, cnt_map]
    have e1 : cntB (fun as => consB v as && P (false :: as)) (BL v.length) =
        cntB (fun cs => P (false :: extL v cs)) (BL (stars v)) := cnt_ext v (fun as => P (false :: as))
    have e2 : cntB (fun as => consB v as && P (true :: as)) (BL v.length) =
        cntB (fun cs => P (true :: extL v cs)) (BL (stars v)) := cnt_ext v (fun as => P (true :: as))
    show cntB (fun as => consB v as && P (false :: as)) (BL v.length) +
        cntB (fun as => consB v as && P (true :: as)) (BL v.length) =
      cntB (fun cs => P (false :: extL v cs)) (BL (stars v)) + cntB (fun cs => P (true :: extL v cs)) (BL (stars v))
    rw [e1, e2]
  | some b :: v, P => by
    show cntB (fun as => consB (some b :: v) as && P as)
        ((BL v.length).map (List.cons false) ++ (BL v.length).map (List.cons true)) =
      cntB (fun cs => P (b :: extL v cs)) (BL (stars v))
    rw [cnt_app, cnt_map, cnt_map]
    have e : cntB (fun as => consB v as && P (b :: as)) (BL v.length) =
        cntB (fun cs => P (b :: extL v cs)) (BL (stars v)) := cnt_ext v (fun as => P (b :: as))
    cases b with
    | false =>
      have z : cntB (fun as => beqB true false && consB v as && P (true :: as)) (BL v.length) = 0 :=
        cnt_zero _ _ (fun _ _ => rfl)
      show cntB (fun as => beqB false false && consB v as && P (false :: as)) (BL v.length) +
          cntB (fun as => beqB true false && consB v as && P (true :: as)) (BL v.length) =
        cntB (fun cs => P (false :: extL v cs)) (BL (stars v))
      rw [z, Nat.add_zero]
      exact e
    | true =>
      have z : cntB (fun as => beqB false true && consB v as && P (false :: as)) (BL v.length) = 0 :=
        cnt_zero _ _ (fun _ _ => rfl)
      show cntB (fun as => beqB false true && consB v as && P (false :: as)) (BL v.length) +
          cntB (fun as => beqB true true && consB v as && P (true :: as)) (BL v.length) =
        cntB (fun cs => P (true :: extL v cs)) (BL (stars v))
      rw [z, Nat.zero_add]
      exact e

end Found.Pnp480

#print axioms Found.Pnp480.cnt_app
#print axioms Found.Pnp480.cnt_map
#print axioms Found.Pnp480.cnt_congr
#print axioms Found.Pnp480.cnt_zero
#print axioms Found.Pnp480.cnt_ext
