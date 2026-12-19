/-
  T330 piece 1921. found/Pnp1921 -- program segments (route (a)-2, PNP_MAP note 91 progress 592,
  concrete checker H10-a): the checker's layout facts (PreAt, CopyAt and the other At structures) say
  which instruction the program q has at given positions. For the concrete checker the program is a
  list of generated segments, and its layout facts follow from "q holds the list L from position o"
  (CodeAt q o L: every instruction L has at i, q has at o + i). A list holds each part of an append
  (code_left, code_right), a program holds its middle part (code_mid), and holding transfers along a
  nested segment (code_trans). As the pattern for the generated layout proofs, the copy loop of Pnp1294
  is the list copyL, and a program holding copyL o a b t e at o has CopyAt there (copy_of_code).

  CodeAt, lt_of_inth, code_left, code_right, code_mid, code_trans, copyL, copy_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1304
import found.Pnp1294

namespace Found.Pnp1921

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1294 (CopyAt)

/-- The program q holds the list L from position o. -/
def CodeAt (q : List IIns) (o : Nat) (L : List IIns) : Prop :=
  forall i ins, inthI L i = some ins -> inthI q (o + i) = some ins

theorem lt_of_inth : forall (L : List IIns) (i : Nat) (ins : IIns), inthI L i = some ins -> i < L.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: L, i + 1, ins, h => Nat.succ_lt_succ (lt_of_inth L i ins h)

theorem code_left (q : List IIns) (o : Nat) (A B : List IIns) (h : CodeAt q o (A ++ B)) : CodeAt q o A :=
  fun i ins hi => h i ins ((Found.Pnp1304.inth_appL A B i (lt_of_inth A i ins hi)).trans hi)

theorem code_right (q : List IIns) (o : Nat) (A B : List IIns) (h : CodeAt q o (A ++ B)) :
    CodeAt q (o + A.length) B :=
  fun i ins hi => by
    rw [Nat.add_assoc]
    exact h (A.length + i) ins ((Found.Pnp1202.inth_app A B i).trans hi)

theorem code_mid (A L B : List IIns) : CodeAt (A ++ L ++ B) A.length L :=
  fun i ins hi => by
    have hl : A.length + i < (A ++ L).length := by
      rw [Found.Pnp668.len_app]
      exact Nat.add_lt_add_left (lt_of_inth L i ins hi) A.length
    rw [Found.Pnp1304.inth_appL (A ++ L) B (A.length + i) hl, Found.Pnp1202.inth_app A L i]
    exact hi

theorem code_trans (q : List IIns) (o : Nat) (L : List IIns) (h : CodeAt q o L) (p : Nat) (M : List IIns)
    (hM : CodeAt L p M) : CodeAt q (o + p) M :=
  fun i ins hi => by
    rw [Nat.add_assoc]
    exact h (p + i) ins (hM i ins hi)

/-- The copy loop of Pnp1294 as a list. -/
def copyL (o a b t e : Nat) : List IIns :=
  [.base (.pop a (o + 5) (o + 1) (o + 3)), .base (.push t false), .base (.jmp o), .base (.push t true),
   .base (.jmp o), .base (.pop t e (o + 6) (o + 9)), .base (.push a false), .base (.push b false),
   .base (.jmp (o + 5)), .base (.push a true), .base (.push b true), .base (.jmp (o + 5))]

theorem copy_of_code (q : List IIns) (o a b t e : Nat) (h : CodeAt q o (copyL o a b t e)) : CopyAt q o a b t e :=
  ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl,
   h 9 _ rfl, h 10 _ rfl, h 11 _ rfl⟩

end Found.Pnp1921

#print axioms Found.Pnp1921.CodeAt
#print axioms Found.Pnp1921.lt_of_inth
#print axioms Found.Pnp1921.code_left
#print axioms Found.Pnp1921.code_right
#print axioms Found.Pnp1921.code_mid
#print axioms Found.Pnp1921.code_trans
#print axioms Found.Pnp1921.copyL
#print axioms Found.Pnp1921.copy_of_code
