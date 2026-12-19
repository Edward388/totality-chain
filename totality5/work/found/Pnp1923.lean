/-
  T330 piece 1923. found/Pnp1923 -- generated instruction lists of the checker's scattered leaf layouts
  (route (a)-2, PNP_MAP note 91 progress 594, concrete checker H10-c): the leaf layouts whose
  instruction positions are partly parameters get the contiguous choice of those positions -- the length
  reader LenAt (Pnp1100: read, push, one increment gadget, jump back), the comparison gadget CmpGAt
  (Pnp1442: three loops LoopG at o, o + 4, o + 8), the pop check PopChkAt (Pnp895) and the read check
  RdChkAt (Pnp897) with their three answer pops at o + 1, o + 2, o + 3, and the tag dispatcher TagAt
  (Pnp859) with its four increment-and-read blocks at o, o + 8, o + 16, o + 24. For each, the list and
  the layout from a program holding it (through CodeAt of Pnp1921 and the increment list of Pnp1922).

  LenAtL, LenAt_of_code, LoopGL, CmpGAtL, CmpGAt_of_code, PopChkAtL, PopChkAt_of_code, RdChkAtL,
  RdChkAt_of_code, TagAtL, TagAt_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1922
import found.Pnp1100
import found.Pnp1442
import found.Pnp895
import found.Pnp897
import found.Pnp859

namespace Found.Pnp1923

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1921 (CodeAt)

def LenAtL (o k i t r e : Nat) : List IIns :=
  [.rdx k i e (o + 1) (o + 1), .base (.push r true)] ++ Found.Pnp1922.IIncAtL (o + 2) i t ++ [.base (.jmp o)]

theorem LenAt_of_code (q : List IIns) (o k i t r e : Nat) (h : CodeAt q o (LenAtL o k i t r e)) :
    Found.Pnp1100.LenAt q o k i t r e :=
  ⟨h 0 _ rfl, h 1 _ rfl,
    (fun m hm => match m, hm with
      | 0, _ => ⟨h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩
      | _ + 1, hm => absurd (Nat.lt_of_succ_lt_succ hm) (Nat.not_lt_zero _)),
    h 9 _ rfl⟩

def LoopGL (A B o base ex : Nat) : List IIns :=
  [.base (.pop A (base + 3) (base + 1) (base + 2)), .base (.pop B base base o),
   .base (.pop B (o + 4 * 2) (o + 4 * 2) base), .base (.pop B ex base o)]

def CmpGAtL (o A B t0 t1 t2 : Nat) : List IIns :=
  LoopGL A B o (o + 4 * 0) t0 ++ LoopGL A B o (o + 4 * 1) t1 ++ LoopGL A B o (o + 4 * 2) t2

theorem CmpGAt_of_code (q : List IIns) (o A B t0 t1 t2 : Nat) (h : CodeAt q o (CmpGAtL o A B t0 t1 t2)) :
    Found.Pnp1442.CmpGAt q o A B t0 t1 t2 :=
  ⟨⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl⟩, ⟨h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl⟩,
   ⟨h 8 _ rfl, h 9 _ rfl, h 10 _ rfl, h 11 _ rfl⟩⟩

def PopChkAtL (o S O ok bad : Nat) : List IIns :=
  [.base (.pop S (o + 1) (o + 2) (o + 3)), .base (.pop O ok bad bad), .base (.pop O bad ok bad),
   .base (.pop O bad bad ok)]

theorem PopChkAt_of_code (q : List IIns) (o S O ok bad : Nat) (h : CodeAt q o (PopChkAtL o S O ok bad)) :
    Found.Pnp895.PopChkAt q o S O (o + 1) (o + 2) (o + 3) ok bad :=
  ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl⟩

def RdChkAtL (o k S O ok bad : Nat) : List IIns :=
  [.rdx k S (o + 1) (o + 2) (o + 3), .base (.pop O ok bad bad), .base (.pop O bad ok bad),
   .base (.pop O bad bad ok)]

theorem RdChkAt_of_code (q : List IIns) (o k S O ok bad : Nat) (h : CodeAt q o (RdChkAtL o k S O ok bad)) :
    Found.Pnp897.RdChkAt q o k S O (o + 1) (o + 2) (o + 3) ok bad :=
  ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl⟩

def TagAtL (o k i t Pp Pj Pr PdF PdT : Nat) : List IIns :=
  Found.Pnp1922.IIncAtL (o) i t ++ [.rdx k i (o + 7 * 1) (o + 8) (o + 16)] ++
  Found.Pnp1922.IIncAtL (o + 8) i t ++ [.rdx k i (o + 8 + 7 * 1) (o + 24) Pp] ++
  Found.Pnp1922.IIncAtL (o + 16) i t ++ [.rdx k i (o + 16 + 7 * 1) Pj Pr] ++
  Found.Pnp1922.IIncAtL (o + 24) i t ++ [.rdx k i (o + 24 + 7 * 1) PdF PdT]

theorem TagAt_of_code (q : List IIns) (o k i t Pp Pj Pr PdF PdT : Nat) (h : CodeAt q o (TagAtL o k i t Pp Pj Pr PdF PdT)) :
    Found.Pnp859.TagAt q o k i t (o + 8) (o + 16) (o + 24) Pp Pj Pr PdF PdT :=
  ⟨(fun m hm => match m, hm with
      | 0, _ => ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl⟩
      | _ + 1, hm => absurd (Nat.lt_of_succ_lt_succ hm) (Nat.not_lt_zero _)), h 7 _ rfl,
   (fun m hm => match m, hm with
      | 0, _ => ⟨h 8 _ rfl, h 9 _ rfl, h 10 _ rfl, h 11 _ rfl, h 12 _ rfl, h 13 _ rfl, h 14 _ rfl⟩
      | _ + 1, hm => absurd (Nat.lt_of_succ_lt_succ hm) (Nat.not_lt_zero _)), h 15 _ rfl,
   (fun m hm => match m, hm with
      | 0, _ => ⟨h 16 _ rfl, h 17 _ rfl, h 18 _ rfl, h 19 _ rfl, h 20 _ rfl, h 21 _ rfl, h 22 _ rfl⟩
      | _ + 1, hm => absurd (Nat.lt_of_succ_lt_succ hm) (Nat.not_lt_zero _)), h 23 _ rfl,
   (fun m hm => match m, hm with
      | 0, _ => ⟨h 24 _ rfl, h 25 _ rfl, h 26 _ rfl, h 27 _ rfl, h 28 _ rfl, h 29 _ rfl, h 30 _ rfl⟩
      | _ + 1, hm => absurd (Nat.lt_of_succ_lt_succ hm) (Nat.not_lt_zero _)), h 31 _ rfl⟩

end Found.Pnp1923

#print axioms Found.Pnp1923.LenAtL
#print axioms Found.Pnp1923.LenAt_of_code
#print axioms Found.Pnp1923.LoopGL
#print axioms Found.Pnp1923.CmpGAtL
#print axioms Found.Pnp1923.CmpGAt_of_code
#print axioms Found.Pnp1923.PopChkAtL
#print axioms Found.Pnp1923.PopChkAt_of_code
#print axioms Found.Pnp1923.RdChkAtL
#print axioms Found.Pnp1923.RdChkAt_of_code
#print axioms Found.Pnp1923.TagAtL
#print axioms Found.Pnp1923.TagAt_of_code
