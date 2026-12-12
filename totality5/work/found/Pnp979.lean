/-
  T330 piece 979. found/Pnp979 -- clearing a list of registers (route (a)-2, route R1: between two
  checking stages the registers the next stage expects empty are cleared; a straight block of
  clears, one per register, does it and keeps every other register).

  ClrsAt q o rs e: a clear of the j-th register of rs at o + j, the last one exiting to e. NotIn r rs:
  r differs from every member of rs; AllNil x rs: every member of rs is empty in x. clrs_nil: the
  block reaches e with AllNil and every register not in rs kept.
    * ClrsAt, NotIn, AllNil; allNil_keep, nil_of, clrs_nil.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp861

namespace Found.Pnp979

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp861 (ClrAt clr_run)

def ClrsAt (q : List IIns) : Nat -> List Nat -> Nat -> Prop
  | o, [], e => o = e
  | o, [r], e => ClrAt q o r e
  | o, r :: r' :: rs, e => ClrAt q o r (o + 1) /\ ClrsAt q (o + 1) (r' :: rs) e

def NotIn (r : Nat) : List Nat -> Prop
  | [] => True
  | a :: rs => Nat.beq r a = false /\ NotIn r rs

def AllNil (x : Nat -> List Bool) : List Nat -> Prop
  | [] => True
  | a :: rs => x a = [] /\ AllNil x rs

theorem allNil_keep (x y : Nat -> List Bool) (a : Nat) (hk : forall r, Nat.beq r a = false -> y r = x r) :
    forall rs : List Nat, NotIn a rs -> AllNil x rs -> AllNil y rs
  | [], _, _ => True.intro
  | b :: rs, hn, hA => ⟨by rw [hk b (Found.Pnp831.beq_symm a b hn.1)]; exact hA.1, allNil_keep x y a hk rs hn.2 hA.2⟩

theorem nil_of (y : Nat -> List Bool) (r : Nat) : forall rs : List Nat, AllNil y rs ->
    (NotIn r rs -> y r = []) -> y r = []
  | [], _, hy => hy True.intro
  | a :: rs, hA, hy => by
    cases e : Nat.beq r a with
    | true =>
      have ra : r = a := Nat.eq_of_beq_eq_true e
      rw [ra]; exact hA.1
    | false => exact nil_of y r rs hA.2 (fun hn => hy ⟨e, hn⟩)

theorem clrs_nil (xs : List (List Bool)) (q : List IIns) :
    forall (rs : List Nat) (o e : Nat) (x : Nat -> List Bool), ClrsAt q o rs e ->
      Exists fun N => Exists fun y => IRuns xs q N o x e y /\ AllNil y rs /\ (forall r, NotIn r rs -> y r = x r)
  | [], o, e, x, h => by
    have h' : o = e := h
    rw [← h']
    exact ⟨0, x, ⟨rfl, fun _ => rfl⟩, True.intro, fun _ _ => rfl⟩
  | [r], o, e, x, h => by
    obtain ⟨y, R, yr, k⟩ := clr_run xs q o r e h (x r) x rfl
    exact ⟨_, y, R, ⟨yr, True.intro⟩, fun r' hn => k r' hn.1⟩
  | r :: r' :: rs, o, e, x, h => by
    obtain ⟨y1, R1, y1r, k1⟩ := clr_run xs q o r (o + 1) h.1 (x r) x rfl
    obtain ⟨N2, y2, R2, hA, k2⟩ := clrs_nil xs q (r' :: rs) (o + 1) e y1 h.2
    refine ⟨_, y2, iruns_seq xs q _ N2 o (o + 1) e x y1 y2 R1 R2, ⟨?_, hA⟩, fun r0 hn => (k2 r0 hn.2).trans (k1 r0 hn.1)⟩
    exact nil_of y2 r (r' :: rs) hA (fun hn => (k2 r hn).trans y1r)

end Found.Pnp979

#print axioms Found.Pnp979.allNil_keep
#print axioms Found.Pnp979.nil_of
#print axioms Found.Pnp979.clrs_nil
