/-
  T330 piece 1929. found/Pnp1929 -- tools for checker layouts with lengths that depend on parameters
  (route (a)-2, PNP_MAP note 91 progress 604, concrete checker H10-g): splitting a held list at its
  head (code_cons) and at an append (code_app), moving the offset along an equation (code_eq, ins_eq),
  the lengths of the generated block lists (rep_lenC, PushesL_len, ClrsAtL_len, DispAtL_len,
  LadAtL_len), the field list of a path (FldsAtL: m field blocks of 25 instructions, Pnp1336 FldsAt),
  and the less-or-equal scan (LeAtL: a copy, L scan pops and a last pop, Pnp1522 LeAt).

  code_cons, code_app, code_eq, ins_eq, rep_lenC, PushesL_len, ClrsAtL_len, DispAtL_len, LadAtL_len,
  FldsAtL, FldsAtL_len, FldsAt_of_code, LeAtL, LeAtL_len, LeAt_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1925
import found.Pnp1926
import found.Pnp1336
import found.Pnp1522

namespace Found.Pnp1929

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1924 (rep)

theorem code_cons (q : List IIns) (o : Nat) (x : IIns) (L : List IIns) (h : CodeAt q o (x :: L)) :
    inthI q o = some x /\ CodeAt q (o + 1) L :=
  ⟨h 0 x rfl, fun i ins hi => by
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact h (i + 1) ins hi⟩

theorem code_app (q : List IIns) (o : Nat) (A B : List IIns) (h : CodeAt q o (A ++ B)) :
    CodeAt q o A /\ CodeAt q (o + A.length) B :=
  ⟨Found.Pnp1921.code_left q o A B h, Found.Pnp1921.code_right q o A B h⟩

theorem code_eq (q : List IIns) (a b : Nat) (L : List IIns) (e : a = b) (h : CodeAt q a L) : CodeAt q b L := by
  rw [<- e]
  exact h

theorem ins_eq (q : List IIns) (a b : Nat) (x : IIns) (e : a = b) (h : inthI q a = some x) : inthI q b = some x := by
  rw [<- e]
  exact h

theorem rep_lenC (f : Nat -> List IIns) (c n : Nat) (hc : forall j, (f j).length = c) : (rep f n).length = c * n :=
  Found.Pnp1924.rep_len f c hc n

theorem PushesL_len (P : Nat) : forall bs : List Bool, (Found.Pnp1925.PushesL P bs).length = bs.length
  | [] => rfl
  | _ :: bs => congrArg Nat.succ (PushesL_len P bs)

theorem ClrsAtL_len (o : Nat) (cs : Nat -> Nat) (n : Nat) : (Found.Pnp1925.ClrsAtL o cs n).length = 1 * n :=
  rep_lenC _ 1 n (fun _ => rfl)

theorem DispAtL_len (o u w L : Nat) : (Found.Pnp1924.DispAtL o u w L).length = 1 * L + 1 := by
  show (rep (Found.Pnp1924.dpop o u w) L ++ [_]).length = 1 * L + 1
  rw [Found.Pnp668.len_app, rep_lenC _ 1 L (fun _ => rfl)]
  rfl

theorem LadAtL_len (Z u E L : Nat) : (Found.Pnp1924.LadAtL Z u E L).length = 2 + 2 * L := by
  show ([_, _] ++ rep (Found.Pnp1924.rung Z u) L).length = 2 + 2 * L
  rw [Found.Pnp668.len_app, rep_lenC _ 2 L (fun _ => rfl)]
  rfl

/-- The m field blocks of a path, block j at o + 25 j. -/
def FldsAtL (o k G : Nat) (D : Nat -> Nat) (m : Nat) : List IIns :=
  rep (fun j => Found.Pnp1926.FldAtL (o + 25 * j) k G (D j)) m

theorem FldsAtL_len (o k G : Nat) (D : Nat -> Nat) (m : Nat) : (FldsAtL o k G D m).length = 25 * m :=
  rep_lenC _ 25 m (fun _ => rfl)

theorem FldsAt_of_code (q : List IIns) (o k G : Nat) (D : Nat -> Nat) (m : Nat) (h : CodeAt q o (FldsAtL o k G D m)) :
    Found.Pnp1336.FldsAt q o k G D m := fun j hj =>
  Found.Pnp1926.FldAt_of_code q (o + 25 * j) k G (D j)
    (Found.Pnp1925.code_repC q o _ 25 (fun _ => rfl) m j hj h)

/-- The scan pop of position i of LeAt. -/
def lePop (o v Y Nn i : Nat) : List IIns := [.base (.pop v Y Nn (o + 12 + i + 1))]

def LeAtL (o u v w L Y Nn : Nat) : List IIns :=
  Found.Pnp1921.copyL o u v w (o + 12) ++ (rep (lePop o v Y Nn) L ++ [.base (.pop v Y Nn Nn)])

theorem LeAtL_len (o u v w L Y Nn : Nat) : (LeAtL o u v w L Y Nn).length = 12 + (1 * L + 1) := by
  show (Found.Pnp1921.copyL o u v w (o + 12) ++ (rep (lePop o v Y Nn) L ++ [_])).length = 12 + (1 * L + 1)
  rw [Found.Pnp668.len_app, Found.Pnp668.len_app, rep_lenC _ 1 L (fun _ => rfl)]
  rfl

theorem LeAt_of_code (q : List IIns) (o u v w L Y Nn : Nat) (h : CodeAt q o (LeAtL o u v w L Y Nn)) :
    Found.Pnp1522.LeAt q o u v w L Y Nn := by
  have h1 := code_app q o _ _ h
  have h2 := code_app q _ _ _ h1.2
  have hr : CodeAt q (o + 12) (rep (lePop o v Y Nn) L) := h2.1
  have hl : CodeAt q (o + 12 + 1 * L) [.base (.pop v Y Nn Nn)] := by
    have t := h2.2
    rw [rep_lenC _ 1 L (fun _ => rfl)] at t
    exact t
  refine ⟨Found.Pnp1921.copy_of_code q o u v w (o + 12) h1.1, fun i hi => ?_, ?_⟩
  · have t := Found.Pnp1925.code_repC q (o + 12) (lePop o v Y Nn) 1 (fun _ => rfl) L i hi hr 0 _ rfl
    rw [Nat.one_mul, Nat.add_zero] at t
    exact t
  · have t := hl 0 _ rfl
    rw [Nat.one_mul, Nat.add_zero] at t
    exact t

end Found.Pnp1929

#print axioms Found.Pnp1929.code_cons
#print axioms Found.Pnp1929.code_app
#print axioms Found.Pnp1929.code_eq
#print axioms Found.Pnp1929.ins_eq
#print axioms Found.Pnp1929.rep_lenC
#print axioms Found.Pnp1929.PushesL_len
#print axioms Found.Pnp1929.ClrsAtL_len
#print axioms Found.Pnp1929.DispAtL_len
#print axioms Found.Pnp1929.LadAtL_len
#print axioms Found.Pnp1929.FldsAtL
#print axioms Found.Pnp1929.FldsAtL_len
#print axioms Found.Pnp1929.FldsAt_of_code
#print axioms Found.Pnp1929.lePop
#print axioms Found.Pnp1929.LeAtL
#print axioms Found.Pnp1929.LeAtL_len
#print axioms Found.Pnp1929.LeAt_of_code
