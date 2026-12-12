/-
  T330 piece 1044. found/Pnp1044 -- the Karp--Lipton oracle as one circuit (route (a)-3: a prefix p
  with r bits to go is written as zs r ++ true :: p, of length r + 1 + |p|; on total length R all
  queried prefixes have the same written length R + 1, so one circuit with R + 1 inputs that
  computes the prefix-extension language ExtL V drives the greedy walk to an accepted string
  whenever one exists).

  padF, unpad: the writing and its inverse (unpad_pad). ExtL V: the prefix-extension language.
  cOf C o: the oracle read off a circuit. kl_circ: if C computes ExtL V on length R + 1, an
  accepted string of length R exists exactly when V accepts gr (cOf C o) R [].
    * padF, unpad, ExtL, cOf; unpad_pad, len_padF, kl_circ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1041
import found.Pnp777

namespace Found.Pnp1044

open Found.Pnp777 (zs len_zs)
open Found.Pnp1035 (ext gr)

def padF (p : List Bool) (r : Nat) : List Bool := zs r ++ true :: p

def unpad : List Bool -> Nat × List Bool
  | [] => (0, [])
  | false :: t => ((unpad t).1 + 1, (unpad t).2)
  | true :: t => (0, t)

theorem unpad_pad (p : List Bool) : forall r : Nat, unpad (padF p r) = (r, p)
  | 0 => rfl
  | r + 1 => by
    show ((unpad (padF p r)).1 + 1, (unpad (padF p r)).2) = (r + 1, p)
    rw [unpad_pad p r]

theorem len_padF (p : List Bool) (r : Nat) : (padF p r).length = p.length + r + 1 := by
  show (zs r ++ true :: p).length = _
  rw [Found.Pnp763.len_app', len_zs]
  show r + (p.length + 1) = p.length + r + 1
  lib_nat

def ExtL (V : List Bool -> Bool) (q : List Bool) : Bool := ext V (unpad q).1 (unpad q).2

def cOf (C : Found.Pnp679.Circ) (o : Nat) (r : Nat) (p : List Bool) : Bool :=
  Found.Pnp679.rdW (Found.Pnp679.evalC (Found.Pnp191.asg (padF p r)) C) o

theorem kl_circ (V : List Bool -> Bool) (C : Found.Pnp679.Circ) (o R : Nat)
    (hC : forall q : List Bool, q.length = R + 1 ->
      Found.Pnp679.rdW (Found.Pnp679.evalC (Found.Pnp191.asg q) C) o = ExtL V q) :
    ((Exists fun z : List Bool => z.length = R /\ V z = true) -> V (gr (cOf C o) R []) = true) /\
    (V (gr (cOf C o) R []) = true -> Exists fun z : List Bool => z.length = R /\ V z = true) :=
  Found.Pnp1041.kl_coreL V (cOf C o) R (fun r p hl => by
    show Found.Pnp679.rdW (Found.Pnp679.evalC (Found.Pnp191.asg (padF p r)) C) o = ext V r p
    rw [hC (padF p r) (by rw [len_padF, hl])]
    show ext V (unpad (padF p r)).1 (unpad (padF p r)).2 = ext V r p
    rw [unpad_pad])

end Found.Pnp1044

#print axioms Found.Pnp1044.unpad_pad
#print axioms Found.Pnp1044.len_padF
#print axioms Found.Pnp1044.kl_circ
