/-
  T330 piece 818. found/Pnp818 -- de Morgan formulas inside the ACC0 model (route (a)-3: the
  formulas of the circuit model of Pnp679 are ACC0 formulas of the same size order).

  emb sends a formula over variables Nat to an ACC0 formula: constants become the empty AND or OR,
  binary gates become fan-in two gates. It keeps the value (ev_emb) and its gates count at most
  the binary gates plus the negations plus the constants (sz_emb: szA (emb f) <= szB f).
    * emb, szB; ev_emb, sz_emb.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp815
import found.Pnp314

namespace Found.Pnp818

open Found.Pnp314 (FmV evV)
open Found.Pnp815 (AF AFL evA szA szL)

def emb : FmV Nat -> AF
  | .var i => .var i
  | .cst true => .andG .nil
  | .cst false => .orG .nil
  | .neg f => .neg (emb f)
  | .and f g => .andG (.cons (emb f) (.cons (emb g) .nil))
  | .or f g => .orG (.cons (emb f) (.cons (emb g) .nil))

/-- All gates of a formula, negations and constants included. -/
def szB : FmV Nat -> Nat
  | .var _ => 0
  | .cst _ => 1
  | .neg f => szB f + 1
  | .and f g => szB f + szB g + 1
  | .or f g => szB f + szB g + 1

theorem ev_emb (x : Nat -> Bool) : forall f : FmV Nat, evA x (emb f) = evV x f
  | .var _ => rfl
  | .cst true => rfl
  | .cst false => rfl
  | .neg f => by
    show (!(evA x (emb f))) = !(evV x f)
    rw [ev_emb x f]
  | .and f g => by
    show (evA x (emb f) && (evA x (emb g) && true)) = (evV x f && evV x g)
    rw [ev_emb x f, ev_emb x g, Bool.and_true]
  | .or f g => by
    show (evA x (emb f) || (evA x (emb g) || false)) = (evV x f || evV x g)
    rw [ev_emb x f, ev_emb x g, Bool.or_false]

theorem sz_emb : forall f : FmV Nat, szA (emb f) <= szB f
  | .var _ => Nat.le_refl 0
  | .cst true => Nat.le_refl 1
  | .cst false => Nat.le_refl 1
  | .neg f => Nat.succ_le_succ (sz_emb f)
  | .and f g => by
    show szA (emb f) + (szA (emb g) + 0) + 1 <= szB f + szB g + 1
    exact Nat.succ_le_succ (Nat.add_le_add (sz_emb f) (sz_emb g))
  | .or f g => by
    show szA (emb f) + (szA (emb g) + 0) + 1 <= szB f + szB g + 1
    exact Nat.succ_le_succ (Nat.add_le_add (sz_emb f) (sz_emb g))

end Found.Pnp818

#print axioms Found.Pnp818.ev_emb
#print axioms Found.Pnp818.sz_emb
