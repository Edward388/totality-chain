/-
  T330 piece 2278. found/Pnp2278 -- reading the proof bit string bit by bit at explicit positions.

  posR p s lists the positions p, p + 1, ..., p + s - 1. Inside the string, taking s bits after dropping p
  is reading the bits at these positions (tk_dr_nth, from drL_cons). The bitwise oracle read rdTb reads the
  f bits at the positions of the block of the address of x; it depends only on the bits at those positions
  (rdTb_agree, for any two strings), and inside the string it is the block read rdT (rdT_b). Likewise rdLb
  reads a list value at an explicit position range (rdLb_agree). Writing the verifier with these
  bitwise reads makes its dependence on the proof explicit: it reads exactly the listed positions.
    * posR, len_posR, drL_cons, tk_dr_nth, map_agree, rdTb, rdTb_agree, rdT_b, rdLb, rdLb_agree.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2277

namespace Found.Pnp2278

set_option autoImplicit false

open DetChain
open Found.Pnp2217 (nthB)
open Found.Pnp2242 (tkL drL)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (valF decP)
open Found.Pnp2270 (blkB addr rdT)

def posR (p : Nat) : Nat -> List Nat
  | 0 => []
  | s + 1 => p :: posR (p + 1) s

theorem len_posR : forall (s p : Nat), (posR p s).length = s
  | 0, _ => rfl
  | s + 1, p => congrArg Nat.succ (len_posR s (p + 1))

theorem drL_cons : forall (p : Nat) (pi : List Bool), p < pi.length -> drL p pi = nthB pi p :: drL (p + 1) pi
  | _, [], h => nomatch h
  | 0, _ :: _, _ => rfl
  | p + 1, _ :: pi, h => drL_cons p pi (Nat.lt_of_succ_lt_succ h)

theorem tk_dr_nth : forall (s p : Nat) (pi : List Bool), p + s <= pi.length ->
    tkL s (drL p pi) = (posR p s).map (nthB pi)
  | 0, _, _, _ => rfl
  | s + 1, p, pi, h => by
    have hp : p < pi.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_trans (Nat.add_le_add_left (Nat.succ_pos s) p) h)
    rw [drL_cons p pi hp]
    show nthB pi p :: tkL s (drL (p + 1) pi) = nthB pi p :: (posR (p + 1) s).map (nthB pi)
    rw [tk_dr_nth s (p + 1) pi (by rw [Nat.add_right_comm]; exact h)]

/-- Two strings that agree at the listed positions read the same bits there. -/
theorem map_agree (ps : List Nat) (pi pi' : List Bool) (h : forall i, i ∈ ps -> nthB pi i = nthB pi' i) :
    ps.map (nthB pi) = ps.map (nthB pi') := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    show nthB pi a :: ps.map (nthB pi) = nthB pi' a :: ps.map (nthB pi')
    rw [h a (List.Mem.head _), ih (fun i hi => h i (List.Mem.tail _ hi))]

variable {R : Type} (K : CRing R)

/-- Bitwise oracle read: the f bits at the positions of the block of the address of x. -/
def rdTb (deq : R -> Bool) (d : R) (els : List R) (f : Nat) (pi : List Bool) (x : List R) : R :=
  decP d els ((posR (valF (addr K deq f els x) * f) f).map (nthB pi))

theorem rdTb_agree (deq : R -> Bool) (d : R) (els : List R) (f : Nat) (pi pi' : List Bool) (x : List R)
    (h : forall i, i ∈ posR (valF (addr K deq f els x) * f) f -> nthB pi i = nthB pi' i) :
    rdTb K deq d els f pi x = rdTb K deq d els f pi' x := by
  show decP d els _ = decP d els _
  rw [map_agree _ pi pi' h]

theorem rdT_b (deq : R -> Bool) (d : R) (els : List R) (f : Nat) (pi : List Bool) (x : List R)
    (h : valF (addr K deq f els x) * f + f <= pi.length) : rdT K deq d els f pi x = rdTb K deq d els f pi x := by
  show decP d els (tkL f (drL (valF (addr K deq f els x) * f) pi)) = _
  rw [tk_dr_nth f _ pi h]
  rfl

/-- Bitwise list read: B entries from the s = nbits f B bits at position o + j s. -/
def rdLb (deq : R -> Bool) (d : R) (els : List R) (f B : Nat) (pi : List Bool) (o : Nat) (x : List R) : List R :=
  decV (decP d els) f B ((posR (o + valF (addr K deq f els x) * nbits f B) (nbits f B)).map (nthB pi))

theorem rdLb_agree (deq : R -> Bool) (d : R) (els : List R) (f B : Nat) (pi pi' : List Bool) (o : Nat) (x : List R)
    (h : forall i, i ∈ posR (o + valF (addr K deq f els x) * nbits f B) (nbits f B) -> nthB pi i = nthB pi' i) :
    rdLb K deq d els f B pi o x = rdLb K deq d els f B pi' o x := by
  show decV (decP d els) f B _ = decV (decP d els) f B _
  rw [map_agree _ pi pi' h]

end Found.Pnp2278

#print axioms Found.Pnp2278.posR
#print axioms Found.Pnp2278.len_posR
#print axioms Found.Pnp2278.drL_cons
#print axioms Found.Pnp2278.tk_dr_nth
#print axioms Found.Pnp2278.map_agree
#print axioms Found.Pnp2278.rdTb
#print axioms Found.Pnp2278.rdTb_agree
#print axioms Found.Pnp2278.rdT_b
#print axioms Found.Pnp2278.rdLb
#print axioms Found.Pnp2278.rdLb_agree
