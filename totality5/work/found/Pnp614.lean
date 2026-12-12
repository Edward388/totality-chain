/-
  T330 piece 614. found/Pnp614 -- the search loop state as a bit string (route W, algorithmic
  side: the state of the binary search loop of Pnp611 coded for the while stage of Pnp613).

  Lists are coded as enc chains (cList; the empty list is the empty string). A literal (b, v) is
  b :: 1^v, a trail pair (v, b) is b :: 1^v, a stack entry (t, tr) is enc (1^t) (code of tr). The
  state of the loop on the CNF F with n variables, accumulator a (binary) and stack S is
      sc F n a S = enc (cF F) (enc (1^n) (enc a (cSt S))) ++ [flg S],
  with the flag 1 exactly when the stack is not empty, so that the while stage reads the flag as
  the last bit and the rest of the state with dl (lb_sc, dl_sc). Lengths: a list of items of
  length at most c has a code of length at most (number of items) (2c + 2) (len_cList), and the
  state code is at most the sum of twice its parts plus 7 (len_sc).
    * cList, cLit, cCl, cF, cPair, cTr, cEnt, cSt, flg, sc;
    * len_cList, lb_sc, dl_sc, len_sc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp613
import found.Pnp611

namespace Found.Pnp614

open Found.RootComp (Lit Clause CNF)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf140 (enc_len)
open Found.Pnp610 (Trail)
open Found.Pnp613 (dl lb dl_snoc lb_snoc)

def cList {α : Type} (f : α -> List Bool) : List α -> List Bool
  | [] => []
  | a :: as => enc (f a) (cList f as)

def cLit (l : Lit) : List Bool := l.1 :: tr l.2
def cCl (C : Clause) : List Bool := cList cLit C
def cF (F : CNF) : List Bool := cList cCl F
def cPair (p : Nat × Bool) : List Bool := p.2 :: tr p.1
def cTr (t : Trail) : List Bool := cList cPair t
def cEnt (p : Nat × Trail) : List Bool := enc (tr p.1) (cTr p.2)
def cSt (S : List (Nat × Trail)) : List Bool := cList cEnt S

def flg {α : Type} : List α -> Bool
  | [] => false
  | _ :: _ => true

/-- The code of a loop state: CNF, number of variables, binary accumulator, stack, flag. -/
def sc (F : CNF) (n : Nat) (a : List Bool) (S : List (Nat × Trail)) : List Bool :=
  enc (cF F) (enc (tr n) (enc a (cSt S))) ++ [flg S]

theorem l1 (x y c r : Nat) (hx : x <= c) (hr : r <= y) : x + x + 2 + r <= 2 * c + 2 + y := by
  have e : 2 * c + 2 + y = c + c + 2 + y := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hx hx) 2) hr

theorem l2 (m c : Nat) : (m + 1) * (2 * c + 2) = 2 * c + 2 + m * (2 * c + 2) := by lib_nat

theorem len_cList {α : Type} (f : α -> List Bool) (c : Nat) :
    forall as : List α, (forall a, a ∈ as -> (f a).length <= c) -> (cList f as).length <= as.length * (2 * c + 2)
  | [], _ => Nat.zero_le _
  | a :: as, h => by
    show (enc (f a) (cList f as)).length <= (as.length + 1) * (2 * c + 2)
    rw [enc_len, l2]
    exact l1 _ _ _ _ (h a (List.Mem.head as)) (len_cList f c as (fun b hb => h b (List.Mem.tail a hb)))

theorem lb_sc (F : CNF) (n : Nat) (a : List Bool) (S : List (Nat × Trail)) : lb (sc F n a S) = flg S :=
  lb_snoc (flg S) _

theorem dl_sc (F : CNF) (n : Nat) (a : List Bool) (S : List (Nat × Trail)) :
    dl (sc F n a S) = enc (cF F) (enc (tr n) (enc a (cSt S))) :=
  dl_snoc (flg S) _

theorem l3 (A B C D : Nat) : A + A + 2 + (B + B + 2 + (C + C + 2 + D)) + 1 = 2 * A + 2 * B + 2 * C + D + 7 := by lib_nat

theorem len_sc (F : CNF) (n : Nat) (a : List Bool) (S : List (Nat × Trail)) :
    (sc F n a S).length = 2 * (cF F).length + 2 * n + 2 * a.length + (cSt S).length + 7 := by
  show (enc (cF F) (enc (tr n) (enc a (cSt S))) ++ [flg S]).length = _
  rw [Found.Owf140.lenB_app, enc_len, enc_len, enc_len, Found.Owf147.tr_len]
  exact l3 _ _ _ _

end Found.Pnp614

#print axioms Found.Pnp614.l1
#print axioms Found.Pnp614.l2
#print axioms Found.Pnp614.len_cList
#print axioms Found.Pnp614.lb_sc
#print axioms Found.Pnp614.dl_sc
#print axioms Found.Pnp614.l3
#print axioms Found.Pnp614.len_sc
