/-
  T330 piece 3029. found/Pnp3029 -- chain 3, step C3-7 s4 (TLA4): the tokenizer as a TL term.
  The tokenizer state of Pnp3027 is a TL value (control, (counter, output)). One bit step stepBT dispatches on the
  control state by nested ite on beqT with numerals (no new bound variables, so no shifting) and on the bit by ite;
  den_stepBT: it means stB. scanT runs the steps over the reversed bit list, and den_scanT: it means scanB. With
  scan_top, scanT on encA f [] from the start state gives the token list tkA f [] of the formula.
    * StT, numT, mkS, tokT, stepBT, den_numT, den_stepBT, scanT, scan_foldl, den_scanT, den_scan_top.
  CIC dependence: none.
-/
import found.Pnp3027
import found.Pnp3028
namespace Found.Pnp3029
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (beqT)
open Found.Pnp2987 (lrec_congr)
open Found.Pnp2989 (revT den_rev)
open Found.Pnp3025 (TokT)
open Found.Pnp3027 (St stB scanB scan_top)
open Found.Pnp3028 (foldlS lrec_foldl)
open Found.Pnp3023 (tkA)
open Found.Pnp821 (encA)

abbrev StT : Ty := .prod .nat (.prod .nat (.list TokT))

variable {G : List Ty}

/-- the numeral k. -/
def numT : Nat -> Tm G .nat
  | 0 => .zero
  | k + 1 => .succ (numT k)

abbrev BC (G : List Ty) : List Ty := StT :: .bool :: .list .bool :: G

def accB : Tm (BC G) StT := .var .z
def bitB : Tm (BC G) .bool := .var (.s .z)
def qB : Tm (BC G) .nat := .fst accB
def cB : Tm (BC G) .nat := .fst (.snd accB)
def oB : Tm (BC G) (.list TokT) := .snd (.snd accB)

def mkS (q c : Tm (BC G) .nat) (o : Tm (BC G) (.list TokT)) : Tm (BC G) StT := .pair q (.pair c o)
def tokT (t : Nat) (a : Tm (BC G) .nat) : Tm (BC G) TokT := .pair (numT t) a

/-- one bit step. -/
def stepBT : Tm (BC G) StT :=
  .ite (beqT qB (numT 0)) (.ite bitB (mkS (numT 2) cB oB) (mkS (numT 1) cB oB))
  (.ite (beqT qB (numT 1)) (.ite bitB (mkS (numT 0) (numT 0) (.cons (tokT 1 (numT 0)) oB)) (mkS (numT 4) (numT 0) oB))
  (.ite (beqT qB (numT 2)) (.ite bitB (mkS (numT 5) (numT 0) oB) (mkS (numT 3) (numT 0) oB))
  (.ite (beqT qB (numT 3)) (.ite bitB (mkS (numT 6) (numT 0) (.cons (tokT 3 (numT 0)) oB))
      (mkS (numT 6) (numT 0) (.cons (tokT 2 (numT 0)) oB)))
  (.ite (beqT qB (numT 4)) (.ite bitB (mkS (numT 4) (.succ cB) oB) (mkS (numT 6) (numT 0) (.cons (tokT 0 cB) oB)))
  (.ite (beqT qB (numT 5)) (.ite bitB (mkS (numT 5) (.succ cB) oB) (mkS (numT 6) (numT 0) (.cons (tokT 4 cB) oB)))
  (.ite (beqT qB (numT 6)) (.ite bitB (mkS (numT 0) (numT 0) (.cons (tokT 6 (numT 0)) oB))
      (mkS (numT 6) (numT 0) (.cons (tokT 5 (numT 0)) oB)))
    accB))))))

abbrev envB (r : Env G) (s : St) (b : Bool) (tl : List Bool) : Env (BC G) :=
  .cons (t := StT) s (.cons (t := .bool) b (.cons (t := .list .bool) tl r))

/-- **one bit step means stB.** -/
theorem den_stepBT (r : Env G) (tl : List Bool) : forall (s : St) (b : Bool),
    den stepBT (envB r s b tl) = stB s b
  | (0, _, _), false => rfl
  | (0, _, _), true => rfl
  | (1, _, _), false => rfl
  | (1, _, _), true => rfl
  | (2, _, _), false => rfl
  | (2, _, _), true => rfl
  | (3, _, _), false => rfl
  | (3, _, _), true => rfl
  | (4, _, _), false => rfl
  | (4, _, _), true => rfl
  | (5, _, _), false => rfl
  | (5, _, _), true => rfl
  | (6, _, _), false => rfl
  | (6, _, _), true => rfl
  | (_ + 7, _, _), false => rfl
  | (_ + 7, _, _), true => rfl

/-- the scan over a bit list. -/
def scanT (bits : Tm G (.list .bool)) (s0 : Tm G StT) : Tm G StT := .listrec (revT bits) s0 stepBT

theorem scan_foldl : forall (s : St) (l : List Bool), scanB s l = foldlS stB s l
  | _, [] => rfl
  | s, b :: l => scan_foldl (stB s b) l

/-- **the TL scan means scanB.** -/
theorem den_scanT (bits : Tm G (.list .bool)) (s0 : Tm G StT) (r : Env G) :
    den (scanT bits s0) r = scanB (den s0 r) (den bits r) := by
  show lrec (den s0 r) (fun b tl acc => den stepBT (envB r acc b tl)) (den (revT bits) r) = _
  refine (lrec_congr (A := St) (B := Bool) (den s0 r) _ (fun b _ acc => stB acc b)
    (fun b tl acc => den_stepBT r tl acc b) _).trans ?_
  rw [den_rev]
  exact (lrec_foldl stB (den bits r) (den s0 r)).trans (scan_foldl (den s0 r) (den bits r)).symm

/-- **from the bit code of a formula to its token list.** -/
theorem den_scan_top (bits : Tm G (.list .bool)) (s0 : Tm G StT) (r : Env G) (f : Found.Pnp815.AF)
    (hb : den bits r = encA f []) (hs : den s0 r = ((0 : Nat), (0 : Nat), ([] : List (Nat × Nat)))) :
    den (scanT bits s0) r = ((6 : Nat), (0 : Nat), tkA f []) := by
  rw [den_scanT, hb, hs]
  exact scan_top f

end Found.Pnp3029

#print axioms Found.Pnp3029.den_stepBT
#print axioms Found.Pnp3029.scan_foldl
#print axioms Found.Pnp3029.den_scanT
#print axioms Found.Pnp3029.den_scan_top
