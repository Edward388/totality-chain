/-
  T330 piece 2889. found/Pnp2889 -- cell 3, step C2b-3e-14: the forward loop of a pass.
  A table is a list of blocks; in register 9 it is tbl: each block (catR of its words) is followed by the
  end-of-block mark, and an empty block ends the table. BlkW w k C says that C has k words, each of w + 1 bits, and
  PairsW w k bl that bl is a list of pairs of such blocks with k + 1 words. passBL replaces each pair A, B by the one
  block A ++ sumL A B (the list form of a zeta level). nbr is the form of register 10 while it is built: each new
  block reversed (rcat) above an end mark. fwd_run: from the loop head 2, with the table on 9 and registers 0-8
  empty, the run reaches 156 in fwdN bl steps with the table and its end removed from 9, register 10 holding nbr of
  the new blocks, registers 0-8 empty and registers above 10 unchanged.
    * tbl, passBL, nbr, BlkW, PairsW, blk_same, fwdN, fwd_run.
  CIC dependence: none.
-/
import found.Pnp2888
namespace Found.Pnp2889
set_option autoImplicit false
open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp)
open Found.Pnp2883 (runsI_fragI)
open Found.Pnp2876 (encW endB)
open Found.Pnp2885 (catR rcat sumL SameL)
open Found.Pnp2887 (peek_end)
open Found.Pnp2888 (passP fPk1 pairN pair_body)

def tbl : List (List (List Bool)) -> List Bool -> List Bool
  | [], r => endB ++ r
  | c :: cs, r => catR c (endB ++ tbl cs r)

def passBL : List (List (List Bool)) -> List (List (List Bool))
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a ++ sumL a b) :: passBL rest

def nbr : List (List (List Bool)) -> List Bool -> List Bool
  | [], acc => acc
  | c :: cs, acc => nbr cs (rcat c (endB ++ acc))

def BlkW (w : Nat) : Nat -> List (List Bool) -> Prop
  | 0, [] => True
  | 0, _ :: _ => False
  | _ + 1, [] => False
  | k + 1, a :: as => a.length = w + 1 /\ BlkW w k as

def PairsW (w k : Nat) : List (List (List Bool)) -> Prop
  | [] => True
  | [_] => False
  | a :: b :: rest => BlkW w (k + 1) a /\ BlkW w (k + 1) b /\ PairsW w k rest

theorem blk_same (w : Nat) : forall (k : Nat) (A B : List (List Bool)), BlkW w k A -> BlkW w k B -> SameL A B
  | 0, [], [], _, _ => True.intro
  | 0, [], _ :: _, _, h => nomatch h
  | 0, _ :: _, _, h, _ => nomatch h
  | _ + 1, [], _, h, _ => nomatch h
  | _ + 1, _ :: _, [], _, h => nomatch h
  | k + 1, _ :: A, _ :: B, ha, hb => And.intro (ha.1.trans hb.1.symm) (blk_same w k A B ha.2 hb.2)

def fwdN : List (List (List Bool)) -> Nat
  | [] => 3
  | [_] => 0
  | a :: b :: rest => pairN a b + fwdN rest

/-- **The forward loop of a pass.** -/
theorem fwd_run (w k : Nat) : forall (bl : List (List (List Bool))) (restT : List Bool) (x : Nat -> List Bool),
    PairsW w k bl -> x 9 = tbl bl restT ->
    x 0 = [] -> x 1 = [] -> x 2 = [] -> x 3 = [] -> x 4 = [] -> x 5 = [] -> x 6 = [] -> x 7 = [] -> x 8 = [] ->
    Exists fun y : Nat -> List Bool => RunsI passP (fwdN bl) 2 x 156 y /\ y 9 = restT /\
      y 10 = nbr (passBL bl) (x 10) /\
      y 0 = [] /\ y 1 = [] /\ y 2 = [] /\ y 3 = [] /\ y 4 = [] /\ y 5 = [] /\ y 6 = [] /\ y 7 = [] /\ y 8 = [] /\
      (forall i, 10 < i -> y i = x i)
  | [], restT, x, _, hT, h0, h1, h2, h3, h4, h5, h6, h7, h8 => by
    have q1 : RunsI passP 2 2 x 6 (upd (upd x 9 (true :: restT)) 9 restT) :=
      runsI_fragI passP 2 _ fPk1 2 0 4 x _ (peek_end 9 restT x hT)
    have q2 := run1I_jmp passP 6 156 rfl (upd (upd x 9 (true :: restT)) 9 restT)
    have o : forall i, Nat.beq i 9 = false -> upd (upd x 9 (true :: restT)) 9 restT i = x i := fun i hi => by
      rw [upd_other _ 9 i _ hi]; exact upd_other x 9 i _ hi
    refine ⟨_, runsI_seq _ 2 1 2 6 156 x _ _ q1 q2, upd_same _ 9 restT, o 10 rfl, (o 0 rfl).trans h0,
      (o 1 rfl).trans h1, (o 2 rfl).trans h2, (o 3 rfl).trans h3, (o 4 rfl).trans h4, (o 5 rfl).trans h5,
      (o 6 rfl).trans h6, (o 7 rfl).trans h7, (o 8 rfl).trans h8, ?_⟩
    intro i hi
    have ⟨j, hj⟩ := Nat.le.dest hi
    rw [Nat.add_comm] at hj
    rw [← hj]
    exact o _ rfl
  | [_], _, _, hp, _, _, _, _, _, _, _, _, _, _ => nomatch hp
  | [] :: _ :: _, _, _, hp, _, _, _, _, _, _, _, _, _, _ => nomatch hp.1
  | ([] :: _) :: _ :: _, _, _, hp, _, _, _, _, _, _, _, _, _, _ => nomatch hp.1.1
  | ((b :: l) :: A') :: B :: rest, restT, x, hp, hT, h0, h1, h2, h3, h4, h5, h6, h7, h8 => by
    have hs : SameL ((b :: l) :: A') B := blk_same w (k + 1) _ B hp.1 hp.2.1
    have ⟨y1, r1, a9, a10, a0, a1, a2, a3, a4, a5, a6, a7, a8, ao⟩ :=
      pair_body b l A' B (tbl rest restT) x hs hT h0 h1 h2 h3 h4 h5 h6 h7 h8
    have ⟨y, r, b9, b10, b0, b1, b2, b3, b4, b5, b6, b7, b8, bo⟩ :=
      fwd_run w k rest restT y1 hp.2.2 a9 a0 a1 a2 a3 a4 a5 a6 a7 a8
    refine ⟨y, runsI_seq _ _ _ 2 2 156 x y1 y r1 r, b9, ?_, b0, b1, b2, b3, b4, b5, b6, b7, b8,
      fun i hi => (bo i hi).trans (ao i hi)⟩
    rw [b10, a10]
    rfl

end Found.Pnp2889

#print axioms Found.Pnp2889.blk_same
#print axioms Found.Pnp2889.fwd_run
