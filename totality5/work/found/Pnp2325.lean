/-
  T330 piece 2325. found/Pnp2325 -- the keys of one level block are strictly increasing and lie in their level
  range (cell 3, local check of a run record).

  An event ((l, s), e) gets the key kb 4 (kb B l s) (code e) (code e < 4 is the kind and bit of the event). kL B l A
  lists the keys of the level-l events of A in order. For the events evI s A of one register the level-l keys are
  strictly increasing and at least kb 4 (kb B l s) 0 (blk_srt), and when every step is below B they are below
  kb 4 (kb B (l + 1) 0) 0, the first key of the next level (blk_lt). So the blocks of the successive levels, put one
  after the other, form one strictly increasing list (next piece).
    * code, code_lt, kL, AllGe, AllLt, ge_mono, srt_cons, kb_le, stepT, stepF, key_below, blk_srt, blk_lt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2323
import found.Pnp2324

namespace Found.Pnp2325

set_option autoImplicit false

open Found.Pnp2303 (Op)
open Found.Pnp2305 (Ev)
open Found.Pnp2310 (ltb lt_ltb srt)
open Found.Pnp2323 (kb kb_hi kb_lo)
open Found.Pnp2324 (evI)

def code : Ev -> Nat
  | .W false => 0
  | .W true => 1
  | .R false => 2
  | .R true => 3

theorem code_lt : forall e : Ev, code e < 4
  | .W false => Nat.zero_lt_succ 3
  | .W true => Nat.succ_lt_succ (Nat.zero_lt_succ 2)
  | .R false => Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
  | .R true => Nat.lt_succ_self 3

def kL (B l : Nat) : List ((Nat × Nat) × Ev) -> List Nat
  | [] => []
  | ((k, s), e) :: A => match Nat.beq k l with
    | true => kb 4 (kb B l s) (code e) :: kL B l A
    | false => kL B l A

def AllGe (c : Nat) : List Nat -> Prop
  | [] => True
  | a :: l => c <= a /\ AllGe c l

def AllLt (c : Nat) : List Nat -> Prop
  | [] => True
  | a :: l => a < c /\ AllLt c l

theorem ge_mono (c c' : Nat) (h : c' <= c) : forall l : List Nat, AllGe c l -> AllGe c' l
  | [], _ => True.intro
  | _ :: l, hl => And.intro (Nat.le_trans h hl.1) (ge_mono c c' h l hl.2)

theorem srt_cons (a c : Nat) : forall l : List Nat, srt l = true -> AllGe c l -> a < c -> srt (a :: l) = true
  | [], _, _, _ => rfl
  | b :: l, hs, hg, ha => by
    show (ltb a b && srt (b :: l)) = true
    rw [lt_ltb a b (Nat.lt_of_lt_of_le ha hg.1)]
    exact hs

theorem kb_le (B a t : Nat) : kb B a 0 <= kb B a t := Nat.add_le_add_left (Nat.zero_le t) _

theorem stepT (B l s c : Nat) (hc : c < 4) (L : List Nat)
    (ih : srt L = true /\ AllGe (kb 4 (kb B l (s + 1)) 0) L) :
    srt (kb 4 (kb B l s) c :: L) = true /\ AllGe (kb 4 (kb B l s) 0) (kb 4 (kb B l s) c :: L) := by
  have h1 : kb 4 (kb B l s) c < kb 4 (kb B l (s + 1)) 0 := kb_hi 4 _ _ c 0 (kb_lo B l s (s + 1) (Nat.lt_succ_self s)) hc
  have h2 : kb 4 (kb B l s) 0 <= kb 4 (kb B l (s + 1)) 0 := Nat.le_of_lt (Nat.lt_of_le_of_lt (kb_le 4 _ c) h1)
  exact And.intro (srt_cons _ _ L ih.1 ih.2 h1) (And.intro (kb_le 4 _ c) (ge_mono _ _ h2 L ih.2))

theorem stepF (B l s : Nat) (L : List Nat) (ih : srt L = true /\ AllGe (kb 4 (kb B l (s + 1)) 0) L) :
    srt L = true /\ AllGe (kb 4 (kb B l s) 0) L :=
  And.intro ih.1 (ge_mono _ _ (Nat.le_of_lt (kb_hi 4 _ _ 0 0 (kb_lo B l s (s + 1) (Nat.lt_succ_self s))
    (Nat.zero_lt_succ 3))) L ih.2)

theorem blk_srt (B l : Nat) : forall (A : List (Op × Nat)) (s : Nat),
    srt (kL B l (evI s A)) = true /\ AllGe (kb 4 (kb B l s) 0) (kL B l (evI s A))
  | [], _ => And.intro rfl True.intro
  | (.psh b, h) :: A, s => by
    have ih := blk_srt B l A (s + 1)
    show srt (match Nat.beq h l with
        | true => kb 4 (kb B l s) (code (Ev.W b)) :: kL B l (evI (s + 1) A)
        | false => kL B l (evI (s + 1) A)) = true /\
      AllGe (kb 4 (kb B l s) 0) (match Nat.beq h l with
        | true => kb 4 (kb B l s) (code (Ev.W b)) :: kL B l (evI (s + 1) A)
        | false => kL B l (evI (s + 1) A))
    cases Nat.beq h l with
    | true => exact stepT B l s _ (code_lt _) _ ih
    | false => exact stepF B l s _ ih
  | (.pp (some b), h + 1) :: A, s => by
    have ih := blk_srt B l A (s + 1)
    show srt (match Nat.beq h l with
        | true => kb 4 (kb B l s) (code (Ev.R b)) :: kL B l (evI (s + 1) A)
        | false => kL B l (evI (s + 1) A)) = true /\
      AllGe (kb 4 (kb B l s) 0) (match Nat.beq h l with
        | true => kb 4 (kb B l s) (code (Ev.R b)) :: kL B l (evI (s + 1) A)
        | false => kL B l (evI (s + 1) A))
    cases Nat.beq h l with
    | true => exact stepT B l s _ (code_lt _) _ ih
    | false => exact stepF B l s _ ih
  | (.pp (some _), 0) :: A, s => stepF B l s _ (blk_srt B l A (s + 1))
  | (.pp none, _) :: A, s => stepF B l s _ (blk_srt B l A (s + 1))
  | (.sk, _) :: A, s => stepF B l s _ (blk_srt B l A (s + 1))

theorem key_below (B l s c : Nat) (hs : s < B) (hc : c < 4) : kb 4 (kb B l s) c < kb 4 (kb B (l + 1) 0) 0 :=
  kb_hi 4 _ _ c 0 (kb_hi B l (l + 1) s 0 (Nat.lt_succ_self l) hs) hc

theorem blk_lt (B l : Nat) : forall (A : List (Op × Nat)) (s : Nat), s + A.length <= B ->
    AllLt (kb 4 (kb B (l + 1) 0) 0) (kL B l (evI s A))
  | [], _, _ => True.intro
  | (.psh b, h) :: A, s, hB => by
    have hs : s < B := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right s A.length)) hB
    have ih := blk_lt B l A (s + 1) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add s A.length)) hB)
    show AllLt _ (match Nat.beq h l with
        | true => kb 4 (kb B l s) (code (Ev.W b)) :: kL B l (evI (s + 1) A)
        | false => kL B l (evI (s + 1) A))
    cases Nat.beq h l with
    | true => exact And.intro (key_below B l s _ hs (code_lt _)) ih
    | false => exact ih
  | (.pp (some b), h + 1) :: A, s, hB => by
    have hs : s < B := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right s A.length)) hB
    have ih := blk_lt B l A (s + 1) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add s A.length)) hB)
    show AllLt _ (match Nat.beq h l with
        | true => kb 4 (kb B l s) (code (Ev.R b)) :: kL B l (evI (s + 1) A)
        | false => kL B l (evI (s + 1) A))
    cases Nat.beq h l with
    | true => exact And.intro (key_below B l s _ hs (code_lt _)) ih
    | false => exact ih
  | (.pp (some _), 0) :: A, s, hB => blk_lt B l A (s + 1) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add s A.length)) hB)
  | (.pp none, _) :: A, s, hB => blk_lt B l A (s + 1) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add s A.length)) hB)
  | (.sk, _) :: A, s, hB => blk_lt B l A (s + 1) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add s A.length)) hB)

end Found.Pnp2325
#print axioms Found.Pnp2325.code
#print axioms Found.Pnp2325.code_lt
#print axioms Found.Pnp2325.kL
#print axioms Found.Pnp2325.AllGe
#print axioms Found.Pnp2325.AllLt
#print axioms Found.Pnp2325.ge_mono
#print axioms Found.Pnp2325.srt_cons
#print axioms Found.Pnp2325.kb_le
#print axioms Found.Pnp2325.stepT
#print axioms Found.Pnp2325.stepF
#print axioms Found.Pnp2325.blk_srt
#print axioms Found.Pnp2325.key_below
#print axioms Found.Pnp2325.blk_lt
