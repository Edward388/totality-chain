/-
  T330 piece 2892. found/Pnp2892 -- cell 3, step C2b-3f-2: table shapes and no overflow across passes.
  TblN w m n bl says that bl has n blocks of m words of w + 1 bits each. A table of n' + n' such blocks with
  m = k + 1 is a list of pairs (pairs_of), and one pass gives n' blocks of m + m words (tbl_passN). LeT B0 bl says that
  every word value is at most B0; if B0 + B0 < 2^(w+1) the pairwise sums fit (fits_of), and after a pass every value
  is at most B0 + B0 (le_pass). So a table of 0/1 values in words of w + 1 bits stays exact for every pass j with
  2^(j+1) < 2^(w+1).
    * TblN, pairs_of, tbl_passN, LeB, LeT, fitsB_of, fits_of, leB_app, leB_sum, le_pass.
  CIC dependence: none.
-/
import found.Pnp2891
namespace Found.Pnp2892
set_option autoImplicit false
open Found.Pnp2885 (sumW sumL)
open Found.Pnp2889 (passBL BlkW PairsW)
open Found.Pnp2890 (blk_app blk_sum)
open Found.Pnp2891 (wordVal val_sumW FitsB FitsT)

def TblN (w m : Nat) : Nat -> List (List (List Bool)) -> Prop
  | 0, [] => True
  | 0, _ :: _ => False
  | _ + 1, [] => False
  | n + 1, c :: cs => BlkW w m c /\ TblN w m n cs

theorem succ_add' (a b : Nat) : (a + 1) + b = (a + b) + 1 := Nat.add_right_comm a 1 b

theorem pairs_of (w k : Nat) : forall (n : Nat) (bl : List (List (List Bool))), TblN w (k + 1) (n + n) bl -> PairsW w k bl
  | 0, [], _ => True.intro
  | 0, _ :: _, h => nomatch h
  | n + 1, bl, h => by
    have e : (n + 1) + (n + 1) = ((n + n) + 1) + 1 := congrArg (fun t => t + 1) (succ_add' n n)
    rw [e] at h
    match bl, h with
    | a :: b :: rest, h => exact And.intro h.1 (And.intro h.2.1 (pairs_of w k n rest h.2.2))

theorem tbl_passN (w m : Nat) : forall (n : Nat) (bl : List (List (List Bool))), TblN w m (n + n) bl ->
    TblN w (m + m) n (passBL bl)
  | 0, [], _ => True.intro
  | 0, _ :: _, h => nomatch h
  | n + 1, bl, h => by
    have e : (n + 1) + (n + 1) = ((n + n) + 1) + 1 := congrArg (fun t => t + 1) (succ_add' n n)
    rw [e] at h
    match bl, h with
    | a :: b :: rest, h =>
      exact And.intro (blk_app w m m a (sumL a b) h.1 (blk_sum w m a b h.1 h.2.1)) (tbl_passN w m n rest h.2.2)

def LeB (B0 : Nat) : List (List Bool) -> Prop
  | [] => True
  | a :: as => wordVal a <= B0 /\ LeB B0 as

def LeT (B0 : Nat) : List (List (List Bool)) -> Prop
  | [] => True
  | c :: cs => LeB B0 c /\ LeT B0 cs

theorem fitsB_of (w B0 : Nat) (hB : B0 + B0 < 2 ^ (w + 1)) : forall (m : Nat) (A B : List (List Bool)),
    BlkW w m A -> BlkW w m B -> LeB B0 A -> LeB B0 B -> FitsB A B
  | 0, [], [], _, _, _, _ => True.intro
  | 0, [], _ :: _, _, h, _, _ => nomatch h
  | 0, _ :: _, _, h, _, _, _ => nomatch h
  | _ + 1, [], _, h, _, _, _ => nomatch h
  | _ + 1, _ :: _, [], _, h, _, _ => nomatch h
  | m + 1, a :: A, b :: B, ha, hb, la, lb => by
    refine And.intro (ha.1.trans hb.1.symm) (And.intro ?_ (fitsB_of w B0 hB m A B ha.2 hb.2 la.2 lb.2))
    rw [ha.1]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add la.1 lb.1) hB

theorem fits_of (w m B0 : Nat) (hB : B0 + B0 < 2 ^ (w + 1)) : forall (n : Nat) (bl : List (List (List Bool))),
    TblN w m (n + n) bl -> LeT B0 bl -> FitsT bl
  | 0, [], _, _ => True.intro
  | 0, _ :: _, h, _ => nomatch h
  | n + 1, bl, h, hl => by
    have e : (n + 1) + (n + 1) = ((n + n) + 1) + 1 := congrArg (fun t => t + 1) (succ_add' n n)
    rw [e] at h
    match bl, h, hl with
    | a :: b :: rest, h, hl =>
      exact And.intro (fitsB_of w B0 hB m a b h.1 h.2.1 hl.1 hl.2.1) (fits_of w m B0 hB n rest h.2.2 hl.2.2)

theorem leB_mono (B0 B1 : Nat) (h : B0 <= B1) : forall (A : List (List Bool)), LeB B0 A -> LeB B1 A
  | [], _ => True.intro
  | _ :: A, ha => And.intro (Nat.le_trans ha.1 h) (leB_mono B0 B1 h A ha.2)

theorem leB_app (B0 : Nat) : forall (A S : List (List Bool)), LeB B0 A -> LeB B0 S -> LeB B0 (A ++ S)
  | [], _, _, hs => hs
  | _ :: A, S, ha, hs => And.intro ha.1 (leB_app B0 A S ha.2 hs)

theorem leB_sum (B0 : Nat) : forall (A B : List (List Bool)), FitsB A B -> LeB B0 A -> LeB B0 B ->
    LeB (B0 + B0) (sumL A B)
  | [], [], _, _, _ => True.intro
  | [], _ :: _, h, _, _ => nomatch h
  | _ :: _, [], h, _, _ => nomatch h
  | a :: A, b :: B, h, ha, hb => by
    refine And.intro ?_ (leB_sum B0 A B h.2.2 ha.2 hb.2)
    show wordVal (sumW a b) <= B0 + B0
    rw [val_sumW a b h.1 h.2.1]
    exact Nat.add_le_add ha.1 hb.1

/-- **After a pass every value is at most twice the old bound.** -/
theorem le_pass (B0 : Nat) : forall (bl : List (List (List Bool))), FitsT bl -> LeT B0 bl -> LeT (B0 + B0) (passBL bl)
  | [], _, _ => True.intro
  | [c], _, hl => And.intro (leB_mono B0 (B0 + B0) (Nat.le_add_right B0 B0) c hl.1) True.intro
  | a :: b :: rest, hf, hl => And.intro
      (leB_app _ a (sumL a b) (leB_mono B0 (B0 + B0) (Nat.le_add_right B0 B0) a hl.1) (leB_sum B0 a b hf.1 hl.1 hl.2.1))
      (le_pass B0 rest hf.2 hl.2.2)

end Found.Pnp2892

#print axioms Found.Pnp2892.succ_add'
#print axioms Found.Pnp2892.pairs_of
#print axioms Found.Pnp2892.tbl_passN
#print axioms Found.Pnp2892.fitsB_of
#print axioms Found.Pnp2892.fits_of
#print axioms Found.Pnp2892.leB_mono
#print axioms Found.Pnp2892.leB_app
#print axioms Found.Pnp2892.leB_sum
#print axioms Found.Pnp2892.le_pass
