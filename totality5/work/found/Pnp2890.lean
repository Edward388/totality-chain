/-
  T330 piece 2890. found/Pnp2890 -- cell 3, step C2b-3e-15: the reversal loop and one whole pass.
  After the forward loop register 10 holds the new blocks in reverse order, each reversed (Pnp2889.nbr); this is
  tbl of rb Cs [] (nbr_tbl). The reversal loop (158-184 of passP) moves the blocks of 10 back onto 9 one at a time
  above a fresh end mark (rev_run); moving reverses each block again, so 9 ends with the table of the new blocks in
  order (rv_rb). pass_run: from 0, with the table tbl bl [] on 9 (pairs of blocks of k + 1 words of w + 1 bits),
  registers 0-8 and 10 empty, the run reaches the end 185 of passP in passN bl steps with tbl (passBL bl) [] on 9,
  registers 0-8 and 10 empty and registers above 10 unchanged.
    * rb, rv, revAppL_twice, nbr_tbl, rv_rb, app_nil, TblW, blk_app, len_sumW, blk_sum, blk_rev, tbl_rb, tbl_pass,
      revN, rev_run, passN, pass_run.
  CIC dependence: none.
-/
import found.Pnp2889
namespace Found.Pnp2890
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_push)
open Found.Pnp2883 (runsI_fragI len_revApp)
open Found.Pnp2876 (encW endB)
open Found.Pnp2872 (addBits)
open Found.Pnp2884 (len_addBits)
open Found.Pnp2885 (catR rcat sumW sumL)
open Found.Pnp2886 (bmvN bmv_run)
open Found.Pnp2887 (peek_end peek_word revAppL)
open Found.Pnp2888 (passP fPk2 fB5 rcat_eq)
open Found.Pnp2889 (tbl passBL nbr BlkW PairsW fwdN fwd_run)

def rb : List (List (List Bool)) -> List (List (List Bool)) -> List (List (List Bool))
  | [], ds => ds
  | c :: cs, ds => rb cs (revAppL c [] :: ds)

def rv : List (List (List Bool)) -> List Bool -> List Bool
  | [], t => t
  | d :: ds, t => rv ds (rcat d (endB ++ t))

theorem revAppL_gen : forall (L M N : List (List Bool)), revAppL (revAppL L M) N = revAppL M (L ++ N)
  | [], _, _ => rfl
  | a :: L, M, N => revAppL_gen L (a :: M) N

theorem app_nil : forall (L : List (List Bool)), L ++ [] = L
  | [] => rfl
  | a :: L => congrArg (List.cons a) (app_nil L)

theorem app_nilB : forall (L : List (List (List Bool))), L ++ [] = L
  | [] => rfl
  | a :: L => congrArg (List.cons a) (app_nilB L)

theorem revAppL_twice (L : List (List Bool)) : revAppL (revAppL L []) [] = L :=
  (revAppL_gen L [] []).trans (app_nil L)

theorem nbr_tbl : forall (cs ds : List (List (List Bool))) (r : List Bool), nbr cs (tbl ds r) = tbl (rb cs ds) r
  | [], _, _ => rfl
  | c :: cs, ds, r => by
    show nbr cs (rcat c (endB ++ tbl ds r)) = tbl (rb cs (revAppL c [] :: ds)) r
    rw [rcat_eq]
    exact nbr_tbl cs (revAppL c [] :: ds) r

theorem rv_rb : forall (cs ds es : List (List (List Bool))) (r : List Bool),
    rv (rb cs ds) (tbl es r) = rv ds (tbl (cs ++ es) r)
  | [], _, _, _ => rfl
  | c :: cs, ds, es, r => by
    show rv (rb cs (revAppL c [] :: ds)) (tbl es r) = rv ds (tbl (c :: (cs ++ es)) r)
    rw [rv_rb cs (revAppL c [] :: ds) es r]
    show rv ds (rcat (revAppL c []) (endB ++ tbl (cs ++ es) r)) = _
    rw [rcat_eq, revAppL_twice]
    rfl

def TblW (w n : Nat) : List (List (List Bool)) -> Prop
  | [] => True
  | d :: ds => BlkW w n d /\ TblW w n ds

theorem blk_app (w : Nat) : forall (a b : Nat) (A B : List (List Bool)), BlkW w a A -> BlkW w b B -> BlkW w (b + a) (A ++ B)
  | 0, _, [], _, _, hb => hb
  | 0, _, _ :: _, _, h, _ => nomatch h
  | _ + 1, _, [], _, h, _ => nomatch h
  | a + 1, b, _ :: A, B, ha, hb => And.intro ha.1 (blk_app w a b A B ha.2 hb)

theorem len_sumW (a b : List Bool) : (sumW a b).length = a.length :=
  (len_revApp _ []).trans ((len_addBits false (revApp a []) (revApp b [])).trans (len_revApp a []))

theorem blk_sum (w : Nat) : forall (k : Nat) (A B : List (List Bool)), BlkW w k A -> BlkW w k B -> BlkW w k (sumL A B)
  | 0, [], [], _, _ => True.intro
  | 0, [], _ :: _, _, h => nomatch h
  | 0, _ :: _, _, h, _ => nomatch h
  | _ + 1, [], _, h, _ => nomatch h
  | _ + 1, _ :: _, [], _, h => nomatch h
  | k + 1, a :: A, b :: B, ha, hb => And.intro ((len_sumW a b).trans ha.1) (blk_sum w k A B ha.2 hb.2)

theorem blk_rev (w : Nat) : forall (a b : Nat) (C M : List (List Bool)), BlkW w a C -> BlkW w b M ->
    BlkW w (b + a) (revAppL C M)
  | 0, _, [], _, _, hm => hm
  | 0, _, _ :: _, _, h, _ => nomatch h
  | _ + 1, _, [], _, h, _ => nomatch h
  | a + 1, b, c :: C, M, hc, hm => by
    have e' : b + (a + 1) = (b + 1) + a := by rw [Nat.add_assoc, Nat.add_comm 1 a]
    rw [e']
    exact blk_rev w a (b + 1) C (c :: M) hc.2 (And.intro hc.1 hm)

theorem tbl_rb (w n : Nat) : forall (cs ds : List (List (List Bool))), TblW w n cs -> TblW w n ds -> TblW w n (rb cs ds)
  | [], _, _, hd => hd
  | c :: cs, ds, hc, hd => tbl_rb w n cs (revAppL c [] :: ds) hc.2
      (And.intro (by have h := blk_rev w n 0 c [] hc.1 True.intro; rw [Nat.zero_add] at h; exact h) hd)

theorem tbl_pass (w k : Nat) : forall bl : List (List (List Bool)), PairsW w k bl -> TblW w ((k + 1) + (k + 1)) (passBL bl)
  | [], _ => True.intro
  | [_], h => nomatch h
  | a :: b :: rest, h => And.intro (blk_app w (k + 1) (k + 1) a (sumL a b) h.1 (blk_sum w (k + 1) a b h.1 h.2.1))
      (tbl_pass w k rest h.2.2)

def revN : List (List (List Bool)) -> Nat
  | [] => 3
  | d :: ds => 2 + 1 + 1 + 1 + bmvN d + 1 + revN ds

/-- **The reversal loop.** -/
theorem rev_run (w m : Nat) : forall (ds : List (List (List Bool))) (r10 : List Bool) (x : Nat -> List Bool),
    TblW w (m + 1) ds -> x 10 = tbl ds r10 -> x 4 = [] ->
    Exists fun y : Nat -> List Bool => RunsI passP (revN ds) 158 x 185 y /\ y 9 = rv ds (x 9) /\ y 10 = r10 /\
      y 4 = [] /\ (forall i, Nat.beq i 4 = false -> Nat.beq i 9 = false -> Nat.beq i 10 = false -> y i = x i)
  | [], r10, x, _, h10, h4 => by
    have q1 : RunsI passP 2 158 x 162 (upd (upd x 10 (true :: r10)) 10 r10) :=
      runsI_fragI passP 158 _ fPk2 2 0 4 x _ (peek_end 10 r10 x h10)
    have q2 := run1I_jmp passP 162 185 rfl (upd (upd x 10 (true :: r10)) 10 r10)
    have o : forall i, Nat.beq i 10 = false -> upd (upd x 10 (true :: r10)) 10 r10 i = x i := fun i hi => by
      rw [upd_other _ 10 i _ hi]; exact upd_other x 10 i _ hi
    exact ⟨_, runsI_seq _ 2 1 158 162 185 x _ _ q1 q2, o 9 rfl, upd_same _ 10 r10, (o 4 rfl).trans h4,
      fun i _ _ hi => o i hi⟩
  | [] :: _, _, _, h, _, _ => nomatch h.1
  | ([] :: _) :: _, _, _, h, _, _ => nomatch h.1.1
  | ((b :: l) :: D') :: ds, r10, x, h, h10, h4 => by
    have q1 : RunsI passP 2 158 x 161 x := runsI_fragI passP 158 _ fPk2 2 0 3 x x (peek_word 10 _ x h10)
    have q2 := run1I_jmp passP 161 163 rfl x
    have q3 := run1I_push passP 163 9 true rfl x
    let xa := upd x 9 (true :: x 9)
    have q4 := run1I_push passP 164 9 false rfl xa
    let xb := upd xa 9 (false :: xa 9)
    have xbo : forall i, Nat.beq i 9 = false -> xb i = x i := fun i hi => by
      show upd xa 9 _ i = x i
      rw [upd_other _ 9 i _ hi]; exact upd_other x 9 i _ hi
    have xb9 : xb 9 = endB ++ x 9 := by
      show upd xa 9 _ 9 = _
      rw [upd_same]
      show false :: upd x 9 (true :: x 9) 9 = _
      rw [upd_same]; rfl
    have ⟨xc, q5r, c10, c4, c9, co⟩ := bmv_run 10 4 9 rfl rfl rfl ((b :: l) :: D') (tbl ds r10) xb
      ((xbo 10 rfl).trans h10) ((xbo 4 rfl).trans h4)
    have q5 : RunsI passP (bmvN ((b :: l) :: D')) 165 xb 184 xc := runsI_fragI passP 165 _ fB5 _ 0 19 xb xc q5r
    have q6 := run1I_jmp passP 184 158 rfl xc
    have ⟨y, q, y9, y10, y4, yo⟩ := rev_run w m ds r10 xc h.2 c10 c4
    have all := runsI_seq _ _ _ 158 158 185 x xc y (runsI_seq _ _ _ 158 184 158 x xc xc (runsI_seq _ _ _ 158 165 184 x xb xc
      (runsI_seq _ _ _ 158 164 165 x xa xb (runsI_seq _ _ _ 158 163 164 x x xa (runsI_seq _ _ _ 158 161 163 x x x q1 q2)
      q3) q4) q5) q6) q
    refine ⟨y, all, ?_, y10, y4, fun i h4' h9' h10' => (yo i h4' h9' h10').trans ((co i h10' h4' h9').trans (xbo i h9'))⟩
    rw [y9, c9, xb9]
    rfl

def passN (bl : List (List (List Bool))) : Nat :=
  1 + 1 + fwdN bl + 1 + 1 + revN (rb (passBL bl) [])

/-- **One whole pass.** -/
theorem pass_run (w k : Nat) (bl : List (List (List Bool))) (x : Nat -> List Bool) (hp : PairsW w k bl)
    (h9 : x 9 = tbl bl []) (h10 : x 10 = [])
    (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) :
    Exists fun y : Nat -> List Bool => RunsI passP (passN bl) 0 x 185 y /\ y 9 = tbl (passBL bl) [] /\ y 10 = [] /\
      y 0 = [] /\ y 1 = [] /\ y 2 = [] /\ y 3 = [] /\ y 4 = [] /\ y 5 = [] /\ y 6 = [] /\ y 7 = [] /\ y 8 = [] /\
      (forall i, 10 < i -> y i = x i) := by
  have q1 := run1I_push passP 0 10 true rfl x
  let xa := upd x 10 (true :: x 10)
  have q2 := run1I_push passP 1 10 false rfl xa
  let xb := upd xa 10 (false :: xa 10)
  have xbo : forall i, Nat.beq i 10 = false -> xb i = x i := fun i hi => by
    show upd xa 10 _ i = x i
    rw [upd_other _ 10 i _ hi]; exact upd_other x 10 i _ hi
  have xb10 : xb 10 = endB ++ [] := by
    show upd xa 10 _ 10 = _
    rw [upd_same]
    show false :: upd x 10 (true :: x 10) 10 = _
    rw [upd_same, h10]; rfl
  have ⟨xc, q3, c9, c10, c0, c1, c2, c3, c4, c5, c6, c7, c8, co⟩ := fwd_run w k bl [] xb hp ((xbo 9 rfl).trans h9)
    ((xbo 0 rfl).trans h0) ((xbo 1 rfl).trans h1) ((xbo 2 rfl).trans h2) ((xbo 3 rfl).trans h3) ((xbo 4 rfl).trans h4)
    ((xbo 5 rfl).trans h5) ((xbo 6 rfl).trans h6) ((xbo 7 rfl).trans h7) ((xbo 8 rfl).trans h8)
  have q4 := run1I_push passP 156 9 true rfl xc
  let xd := upd xc 9 (true :: xc 9)
  have q5 := run1I_push passP 157 9 false rfl xd
  let xe := upd xd 9 (false :: xd 9)
  have xeo : forall i, Nat.beq i 9 = false -> xe i = xc i := fun i hi => by
    show upd xd 9 _ i = xc i
    rw [upd_other _ 9 i _ hi]; exact upd_other xc 9 i _ hi
  have xe9 : xe 9 = tbl [] [] := by
    show upd xd 9 _ 9 = _
    rw [upd_same]
    show false :: upd xc 9 (true :: xc 9) 9 = _
    rw [upd_same, c9]; rfl
  have xe10 : xe 10 = tbl (rb (passBL bl) []) [] := by
    rw [xeo 10 rfl, c10, xb10]
    exact nbr_tbl (passBL bl) [] []
  have hw : TblW w ((k + 1 + k) + 1) (rb (passBL bl) []) := tbl_rb w _ (passBL bl) [] (tbl_pass w k bl hp) True.intro
  have ⟨y, q6, y9, y10, y4, yo⟩ := rev_run w (k + 1 + k) (rb (passBL bl) []) [] xe hw xe10 ((xeo 4 rfl).trans c4)
  have all := runsI_seq _ _ _ 0 158 185 x xe y (runsI_seq _ _ _ 0 157 158 x xd xe (runsI_seq _ _ _ 0 156 157 x xc xd
    (runsI_seq _ _ _ 0 2 156 x xb xc (runsI_seq _ _ _ 0 1 2 x xa xb q1 q2) q3) q4) q5) q6
  have fr : forall i, Nat.beq i 4 = false -> Nat.beq i 9 = false -> Nat.beq i 10 = false -> y i = xc i :=
    fun i a b c => (yo i a b c).trans (xeo i b)
  refine ⟨y, all, ?_, y10, (fr 0 rfl rfl rfl).trans c0, (fr 1 rfl rfl rfl).trans c1, (fr 2 rfl rfl rfl).trans c2,
    (fr 3 rfl rfl rfl).trans c3, y4, (fr 5 rfl rfl rfl).trans c5, (fr 6 rfl rfl rfl).trans c6,
    (fr 7 rfl rfl rfl).trans c7, (fr 8 rfl rfl rfl).trans c8, ?_⟩
  · rw [y9, xe9, rv_rb (passBL bl) [] [] [], app_nilB]
    rfl
  · intro i hi
    have ⟨j, hj⟩ := Nat.le.dest hi
    rw [Nat.add_comm] at hj
    rw [← hj]
    exact (fr _ rfl rfl rfl).trans ((co _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self 10) (Nat.le_add_left 11 j))).trans
      (xbo _ rfl))

end Found.Pnp2890

#print axioms Found.Pnp2890.revAppL_gen
#print axioms Found.Pnp2890.app_nil
#print axioms Found.Pnp2890.app_nilB
#print axioms Found.Pnp2890.revAppL_twice
#print axioms Found.Pnp2890.nbr_tbl
#print axioms Found.Pnp2890.rv_rb
#print axioms Found.Pnp2890.blk_app
#print axioms Found.Pnp2890.len_sumW
#print axioms Found.Pnp2890.blk_sum
#print axioms Found.Pnp2890.blk_rev
#print axioms Found.Pnp2890.tbl_rb
#print axioms Found.Pnp2890.tbl_pass
#print axioms Found.Pnp2890.rev_run
#print axioms Found.Pnp2890.pass_run
