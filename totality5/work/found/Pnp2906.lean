/-
  T330 piece 2906. found/Pnp2906 -- cell 3, step C2c-6d: the conversion, reversal loop and whole run.
  From 34 the reversal loop moves every one-word block of register 10 back onto register 9 (rv_loop; a one-word block
  is unchanged by the block move of Pnp2886). cv_run: from 0 to 61, a table tblM bs R of blocks of empty masks on
  register 9 becomes the zeta-format table tbl (wds W bs) R (Pnp2889): one word per block, holding the number of masks
  of that block. Its values are the block lengths (mapT_wds: mapT (wds W bs) = sng (lensB bs)), and with W = w + 1 every
  word has w + 1 bits when every block length is below 2^(w+1) (blk_wds).
    * len_incB, len_incN, wds, OW, ow_wds, rvC, rvN, rv_loop, rvC_eq, revC_wds, cvT, cv_run, mapT_wds, Below, blk_wds.
  CIC dependence: none.
-/
import found.Pnp2905
namespace Found.Pnp2906
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_push)
open Found.Pnp2883 (runsI_fragI revApp_twice len_revApp)
open Found.Pnp2876 (encW endB)
open Found.Pnp2885 (catR)
open Found.Pnp2886 (bmvN bmv_run)
open Found.Pnp2887 (peek_word peek_end)
open Found.Pnp2889 (tbl BlkW)
open Found.Pnp2891 (wordVal mapV mapT)
open Found.Pnp2869 (incB rep)
open Found.Pnp2903 (incN incN_val incN_len)
open Found.Pnp2896 (sng)
open Found.Pnp2897 (lensB)
open Found.Pnp2899 (tblM)
open Found.Pnp2900 (up2 revB)
open Found.Pnp2901 (revB_twice)
open Found.Pnp2902 (AllLen)
open Found.Pnp2904 (cvP fP fV)
open Found.Pnp2905 (wd outC cvF cv_fwd revC outC_eq)

theorem len_incB : forall (l : List Bool), l.length <= (incB l).length
  | [] => Nat.zero_le 1
  | false :: _ => Nat.le_refl _
  | true :: l => Nat.succ_le_succ (len_incB l)

theorem len_incN (m : Nat) : forall (n : Nat), m <= (incN n (rep m false)).length
  | 0 => Nat.le_of_eq (Found.Pnp2903.len_rep m).symm
  | n + 1 => Nat.le_trans (len_incN m n) (len_incB _)

def wds (W : Nat) : List (List (List Bool)) -> List (List (List Bool))
  | [] => []
  | B :: bs => [wd W B.length] :: wds W bs

/-- every block is one non-empty word. -/
def OW : List (List (List Bool)) -> Prop
  | [] => True
  | [] :: _ => False
  | [[]] :: _ => False
  | [_ :: _] :: D => OW D
  | (_ :: _ :: _) :: _ => False

theorem ow_wds (w : Nat) : forall (bs : List (List (List Bool))), OW (wds (w + 1) bs)
  | [] => True.intro
  | B :: bs => by
    show OW ([revApp (incN B.length (rep (w + 1) false)) []] :: wds (w + 1) bs)
    have hl : w + 1 <= (revApp (incN B.length (rep (w + 1) false)) []).length := by
      rw [len_revApp]; exact len_incN (w + 1) B.length
    generalize revApp (incN B.length (rep (w + 1) false)) [] = a at hl
    match a, hl with
    | _ :: _, _ => exact ow_wds w bs

def rvC : List (List (List Bool)) -> List Bool -> List Bool
  | [], s => s
  | B :: D, s => rvC D (catR B (endB ++ s))

def rvN : List (List (List Bool)) -> Nat
  | [] => 2 + 1
  | B :: D => 2 + 1 + 1 + 1 + bmvN B + 1 + rvN D

/-- **The reversal loop of the conversion.** -/
theorem rv_loop : forall (D : List (List (List Bool))) (t : List Bool) (x : Nat -> List Bool), OW D ->
    x 10 = tbl D t -> x 0 = [] ->
    Exists fun y : Nat -> List Bool => RunsI cvP (rvN D) 34 x 61 y /\ y 10 = t /\ y 0 = [] /\ y 9 = rvC D (x 9) /\
      (forall i, Nat.beq i 9 = false -> Nat.beq i 10 = false -> y i = x i)
  | [], t, x, _, h10, h0 => by
    have q1 : RunsI cvP 2 34 x 38 (upd (upd x 10 (true :: t)) 10 t) :=
      runsI_fragI cvP 34 _ fP 2 0 4 x _ (peek_end 10 t x h10)
    have q2 := run1I_jmp cvP 38 61 rfl (upd (upd x 10 (true :: t)) 10 t)
    have o : forall i, Nat.beq i 10 = false -> upd (upd x 10 (true :: t)) 10 t i = x i := fun i hi => up2 x 10 i _ _ hi
    exact ⟨_, runsI_seq _ 2 1 34 38 61 x _ _ q1 q2, upd_same _ 10 t, (o 0 rfl).trans h0, o 9 rfl, fun i _ hi => o i hi⟩
  | [] :: _, _, _, h, _, _ => nomatch h
  | [[]] :: _, _, _, h, _, _ => nomatch h
  | [b :: l] :: D, t, x, h, h10, h0 => by
    have q1 : RunsI cvP 2 34 x 37 x := runsI_fragI cvP 34 _ fP 2 0 3 x x (peek_word 10 _ x h10)
    have q2 := run1I_jmp cvP 37 39 rfl x
    have q3 := run1I_push cvP 39 9 true rfl x
    let xa := upd x 9 (true :: x 9)
    have q4 := run1I_push cvP 40 9 false rfl xa
    let xb := upd xa 9 (false :: xa 9)
    have bo : forall i, Nat.beq i 9 = false -> xb i = x i := fun i hi => up2 x 9 i _ _ hi
    have b9 : xb 9 = endB ++ x 9 := by
      show upd xa 9 _ 9 = _
      rw [upd_same]
      show false :: upd x 9 (true :: x 9) 9 = _
      rw [upd_same]; rfl
    have ⟨xc, q5r, c10, c0, c9, co⟩ := bmv_run 10 0 9 rfl rfl rfl [b :: l] (tbl D t) xb ((bo 10 rfl).trans h10)
      ((bo 0 rfl).trans h0)
    have q5 : RunsI cvP (bmvN [b :: l]) 41 xb 60 xc := runsI_fragI cvP 41 _ fV _ 0 19 xb xc q5r
    have q6 := run1I_jmp cvP 60 34 rfl xc
    have ⟨y, q, d10, d0, d9, dO⟩ := rv_loop D t xc h c10 c0
    have all := runsI_seq _ _ _ 34 34 61 x xc y (runsI_seq _ _ _ 34 60 34 x xc xc (runsI_seq _ _ _ 34 41 60 x xb xc
      (runsI_seq _ _ _ 34 40 41 x xa xb (runsI_seq _ _ _ 34 39 40 x x xa (runsI_seq _ _ _ 34 37 39 x x x q1 q2) q3) q4)
      q5) q6) q
    refine ⟨y, all, d10, d0, ?_, fun i i9 i10 => ?_⟩
    · rw [d9, c9, b9]
      rfl
    · rw [dO i i9 i10]
      cases e0 : Nat.beq i 0 with
      | false => rw [co i i10 e0 i9, bo i i9]
      | true =>
        have e : i = 0 := Nat.eq_of_beq_eq_true e0
        rw [e, c0, h0]
  | ([] :: _ :: _) :: _, _, _, h, _, _ => nomatch h
  | ((_ :: _) :: _ :: _) :: _, _, _, h, _, _ => nomatch h

theorem rvC_eq : forall (D A : List (List (List Bool))) (R : List Bool), rvC D (tbl A R) = tbl (revB D A) R
  | [], _, _ => rfl
  | B :: D, A, R => rvC_eq D (B :: A) R

theorem revC_wds (W : Nat) : forall (bs A : List (List (List Bool))), revC W bs A = revB (wds W bs) A
  | [], _ => rfl
  | B :: bs, A => revC_wds W bs ([wd W B.length] :: A)

theorem ow_revB : forall (X A : List (List (List Bool))), OW X -> OW A -> OW (revB X A)
  | [], _, _, ha => ha
  | [] :: _, _, h, _ => nomatch h
  | [[]] :: _, _, h, _ => nomatch h
  | [b :: l] :: X, A, h, ha => ow_revB X ([b :: l] :: A) h ha
  | ([] :: _ :: _) :: _, _, h, _ => nomatch h
  | ((_ :: _) :: _ :: _) :: _, _, h, _ => nomatch h

def cvT (W : Nat) (bs : List (List (List Bool))) : Nat := 1 + 1 + cvF W bs + 1 + 1 + rvN (revC W bs [])

/-- **The whole conversion.** -/
theorem cv_run (w : Nat) (bs : List (List (List Bool))) (R : List Bool) (x : Nat -> List Bool) (hl : AllLen 0 bs)
    (h9 : x 9 = tblM bs R) (h3 : x 3 = rep (w + 1) true) (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = [])
    (h4 : x 4 = []) :
    Exists fun y : Nat -> List Bool => RunsI cvP (cvT (w + 1) bs) 0 x 61 y /\ y 9 = tbl (wds (w + 1) bs) R /\
      y 10 = x 10 /\ y 0 = [] /\ y 1 = [] /\ y 2 = [] /\ y 3 = rep (w + 1) true /\ y 4 = [] /\
      (forall i, 10 < i -> y i = x i) := by
  have q1 := run1I_push cvP 0 10 true rfl x
  let xa := upd x 10 (true :: x 10)
  have q2 := run1I_push cvP 1 10 false rfl xa
  let xb := upd xa 10 (false :: xa 10)
  have bo : forall i, Nat.beq i 10 = false -> xb i = x i := fun i hi => up2 x 10 i _ _ hi
  have b10 : xb 10 = tbl [] (x 10) := by
    show upd xa 10 _ 10 = _
    rw [upd_same]
    show false :: upd x 10 (true :: x 10) 10 = _
    rw [upd_same]; rfl
  have ⟨y1, r1, a9, a3, a1, a2, a4, a0, a10, ao⟩ := cv_fwd (w + 1) bs R xb hl ((bo 9 rfl).trans h9)
    ((bo 3 rfl).trans h3) ((bo 1 rfl).trans h1) ((bo 2 rfl).trans h2) ((bo 4 rfl).trans h4)
  have q3 := run1I_push cvP 32 9 true rfl y1
  let xc := upd y1 9 (true :: y1 9)
  have q4 := run1I_push cvP 33 9 false rfl xc
  let xd := upd xc 9 (false :: xc 9)
  have dO : forall i, Nat.beq i 9 = false -> xd i = y1 i := fun i hi => up2 y1 9 i _ _ hi
  have d9 : xd 9 = tbl [] R := by
    show upd xc 9 _ 9 = _
    rw [upd_same]
    show false :: upd y1 9 (true :: y1 9) 9 = _
    rw [upd_same, a9]; rfl
  have d10 : xd 10 = tbl (revC (w + 1) bs []) (x 10) := by
    rw [dO 10 rfl, a10, b10, outC_eq]
  have d0 : xd 0 = [] := by
    rw [dO 0 rfl, a0, bo 0 rfl, h0]
  have hw : OW (revC (w + 1) bs []) := by
    rw [revC_wds]; exact ow_revB _ [] (ow_wds w bs) True.intro
  have ⟨y, r2, e10, e0, e9, eo⟩ := rv_loop (revC (w + 1) bs []) (x 10) xd hw d10 d0
  have all := runsI_seq _ _ _ 0 34 61 x xd y (runsI_seq _ _ _ 0 33 34 x xc xd (runsI_seq _ _ _ 0 32 33 x y1 xc
    (runsI_seq _ _ _ 0 2 32 x xb y1 (runsI_seq _ 1 1 0 1 2 x xa xb q1 q2) r1) q3) q4) r2
  refine ⟨y, all, ?_, e10, e0, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [e9, d9, rvC_eq, revC_wds, revB_twice]
    rfl
  · rw [eo 1 rfl rfl, dO 1 rfl, a1]
  · rw [eo 2 rfl rfl, dO 2 rfl, a2]
  · rw [eo 3 rfl rfl, dO 3 rfl, a3]
  · rw [eo 4 rfl rfl, dO 4 rfl, a4]
  · have ⟨j, hj⟩ := Nat.le.dest hi
    rw [Nat.add_comm] at hj
    rw [← hj]
    rw [eo _ rfl rfl, dO _ rfl, ao _ (Nat.le_add_left 11 j), bo _ rfl]

/-- **The values of the converted table are the block lengths.** -/
theorem mapT_wds (W : Nat) : forall (bs : List (List (List Bool))), mapT (wds W bs) = sng (lensB bs)
  | [] => rfl
  | B :: bs => by
    show [wordVal (revApp (incN B.length (rep W false)) [])] :: mapT (wds W bs) = [B.length] :: sng (lensB bs)
    rw [mapT_wds W bs]
    show [Found.Pnp2873.val (revApp (revApp (incN B.length (rep W false)) []) [])] :: _ = _
    rw [revApp_twice, incN_val]

/-- every block has fewer than b masks. -/
def Below (b : Nat) : List (List (List Bool)) -> Prop
  | [] => True
  | B :: bs => B.length < b /\ Below b bs

/-- **Every word has w + 1 bits.** -/
theorem blk_wds (w : Nat) : forall (bs : List (List (List Bool))), Below (2 ^ (w + 1)) bs ->
    Found.Pnp2892.TblN w (0 + 1) bs.length (wds (w + 1) bs)
  | [], _ => True.intro
  | B :: bs, h => by
    refine And.intro (And.intro ?_ True.intro) (blk_wds w bs h.2)
    show (revApp (incN B.length (rep (w + 1) false)) []).length = w + 1
    rw [len_revApp, incN_len (w + 1) B.length h.1]
    rfl

end Found.Pnp2906

#print axioms Found.Pnp2906.len_incB
#print axioms Found.Pnp2906.len_incN
#print axioms Found.Pnp2906.ow_wds
#print axioms Found.Pnp2906.rv_loop
#print axioms Found.Pnp2906.rvC_eq
#print axioms Found.Pnp2906.revC_wds
#print axioms Found.Pnp2906.ow_revB
#print axioms Found.Pnp2906.cv_run
#print axioms Found.Pnp2906.mapT_wds
#print axioms Found.Pnp2906.blk_wds
