/-
  T330 piece 2893. found/Pnp2893 -- cell 3, step C2b-3f-3: k passes in a loop.
  loopP pops one token of the counter register 11 and runs passP (Pnp2888-2890), until 11 is empty. A table of pw2 j
  blocks of m' + 1 words (pw2 0 = 1, pw2 (j + 1) = pw2 j + pw2 j), each word value at most B0, with OkB w j B0 (the
  values never reach 2^(w+1) in the j passes), and a counter of length j, ends after loopN j bl steps with
  tbl (iterP j bl) [] on 9 (loop_run); read as values it is rounds j of the table (Pnp2875), so the register machine
  computes the zeta passes exactly (iter_rounds).
    * loopP, fL, pw2, OkB, iterP, loopN, loop_run, iter_rounds.
  CIC dependence: none.
-/
import found.Pnp2892
namespace Found.Pnp2893
set_option autoImplicit false
open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp21 (Frag)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop1 run1I_pop0 run1I_popE)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2875 (round rounds)
open Found.Pnp2888 (passP)
open Found.Pnp2889 (tbl passBL)
open Found.Pnp2890 (passN pass_run)
open Found.Pnp2891 (mapT FitsT pass_round)
open Found.Pnp2892 (TblN pairs_of tbl_passN LeT fits_of le_pass)

def loopP : List Ins := [.pop 11 187 1 1] ++ (shiftL 1 passP ++ [.jmp 0])

theorem fL : Frag loopP 1 passP :=
  (fragAt_skip [.pop 11 187 1 1] _ 0 1 passP (fragAt_head 1 passP _) : FragAt loopP 1 1 _)

def pw2 : Nat -> Nat
  | 0 => 1
  | j + 1 => pw2 j + pw2 j

def OkB (w : Nat) : Nat -> Nat -> Prop
  | 0, _ => True
  | j + 1, B0 => B0 + B0 < 2 ^ (w + 1) /\ OkB w j (B0 + B0)

def iterP : Nat -> List (List (List Bool)) -> List (List (List Bool))
  | 0, bl => bl
  | j + 1, bl => iterP j (passBL bl)

def loopN : Nat -> List (List (List Bool)) -> Nat
  | 0, _ => 1
  | j + 1, bl => 1 + passN bl + 1 + loopN j (passBL bl)

/-- **k passes in a loop.** -/
theorem loop_run (w : Nat) : forall (j m B0 : Nat) (bl : List (List (List Bool))) (c : List Bool) (x : Nat -> List Bool),
    c.length = j -> TblN w (m + 1) (pw2 j) bl -> LeT B0 bl -> OkB w j B0 ->
    x 11 = c -> x 9 = tbl bl [] -> x 10 = [] ->
    x 0 = [] -> x 1 = [] -> x 2 = [] -> x 3 = [] -> x 4 = [] -> x 5 = [] -> x 6 = [] -> x 7 = [] -> x 8 = [] ->
    Exists fun y : Nat -> List Bool => RunsI loopP (loopN j bl) 0 x 187 y /\ y 9 = tbl (iterP j bl) [] /\
      y 11 = [] /\ (forall i, 11 < i -> y i = x i)
  | 0, _, _, bl, [], x, _, _, _, _, h11, h9, _, _, _, _, _, _, _, _, _, _ =>
    ⟨x, run1I_popE loopP 0 11 187 1 1 rfl x h11, h9, h11, fun _ _ => rfl⟩
  | 0, _, _, _, _ :: _, _, hc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => nomatch hc
  | _ + 1, _, _, _, [], _, hc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => nomatch hc
  | j + 1, m, B0, bl, t :: c, x, hc, ht, hl, hok, h11, h9, h10, h0, h1, h2, h3, h4, h5, h6, h7, h8 => by
    have q1 : RunsI loopP 1 0 x 1 (upd x 11 c) := by
      cases t with
      | false => exact run1I_pop0 loopP 0 11 187 1 1 rfl x c h11
      | true => exact run1I_pop1 loopP 0 11 187 1 1 rfl x c h11
    have o1 : forall i, Nat.beq i 11 = false -> upd x 11 c i = x i := fun i hi => upd_other x 11 i c hi
    have hp := pairs_of w m (pw2 j) bl ht
    have ⟨y1, r1, a9, a10, a0, a1, a2, a3, a4, a5, a6, a7, a8, ao⟩ := pass_run w m bl (upd x 11 c) hp
      ((o1 9 rfl).trans h9) ((o1 10 rfl).trans h10) ((o1 0 rfl).trans h0) ((o1 1 rfl).trans h1)
      ((o1 2 rfl).trans h2) ((o1 3 rfl).trans h3) ((o1 4 rfl).trans h4) ((o1 5 rfl).trans h5)
      ((o1 6 rfl).trans h6) ((o1 7 rfl).trans h7) ((o1 8 rfl).trans h8)
    have q2 : RunsI loopP (passN bl) 1 (upd x 11 c) 186 y1 := runsI_fragI loopP 1 passP fL _ 0 185 _ y1 r1
    have q3 := run1I_jmp loopP 186 0 rfl y1
    have y11 : y1 11 = c := (ao 11 (Nat.lt_succ_self 10)).trans (upd_same x 11 c)
    have ht' : TblN w ((m + 1) + (m + 1)) (pw2 j) (passBL bl) := tbl_passN w (m + 1) (pw2 j) bl ht
    have hl' : LeT (B0 + B0) (passBL bl) := le_pass B0 bl (fits_of w (m + 1) B0 hok.1 (pw2 j) bl ht hl) hl
    have ⟨y, r, b9, b11, bo⟩ := loop_run w j (m + 1 + m) (B0 + B0) (passBL bl) c y1 (Nat.succ.inj hc) ht' hl' hok.2
      y11 a9 a10 a0 a1 a2 a3 a4 a5 a6 a7 a8
    have all := runsI_seq _ _ _ 0 0 187 x y1 y (runsI_seq _ _ _ 0 186 0 x y1 y1 (runsI_seq _ _ _ 0 1 186 x _ y1 q1 q2) q3) r
    refine ⟨y, all, b9, b11, fun i hi => ?_⟩
    have hi10 : 10 < i := Nat.lt_trans (Nat.lt_succ_self 10) hi
    have hb : Nat.beq i 11 = false := Found.Pnp2884.beq_lt i 11 hi
    exact (bo i hi).trans ((ao i hi10).trans (o1 i hb))

/-- **Read as values, the loop computes the zeta rounds.** -/
theorem iter_rounds (w : Nat) : forall (j m B0 : Nat) (bl : List (List (List Bool))),
    TblN w (m + 1) (pw2 j) bl -> LeT B0 bl -> OkB w j B0 -> mapT (iterP j bl) = rounds j (mapT bl)
  | 0, _, _, _, _, _, _ => rfl
  | j + 1, m, B0, bl, ht, hl, hok => by
    show mapT (iterP j (passBL bl)) = rounds j (round (mapT bl))
    rw [← pass_round bl (fits_of w (m + 1) B0 hok.1 (pw2 j) bl ht hl)]
    exact iter_rounds w j (m + 1 + m) (B0 + B0) (passBL bl) (tbl_passN w (m + 1) (pw2 j) bl ht)
      (le_pass B0 bl (fits_of w (m + 1) B0 hok.1 (pw2 j) bl ht hl) hl) hok.2

end Found.Pnp2893

#print axioms Found.Pnp2893.fL
#print axioms Found.Pnp2893.loop_run
#print axioms Found.Pnp2893.iter_rounds
