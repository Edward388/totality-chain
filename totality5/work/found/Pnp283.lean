/-
  T330 piece 283. found/Pnp283 -- one register program for the exponential diagonal language
  (route W, step W4c (1)).

  pad_full: the padding stage padP (Pnp277) ends with 1^(2^|z|) 0 z in register 16 and every other
  register empty. PX Fs cf = padP, MOVE 16 2, MOVE 2 13, then the one-stage program SP Fs cf
  (Owf446) at offset 40: from z it computes, as one program, what the stages Fs compute on the
  padded input with fuel pe cf |padE z|. px_res: resRM (PX Fs cf) t z = some r once t reaches
  pxB, a bound exponential in |z|; lx_dec: LX (Pnp281) is decided by one register program within
  pxB steps on every input (DecT).
    * iter_c, pad_full, PX, frag lemmas, px_start, px_res, lx_dec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp282
import found.Owf446

namespace Found.Pnp283

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins Cfg run step exec upd selR nthI move revApp upd_same upd_other popTo)
open Found.Pnp21 (Frag Runs runs_seq frag_move_run shift)
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr revApp_tr)
open Found.Pnp59 (inpR)
open Found.Owf4 (resRM outBit)
open Found.Owf147 (tr_len)
open Found.Pnp274 (fo nbo fo_other)
open Found.Pnp277 (padP dup_run frag_dbl8 frag_mv19 frag_mv25 push_run e_pad)
open Found.Owf125 (frun res_of_runs)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (len_app map_len)
open Found.Owf132 (bndN)
open Found.Owf446 (SP sp_res runs_eqv)
open Found.Owf444 (res_runs exit_inside)
open Found.Pnp68 (Inside frag_runs)
open Found.Pnp278 (padE padE_len)

theorem iter_c (c : Nat) (f : (Nat -> List Bool) -> (Nat -> List Bool)) (hk : forall y, f y c = y c) :
    forall (l : List Bool) (x : Nat -> List Bool), x c = l -> iter c f l x c = []
  | [], _, h => h
  | _ :: l, x, _ => iter_c c f hk l (f (upd x c l)) ((hk _).trans (upd_same x c l))

theorem pad_full (z : List Bool) : Exists fun N => Exists fun y =>
    N <= 13 * pow2 z.length + 11 * z.length + 6 /\ Runs padP N 0 (inpR z) padP.length y /\
      y 16 = tr (pow2 z.length * 1) ++ false :: z /\ (forall i, Nat.beq i 16 = false -> y i = []) := by
  have i13 : inpR z 13 = z := Found.Pnp59.inpR_13 z
  have ⟨y1, R1, y113, y12, y13, y1O⟩ := dup_run z (inpR z) i13
  have q : forall i, Nat.beq i 13 = false -> inpR z i = [] := fun i h => Found.Owf137.inp_other z i h
  -- register 4 := 1
  have R2 := push_run 7 4 true y1 rfl
  let y2 := upd y1 4 (true :: y1 4)
  have y24 : y2 4 = tr 1 := by
    show upd y1 4 (true :: y1 4) 4 = true :: []
    rw [upd_same, y1O 4 rfl rfl rfl, q 4 rfl]
  have y25 : y2 5 = [] := (upd_other y1 4 5 _ rfl).trans ((y1O 5 rfl rfl rfl).trans (q 5 rfl))
  have y23 : y2 3 = tr z.length := by
    rw [show y2 3 = y1 3 from upd_other y1 4 3 _ rfl, y13, q 3 rfl, Found.Owf125.app_nil']
  -- doubling at offset 8
  have ⟨R3, y34, y35, y3O⟩ := Found.Pnp276.dbl_runO 3 4 5 padP 8 frag_dbl8 rfl rfl rfl rfl rfl rfl
    (tr z.length) y2 1 y23 y24 y25
  let y3 := iter 3 (fo 4 5) (tr z.length) y2
  have y32 : y3 2 = revApp z [] := by
    show iter 3 (fo 4 5) (tr z.length) y2 2 = _
    rw [y3O 2 rfl rfl rfl, show y2 2 = y1 2 from upd_other y1 4 2 _ rfl, y12, q 2 rfl]
  have y316 : y3 16 = [] := by
    show iter 3 (fo 4 5) (tr z.length) y2 16 = _
    rw [y3O 16 rfl rfl rfl, show y2 16 = y1 16 from upd_other y1 4 16 _ rfl, y1O 16 rfl rfl rfl, q 16 rfl]
  rw [tr_len] at y34
  -- MOVE 2 16
  have ⟨y4, R4, y416, y42, y4O⟩ := Found.Owf148.mvR padP 19 2 16 frag_mv19 rfl (revApp z []) y3 y32 y316
  rw [Found.Owf125.rev_rev] at y416
  have y44 : y4 4 = tr (pow2 z.length * 1) := (y4O 4 rfl rfl).trans y34
  -- PUSH 16 false
  have R5 := push_run 24 16 false y4 rfl
  let y5 := upd y4 16 (false :: y4 16)
  have y516 : y5 16 = false :: z := by
    show upd y4 16 (false :: y4 16) 16 = _
    rw [upd_same, y416]
  have y54 : y5 4 = tr (pow2 z.length * 1) := (upd_other y4 16 4 _ rfl).trans y44
  -- MOVE 4 16
  have mv := frag_move_run padP 25 4 16 frag_mv25 rfl (y5 4) (y5 16) y5 rfl rfl
  let n6 := 3 * (y5 4).length + 1
  let y6 := (run padP n6 (Cfg.mk 25 y5)).regs
  have R6 : Runs padP n6 25 y5 30 y6 := And.intro mv.1 (fun _ => rfl)
  have y616 : y6 16 = tr (pow2 z.length * 1) ++ false :: z := by
    show (run padP n6 (Cfg.mk 25 y5)).regs 16 = _
    rw [mv.2.2.1, y54, y516, revApp_tr]
  have R := runs_seq padP _ _ 0 24 30 (inpR z) y4 y6
    (runs_seq padP _ _ 0 19 24 (inpR z) y3 y4
      (runs_seq padP _ _ 0 8 19 (inpR z) y2 y3 (runs_seq padP _ _ 0 7 8 (inpR z) y1 y2 R1 R2) R3) R4)
    (runs_seq padP _ _ 24 25 30 y4 y5 y6 R5 R6)
  have y33 : y3 3 = [] := iter_c 3 (fo 4 5) (fun y => fo_other 4 5 rfl rfl y 3 rfl rfl) (tr z.length) y2 y23
  have clean : forall i, Nat.beq i 16 = false -> y6 i = [] := by
    intro i h16
    cases h4 : Nat.beq i 4 with
    | true => rw [Found.Pnp2.beq_eq i 4 h4]; exact mv.2.1
    | false =>
      have e6 : y6 i = y4 i := (mv.2.2.2 i h4 h16).trans (upd_other y4 16 i _ h16)
      rw [e6]
      cases h2 : Nat.beq i 2 with
      | true => rw [Found.Pnp2.beq_eq i 2 h2]; exact y42
      | false =>
        rw [y4O i h2 h16]
        cases h3 : Nat.beq i 3 with
        | true => rw [Found.Pnp2.beq_eq i 3 h3]; exact y33
        | false =>
          cases h5 : Nat.beq i 5 with
          | true => rw [Found.Pnp2.beq_eq i 5 h5]; exact y35
          | false =>
            show iter 3 (fo 4 5) (tr z.length) y2 i = []
            rw [y3O i h3 h4 h5, show y2 i = y1 i from upd_other y1 4 i _ h4]
            cases h13 : Nat.beq i 13 with
            | true => rw [Found.Pnp2.beq_eq i 13 h13]; exact y113
            | false => rw [y1O i h13 h2 h3]; exact q i h13
  refine Exists.intro _ (Exists.intro y6 (And.intro ?_ (And.intro R (And.intro y616 clean))))
  have hS := Found.Pnp275.dbl_steps 3 4 5 rfl rfl rfl rfl (tr z.length) y2 1 y24 y25
  rw [tr_len] at hS
  have hl : (revApp z []).length = z.length := Found.Owf147.len_revApp_nil z
  show (4 * z.length + 1) + 1 + steps 3 (nbo 4 5) (fo 4 5) (tr z.length) y2 + (3 * (revApp z []).length + 1) +
      (1 + (3 * (y5 4).length + 1)) <= _
  rw [hl, y54, tr_len, <- Nat.add_assoc]
  exact e_pad z.length (pow2 z.length) _ hS

section
variable (Fs : List (List Ins)) (cf : PE)

def PX : List Ins :=
  padP.map (shift 0) ++ ((move 16 2).map (shift 30) ++ ((move 2 13).map (shift 35) ++ (SP Fs cf).map (shift 40)))

theorem sub_px : Sub (PX Fs cf) 0
    (padP.map (shift 0) ++ ((move 16 2).map (shift 30) ++ ((move 2 13).map (shift 35) ++ (SP Fs cf).map (shift 40)))) := by
  intro i ins h
  rw [Nat.zero_add]
  exact h

theorem frag_pad : Frag (PX Fs cf) 0 padP := sub_frag _ _ _ (sub_app_l _ _ _ _ (sub_px Fs cf))

theorem frag_m1 : Frag (PX Fs cf) 30 (move 16 2) := by
  have a : Sub (PX Fs cf) 30 ((move 16 2).map (shift 30) ++ ((move 2 13).map (shift 35) ++ (SP Fs cf).map (shift 40))) :=
    sub_app_r _ _ _ _ (sub_px Fs cf)
  exact sub_frag _ _ _ (sub_app_l _ _ _ _ a)

theorem frag_m2 : Frag (PX Fs cf) 35 (move 2 13) := by
  have a : Sub (PX Fs cf) 35 ((move 2 13).map (shift 35) ++ (SP Fs cf).map (shift 40)) :=
    sub_app_r _ _ _ _ (sub_app_r _ _ _ _ (sub_px Fs cf))
  exact sub_frag _ _ _ (sub_app_l _ _ _ _ a)

theorem frag_sp : Frag (PX Fs cf) 40 (SP Fs cf) := by
  have a : Sub (PX Fs cf) 40 ((SP Fs cf).map (shift 40)) :=
    sub_app_r _ _ _ _ (sub_app_r _ _ _ _ (sub_app_r _ _ _ _ (sub_px Fs cf)))
  exact sub_frag _ _ _ a

theorem px_len : (PX Fs cf).length = 40 + (SP Fs cf).length := by
  show (padP.map (shift 0) ++ ((move 16 2).map (shift 30) ++ ((move 2 13).map (shift 35) ++ (SP Fs cf).map (shift 40)))).length = _
  rw [len_app, len_app, len_app, map_len, map_len, map_len, map_len]
  show 30 + (5 + (5 + (SP Fs cf).length)) = _
  rw [<- Nat.add_assoc, <- Nat.add_assoc]

/-- The prefix: from z to the padded input in register 13, all other registers empty. -/
theorem px_start (z : List Bool) : Exists fun N => Exists fun y : Nat -> List Bool =>
    N <= 13 * pow2 z.length + 11 * z.length + 6 + (3 * (padE z).length + 1) + (3 * (padE z).length + 1) /\
    Runs (PX Fs cf) N 0 (inpR z) 40 y /\ (forall i, y i = inpR (padE z) i) := by
  have ⟨N, y, hN, R, y16, yc⟩ := pad_full z
  have ⟨N', hN', hin, he⟩ := exit_inside padP N (Cfg.mk 0 (inpR z))
  have R' : Runs padP N' 0 (inpR z) padP.length y := by
    show (run padP N' (Cfg.mk 0 (inpR z))).pc = _ /\ forall i, (run padP N' (Cfg.mk 0 (inpR z))).regs i = y i
    rw [he]
    exact R
  have R1 : Runs (PX Fs cf) N' 0 (inpR z) 30 y := frag_runs (PX Fs cf) 0 padP (frag_pad Fs cf) N' _ y R' hin
  rw [Nat.mul_one] at y16
  have ⟨y7, R2, y72, y716, y7O⟩ := Found.Owf148.mvR (PX Fs cf) 30 16 2 (frag_m1 Fs cf) rfl (padE z) y y16 (yc 2 rfl)
  have y713 : y7 13 = [] := (y7O 13 rfl rfl).trans (yc 13 rfl)
  have ⟨y8, R3, y813, y82, y8O⟩ := Found.Owf148.mvR (PX Fs cf) 35 2 13 (frag_m2 Fs cf) rfl _ y7 y72 y713
  rw [Found.Owf125.rev_rev] at y813
  have tot := runs_seq (PX Fs cf) _ _ 0 35 40 _ _ _ (runs_seq (PX Fs cf) _ _ 0 30 35 _ _ _ R1 R2) R3
  rw [Found.Owf147.len_revApp_nil] at tot
  refine Exists.intro _ (Exists.intro y8 (And.intro ?_ (And.intro tot ?_)))
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans hN' hN) _) _
  · intro i
    cases h13 : Nat.beq i 13 with
    | true => rw [Found.Pnp2.beq_eq i 13 h13, Found.Pnp59.inpR_13]; exact y813
    | false =>
      rw [Found.Owf137.inp_other _ i h13]
      cases h2 : Nat.beq i 2 with
      | true => rw [Found.Pnp2.beq_eq i 2 h2]; exact y82
      | false =>
        rw [y8O i h2 h13]
        cases h16 : Nat.beq i 16 with
        | true => rw [Found.Pnp2.beq_eq i 16 h16]; exact y716
        | false => rw [y7O i h16 h2]; exact yc i h16

/-- The step bound, exponential in n = |z|: the padded length is 2^n + n + 1. -/
def pxN (n : Nat) : Nat :=
  (13 * pow2 n + 11 * n + 6 + (3 * (pow2 n + (n + 1)) + 1) + (3 * (pow2 n + (n + 1)) + 1)) +
    (14 * (pow2 n + (n + 1)) + 5 + bndN Fs.length cf (pow2 n + (n + 1)) (pow2 n + (n + 1)))

theorem px_res (z r : List Bool) (hF : frun Fs (pe cf (padE z).length) (padE z) = some r) (t : Nat)
    (ht : pxN Fs cf z.length <= t) : resRM (PX Fs cf) t z = some r := by
  have hs := sp_res Fs cf (padE z) r hF _ (Nat.le_refl _)
  have ⟨N1, y, hN1, hr, hin, hy⟩ := res_runs (SP Fs cf) _ _ r hs
  have fr := frag_runs (PX Fs cf) 40 (SP Fs cf) (frag_sp Fs cf) N1 _ y hr hin
  have ⟨N0, y8, hN0, R0, h8⟩ := px_start Fs cf z
  have fr' : Runs (PX Fs cf) N1 40 y8 (40 + (SP Fs cf).length) y := runs_eqv (PX Fs cf) N1 40 _ _ y8 y fr h8
  have tot := runs_seq (PX Fs cf) N0 N1 0 40 _ _ y8 y R0 fr'
  rw [<- px_len] at tot
  rw [padE_len] at hN0 hN1
  rw [res_of_runs (PX Fs cf) _ t z y tot (Nat.le_trans (Nat.add_le_add hN0 hN1) ht), hy]

end

/-- LX is decided by one register program within pxN |x| steps. -/
theorem lx_dec : Exists fun Fs : List (List Ins) => Exists fun cf : PE =>
    Found.Pnp280.DecT (PX Fs cf) (pxN Fs cf) Found.Pnp281.LX :=
  match Found.Pnp279.cf_dgG Found.Owf308.lead Found.Pnp281.Xp (Found.Owf308.cf_lead _) Found.Pnp281.cf_Xp with
  | Exists.intro Fs (Exists.intro cf hF) => Exists.intro Fs (Exists.intro cf (fun x => by
    have hr := px_res Fs cf x _ (hF (padE x) _ (And.intro True.intro rfl)) (pxN Fs cf x.length) (Nat.le_refl _)
    have ⟨N, y, hN, R, hin, hy⟩ := res_runs (PX Fs cf) _ _ _ hr
    refine Exists.intro N (Exists.intro y (And.intro hN (And.intro R (And.intro hin ?_))))
    rw [hy]
    rfl))

end Found.Pnp283

#print axioms Found.Pnp283.iter_c
#print axioms Found.Pnp283.pad_full
#print axioms Found.Pnp283.sub_px
#print axioms Found.Pnp283.frag_pad
#print axioms Found.Pnp283.frag_m1
#print axioms Found.Pnp283.frag_m2
#print axioms Found.Pnp283.frag_sp
#print axioms Found.Pnp283.px_len
#print axioms Found.Pnp283.px_start
#print axioms Found.Pnp283.px_res
#print axioms Found.Pnp283.lx_dec
