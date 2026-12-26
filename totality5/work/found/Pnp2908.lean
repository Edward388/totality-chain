/-
  T330 piece 2908. found/Pnp2908 -- cell 3, step C2c-7b: one program from the AND terms to the zeta table.
  zP joins three programs: the split passes (splLP, Pnp2902) at 0, the conversion (cvP, Pnp2906) at 122 and the zeta
  rounds (loopP, Pnp2894) at 187, with small loops between them (Pnp2907): register 13 gives the width template to
  register 3, register 3 is emptied, register 12 gives the round counter to register 11. Registers that a program never
  names are kept (runsI_keep), so no extra frame lemmas are needed. zeta_all: from the mask table of the AND terms L on
  register 9, zP stops at 374 with the zeta table on register 9 (one block of w + 1 bit words), whose values are flat (zeta (insL L k)), provided every
  leaf count of insL L k is at most B0 and B0 * 2^k < 2^(w+1).
    * len_repT, app_nil', all_ps, len_lensB, len_app', len_flat, pw2_pow, len_bs, LeN, wv_wd, leT_wds, below_of,
      beq_lt, zP, fS, fC, fL, zN, zeta_all.
  CIC dependence: none.
-/
import found.Pnp2907
import found.Pnp2906
import found.Pnp2894
import found.Pnp2896
import found.Pnp2914
namespace Found.Pnp2908
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI revApp_twice)
open Found.Pnp2869 (rep)
open Found.Pnp2903 (incN incN_val len_rep)
open Found.Pnp2907 (touchL runsI_keep clr_run fill_run)
open Found.Pnp2906 (wds cv_run cvT mapT_wds Below blk_wds)
open Found.Pnp2905 (wd)
open Found.Pnp2904 (cvP)
open Found.Pnp2902 (AllLen splLP splLT spl_loop len_mksM all_pass)
open Found.Pnp2899 (tblM ps lensB_ps rvB)
open Found.Pnp2897 (lensB mks msp flat_insM)
open Found.Pnp2894 (zeta_rm pw2_pos)
open Found.Pnp2893 (loopP pw2 loopN)
open Found.Pnp2892 (TblN LeT)
open Found.Pnp2891 (wordVal mapT mapV)
open Found.Pnp2914 (zeta_rmW WdB)
open Found.Pnp2889 (tbl)
open Found.Pnp2875 (fz subsD mapL)
open Found.Pnp2874 (flat)
open Found.Pnp2896 (subs_leaves)
open LibAccZetaTree (BT Full zeta insL full_insL nl nl_full)

theorem len_repT : forall (m : Nat), (rep m true).length = m
  | 0 => rfl
  | m + 1 => congrArg (fun t => t + 1) (len_repT m)

theorem app_nil' : forall (l : List Bool), l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (app_nil' l)

theorem all_ps (e : Nat) : forall (j : Nat) (bs : List (List (List Bool))), AllLen (j + e) bs -> AllLen e (ps j bs)
  | 0, bs, h => by
    rw [Nat.zero_add] at h
    exact h
  | j + 1, bs, h => by
    rw [Nat.add_right_comm j 1 e] at h
    exact all_ps e j (rvB (msp bs)) (all_pass (j + e) bs h)

theorem len_lensB : forall (bs : List (List (List Bool))), (lensB bs).length = bs.length
  | [] => rfl
  | _ :: bs => congrArg (fun t => t + 1) (len_lensB bs)

theorem len_app' : forall (a b : List Nat), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add b.length).symm
  | x :: a, b => by
    show (a ++ b).length + 1 = (a.length + 1) + b.length
    rw [len_app' a b, Nat.add_right_comm]

theorem len_flat : forall (t : BT), (flat t).length = nl t
  | .leaf _ => rfl
  | .node a b => by
    show (flat a ++ flat b).length = nl a + nl b
    rw [len_app', len_flat a, len_flat b]

theorem pw2_pow : forall (k : Nat), pw2 k = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show pw2 k + pw2 k = 2 ^ (k + 1)
    rw [Nat.pow_succ, Nat.mul_two, pw2_pow k]

theorem hlen (k : Nat) (L : List (List Nat)) : lensB (ps k [mks 0 k L]) = flat (insL L k) := by
  rw [lensB_ps, flat_insM]

theorem len_bs (k : Nat) (L : List (List Nat)) : (ps k [mks 0 k L]).length = pw2 k := by
  rw [← len_lensB, hlen, len_flat, nl_full k _ (full_insL k L), pw2_pow]

/-- every entry is at most B0. -/
def LeN (B0 : Nat) : List Nat -> Prop
  | [] => True
  | a :: as => a <= B0 /\ LeN B0 as

theorem wv_wd (W n : Nat) : wordVal (wd W n) = n := by
  show Found.Pnp2873.val (revApp (revApp (incN n (rep W false)) []) []) = n
  rw [revApp_twice, incN_val]

theorem leT_wds (W B0 : Nat) : forall (bs : List (List (List Bool))), LeN B0 (lensB bs) -> LeT B0 (wds W bs)
  | [], _ => True.intro
  | B :: bs, h => And.intro (And.intro ((wv_wd W B.length).symm ▸ h.1) True.intro) (leT_wds W B0 bs h.2)

theorem below_of (b B0 : Nat) (hb : B0 < b) : forall (bs : List (List (List Bool))), LeN B0 (lensB bs) -> Below b bs
  | [], _ => True.intro
  | _ :: bs, h => And.intro (Nat.lt_of_le_of_lt h.1 hb) (below_of b B0 hb bs h.2)

theorem beq_lt (a i : Nat) (h : a < i) : Nat.beq i a = false := by
  cases e : Nat.beq i a with
  | false => rfl
  | true =>
    have q : i = a := Nat.eq_of_beq_eq_true e
    rw [q] at h
    exact absurd h (Nat.lt_irrefl a)

def zP : List Ins :=
  shiftL 0 splLP ++ ([.pop 13 122 120 120, .push 3 true, .jmp 119] ++ (shiftL 122 cvP ++
    ([.pop 3 184 183 183, .pop 12 187 185 185, .push 11 false, .jmp 184] ++ shiftL 187 loopP)))

theorem fS : Found.Pnp21.Frag zP 0 splLP := (fragAt_head 0 splLP _ : FragAt zP 0 0 _)
theorem fC : Found.Pnp21.Frag zP 122 cvP :=
  (fragAt_skip (shiftL 0 splLP) _ _ 122 _ (fragAt_skip [.pop 13 122 120 120, .push 3 true, .jmp 119] _ 0 122 _
    (fragAt_head 122 cvP _)) : FragAt zP 122 122 _)
set_option maxRecDepth 8000 in
theorem fL : Found.Pnp21.Frag zP 187 loopP :=
  (fragAt_skip (shiftL 0 splLP) _ _ 187 _ (fragAt_skip [.pop 13 122 120 120, .push 3 true, .jmp 119] _ _ 187 _
    (fragAt_skip (shiftL 122 cvP) _ _ 187 _ (fragAt_skip [.pop 3 184 183 183, .pop 12 187 185 185, .push 11 false,
    .jmp 184] _ 0 187 _ (fragAt_head 187 loopP _)))) : FragAt zP 187 187 _)

/-- the number of steps of zP. -/
def zN (w k : Nat) (L : List (List Nat)) : Nat :=
  splLT k [mks 0 k L] + (3 * (w + 1) + 1) + cvT (w + 1) (ps k [mks 0 k L]) + ((w + 1) + 1) + (3 * k + 1) +
    loopN k (wds (w + 1) (ps k [mks 0 k L]))

/-- **From the AND terms to the zeta table in one program.** -/
theorem zeta_all (w k B0 : Nat) (L : List (List Nat)) (c c2 : List Bool) (x : Nat -> List Bool)
    (hc : c.length = k) (hc2 : c2.length = k) (hle : LeN B0 (flat (insL L k))) (hB : B0 * pw2 k < 2 ^ (w + 1))
    (h9 : x 9 = tblM [mks 0 k L] []) (h11 : x 11 = c) (h12 : x 12 = c2) (h13 : x 13 = rep (w + 1) true)
    (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) :
    Exists fun y : Nat -> List Bool => Exists fun ws : List (List Bool) =>
      RunsI zP (zN w k L) 0 x 374 y /\ y 9 = tbl [ws] [] /\ mapV ws = flat (zeta (insL L k)) /\ WdB w ws /\
      (forall i, 13 < i -> y i = x i) := by
  -- the split passes
  have hl : AllLen (k + 0) [mks 0 k L] := And.intro (len_mksM 0 k L) True.intro
  have ⟨y1, r1, a9, a11, a0, a1, a2, a10, ao⟩ := spl_loop 0 k [mks 0 k L] [] c x hc hl h11 h9 h0 h1 h2
  have q1 : RunsI zP (splLT k [mks 0 k L]) 0 x 119 y1 := runsI_fragI zP 0 splLP fS _ 0 119 x y1 r1
  have k3 : y1 3 = [] := (runsI_keep 3 splLP rfl _ _ _ x y1 r1).trans h3
  have k4 : y1 4 = [] := (runsI_keep 4 splLP rfl _ _ _ x y1 r1).trans h4
  have k5 : y1 5 = [] := (runsI_keep 5 splLP rfl _ _ _ x y1 r1).trans h5
  have k6 : y1 6 = [] := (runsI_keep 6 splLP rfl _ _ _ x y1 r1).trans h6
  have k7 : y1 7 = [] := (runsI_keep 7 splLP rfl _ _ _ x y1 r1).trans h7
  have k8 : y1 8 = [] := (runsI_keep 8 splLP rfl _ _ _ x y1 r1).trans h8
  -- the width template onto register 3
  have ⟨y2, q2, b13, b3, bo⟩ := fill_run zP 119 13 3 true rfl rfl rfl rfl (rep (w + 1) true) y1
    ((ao 13 (Nat.le_succ 12)).trans h13)
  have b3' : y2 3 = rep (w + 1) true := by rw [b3, k3, app_nil', len_repT]
  -- the conversion
  have hl0 : AllLen 0 (ps k [mks 0 k L]) := all_ps 0 k [mks 0 k L] hl
  have ⟨y3, r3, c9, c10, c0, c1, c2', c3, c4, co⟩ := cv_run w (ps k [mks 0 k L]) [] y2 hl0
    ((bo 9 rfl rfl).trans a9) b3' ((bo 0 rfl rfl).trans a0) ((bo 1 rfl rfl).trans a1) ((bo 2 rfl rfl).trans a2)
    ((bo 4 rfl rfl).trans k4)
  have q3 : RunsI zP (cvT (w + 1) (ps k [mks 0 k L])) 122 y2 183 y3 := runsI_fragI zP 122 cvP fC _ 0 61 y2 y3 r3
  have e5 : y3 5 = [] := (runsI_keep 5 cvP rfl _ _ _ y2 y3 r3).trans ((bo 5 rfl rfl).trans k5)
  have e6 : y3 6 = [] := (runsI_keep 6 cvP rfl _ _ _ y2 y3 r3).trans ((bo 6 rfl rfl).trans k6)
  have e7 : y3 7 = [] := (runsI_keep 7 cvP rfl _ _ _ y2 y3 r3).trans ((bo 7 rfl rfl).trans k7)
  have e8 : y3 8 = [] := (runsI_keep 8 cvP rfl _ _ _ y2 y3 r3).trans ((bo 8 rfl rfl).trans k8)
  -- empty register 3
  have ⟨y4, q4, d3, dO⟩ := clr_run zP 183 3 rfl (rep (w + 1) true) y3 c3
  -- the round counter onto register 11
  have ⟨y5, q5, f12, f11, fo⟩ := fill_run zP 184 12 11 false rfl rfl rfl rfl c2 y4
    ((dO 12 rfl).trans ((co 12 (Nat.le_succ 11)).trans ((bo 12 rfl rfl).trans ((ao 12 (Nat.le_refl 12)).trans h12))))
  have g11 : y5 11 = rep k false := by
    rw [f11, dO 11 rfl, co 11 (Nat.le_refl 11), bo 11 rfl rfl, a11, app_nil', hc2]
  have g : forall i, Nat.beq i 3 = false -> Nat.beq i 11 = false -> Nat.beq i 12 = false -> y5 i = y3 i :=
    fun i i3 i11 i12 => (fo i i12 i11).trans (dO i i3)
  -- the zeta rounds
  have hbl : Below (2 ^ (w + 1)) (ps k [mks 0 k L]) := by
    have hB0 : B0 < 2 ^ (w + 1) := by
      have m : B0 * 1 <= B0 * pw2 k := Nat.mul_le_mul_left B0 (pw2_pos k)
      rw [Nat.mul_one] at m
      exact Nat.lt_of_le_of_lt m hB
    refine below_of _ B0 hB0 _ ?_
    rw [hlen]
    exact hle
  have htb : TblN w (0 + 1) (pw2 k) (wds (w + 1) (ps k [mks 0 k L])) := by
    have t := blk_wds w (ps k [mks 0 k L]) hbl
    rw [len_bs] at t
    exact t
  have hlt : LeT B0 (wds (w + 1) (ps k [mks 0 k L])) := by
    refine leT_wds (w + 1) B0 _ ?_
    rw [hlen]
    exact hle
  have hv : mapT (wds (w + 1) (ps k [mks 0 k L])) = mapL fz (subsD k (insL L k)) := by
    rw [mapT_wds, hlen, subs_leaves k _ (full_insL k L)]
  have ⟨y6, ws, r6, z9, zv, zw, zo⟩ := zeta_rmW w k B0 (insL L k) (full_insL k L) (wds (w + 1) (ps k [mks 0 k L]))
    (rep k false) y5 (len_rep k) htb hlt hB hv g11 ((g 9 rfl rfl rfl).trans c9)
    ((g 10 rfl rfl rfl).trans (c10.trans ((bo 10 rfl rfl).trans (a10.trans h10))))
    ((g 0 rfl rfl rfl).trans c0) ((g 1 rfl rfl rfl).trans c1) ((g 2 rfl rfl rfl).trans c2')
    ((fo 3 rfl rfl).trans d3) ((g 4 rfl rfl rfl).trans c4) ((g 5 rfl rfl rfl).trans e5)
    ((g 6 rfl rfl rfl).trans e6) ((g 7 rfl rfl rfl).trans e7) ((g 8 rfl rfl rfl).trans e8)
  have q6 : RunsI zP (loopN k (wds (w + 1) (ps k [mks 0 k L]))) 187 y5 374 y6 :=
    runsI_fragI zP 187 loopP fL _ 0 187 y5 y6 r6
  have all := runsI_seq _ _ _ 0 187 374 x y5 y6 (runsI_seq _ _ _ 0 184 187 x y4 y5 (runsI_seq _ _ _ 0 183 184 x y3 y4
    (runsI_seq _ _ _ 0 122 183 x y2 y3 (runsI_seq _ _ _ 0 119 122 x y1 y2 q1 q2) q3) q4) q5) q6
  rw [len_repT, hc2] at all
  refine ⟨y6, ws, all, z9, zv, zw, fun i hi => ?_⟩
  have i11 : 11 < i := Nat.lt_trans (Nat.lt_trans (Nat.le_refl 12) (Nat.le_refl 13)) hi
  have i12 : 12 < i := Nat.lt_trans (Nat.le_refl 13) hi
  have i3 : 3 < i := Nat.lt_of_le_of_lt (Nat.le.intro (k := 10) rfl) hi
  have i10 : 10 < i := Nat.lt_trans (Nat.le_refl 11) i11
  rw [zo i i11, g i (beq_lt 3 i i3) (beq_lt 11 i i11) (beq_lt 12 i i12), co i i10,
    bo i (beq_lt 13 i hi) (beq_lt 3 i i3), ao i i11]

end Found.Pnp2908

#print axioms Found.Pnp2908.len_repT
#print axioms Found.Pnp2908.app_nil'
#print axioms Found.Pnp2908.all_ps
#print axioms Found.Pnp2908.len_lensB
#print axioms Found.Pnp2908.len_app'
#print axioms Found.Pnp2908.len_flat
#print axioms Found.Pnp2908.pw2_pow
#print axioms Found.Pnp2908.hlen
#print axioms Found.Pnp2908.len_bs
#print axioms Found.Pnp2908.wv_wd
#print axioms Found.Pnp2908.leT_wds
#print axioms Found.Pnp2908.below_of
#print axioms Found.Pnp2908.beq_lt
#print axioms Found.Pnp2908.fS
#print axioms Found.Pnp2908.fC
#print axioms Found.Pnp2908.fL
#print axioms Found.Pnp2908.zeta_all
