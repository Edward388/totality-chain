/-
  T330 piece 2902. found/Pnp2902 -- cell 3, step C2c-5: k split passes in a loop, and the starting table.
  LenM l M: every mask of M has length l; AllLen l bs for every block. Masks of length l + 1 are non-empty, and a split
  pass with reversal keeps the masks of length l (all_pass). splLP pops one token of the counter register 11 and runs the
  table pass tP (Pnp2900-2901), until 11 is empty. spl_loop: with a counter of length j and masks of length j + e the loop
  ends with the table tblM (ps j bs) R on register 9 (ps of Pnp2899). start_tbl: from the one block of masks mk 0 k of the
  AND list L (Pnp2897), k passes leave a table whose block lengths are the leaves of the starting table insL L k of
  lib/acc/AccZetaTree, the input of the zeta passes (Pnp2894).
    * LenM, AllLen, ne_len, len_hd0, len_hd1, len_rev, all_pass, all_ne, splLP, fT, splLT, spl_loop, len_mk, len_mksM,
      start_tbl.
  CIC dependence: none.
-/
import found.Pnp2901
namespace Found.Pnp2902
set_option autoImplicit false
open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp21 (Frag)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_popE)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2887 (revAppL)
open LibAccZetaTree (insL)
open LibAccLayerC (varsFrom)
open Found.Pnp2874 (flat)
open Found.Pnp2897 (hd0 hd1 msp lensB mk mks flat_insM)
open Found.Pnp2898 (NE)
open Found.Pnp2899 (rvB ps tblM lensB_ps)
open Found.Pnp2900 (tP AllNE)
open Found.Pnp2901 (tpT tp_run)
open Found.Pnp2892 (succ_add')

def LenM (l : Nat) : List (List Bool) -> Prop
  | [] => True
  | q :: M => q.length = l /\ LenM l M

def AllLen (l : Nat) : List (List (List Bool)) -> Prop
  | [] => True
  | M :: bs => LenM l M /\ AllLen l bs

theorem ne_len (l : Nat) : forall (M : List (List Bool)), LenM (l + 1) M -> NE M
  | [], _ => True.intro
  | [] :: _, h => Nat.noConfusion h.1
  | (_ :: _) :: M, h => ne_len l M h.2

theorem len_hd0 (l : Nat) : forall (M : List (List Bool)), LenM (l + 1) M -> LenM l (hd0 M)
  | [], _ => True.intro
  | [] :: _, h => Nat.noConfusion h.1
  | (false :: _) :: M, h => And.intro (Nat.succ.inj h.1) (len_hd0 l M h.2)
  | (true :: _) :: M, h => len_hd0 l M h.2

theorem len_hd1 (l : Nat) : forall (M : List (List Bool)), LenM (l + 1) M -> LenM l (hd1 M)
  | [], _ => True.intro
  | [] :: _, h => Nat.noConfusion h.1
  | (false :: _) :: M, h => len_hd1 l M h.2
  | (true :: _) :: M, h => And.intro (Nat.succ.inj h.1) (len_hd1 l M h.2)

theorem len_rev (l : Nat) : forall (M A : List (List Bool)), LenM l M -> LenM l A -> LenM l (revAppL M A)
  | [], _, _, ha => ha
  | _ :: M, _, h, ha => len_rev l M _ h.2 (And.intro h.1 ha)

/-- **A split pass with reversal keeps the masks of equal length, one shorter.** -/
theorem all_pass (l : Nat) : forall (bs : List (List (List Bool))), AllLen (l + 1) bs -> AllLen l (rvB (msp bs))
  | [], _ => True.intro
  | M :: bs, h => And.intro (len_rev l (hd0 M) [] (len_hd0 l M h.1) True.intro)
      (And.intro (len_rev l (hd1 M) [] (len_hd1 l M h.1) True.intro) (all_pass l bs h.2))

theorem all_ne (l : Nat) : forall (bs : List (List (List Bool))), AllLen (l + 1) bs -> AllNE bs
  | [], _ => True.intro
  | M :: bs, h => And.intro (ne_len l M h.1) (all_ne l bs h.2)

def splLP : List Ins := [.pop 11 119 1 1] ++ (shiftL 1 tP ++ [.jmp 0])

theorem fT : Frag splLP 1 tP := (fragAt_skip [.pop 11 119 1 1] _ 0 1 tP (fragAt_head 1 tP _) : FragAt splLP 1 1 _)

def splLT : Nat -> List (List (List Bool)) -> Nat
  | 0, _ => 1
  | j + 1, bs => 1 + tpT bs + 1 + splLT j (rvB (msp bs))

/-- **k split passes in a loop.** -/
theorem spl_loop (e : Nat) : forall (j : Nat) (bs : List (List (List Bool))) (R c : List Bool) (x : Nat -> List Bool),
    c.length = j -> AllLen (j + e) bs -> x 11 = c -> x 9 = tblM bs R -> x 0 = [] -> x 1 = [] -> x 2 = [] ->
    Exists fun y : Nat -> List Bool => RunsI splLP (splLT j bs) 0 x 119 y /\ y 9 = tblM (ps j bs) R /\
      y 11 = [] /\ y 0 = [] /\ y 1 = [] /\ y 2 = [] /\ y 10 = x 10 /\ (forall i, 11 < i -> y i = x i)
  | 0, bs, R, [], x, _, _, h11, h9, h0, h1, h2 =>
    ⟨x, run1I_popE splLP 0 11 119 1 1 rfl x h11, h9, h11, h0, h1, h2, rfl, fun _ _ => rfl⟩
  | 0, _, _, _ :: _, _, hc, _, _, _, _, _, _ => nomatch hc
  | _ + 1, _, _, [], _, hc, _, _, _, _, _, _ => nomatch hc
  | j + 1, bs, R, t :: c, x, hc, hl, h11, h9, h0, h1, h2 => by
    have q1 : RunsI splLP 1 0 x 1 (upd x 11 c) := by
      cases t with
      | false => exact run1I_pop0 splLP 0 11 119 1 1 rfl x c h11
      | true => exact run1I_pop1 splLP 0 11 119 1 1 rfl x c h11
    have o1 : forall i, Nat.beq i 11 = false -> upd x 11 c i = x i := fun i hi => upd_other x 11 i c hi
    have e1 : (j + 1) + e = (j + e) + 1 := succ_add' j e
    rw [e1] at hl
    have ⟨y1, r1, a9, a10, a0, a1, a2, ao⟩ := tp_run bs R (upd x 11 c) (all_ne (j + e) bs hl) ((o1 9 rfl).trans h9)
      ((o1 0 rfl).trans h0) ((o1 1 rfl).trans h1) ((o1 2 rfl).trans h2)
    have q2 : RunsI splLP (tpT bs) 1 (upd x 11 c) 118 y1 := runsI_fragI splLP 1 tP fT _ 0 117 _ y1 r1
    have q3 := run1I_jmp splLP 118 0 rfl y1
    have y11 : y1 11 = c := (ao 11 (Nat.lt_succ_self 10)).trans (upd_same x 11 c)
    have ⟨y, r, b9, b11, b0, b1, b2, b10, bo⟩ := spl_loop e j (rvB (msp bs)) R c y1 (Nat.succ.inj hc)
      (all_pass (j + e) bs hl) y11 a9 a0 a1 a2
    have all := runsI_seq _ _ _ 0 0 119 x y1 y (runsI_seq _ _ _ 0 118 0 x y1 y1 (runsI_seq _ _ _ 0 1 118 x _ y1 q1 q2) q3) r
    refine ⟨y, all, b9, b11, b0, b1, b2, ?_, fun i hi => ?_⟩
    · rw [b10, a10]; exact o1 10 rfl
    · have hi10 : 10 < i := Nat.lt_trans (Nat.lt_succ_self 10) hi
      have hb : Nat.beq i 11 = false := Found.Pnp2884.beq_lt i 11 hi
      exact (bo i hi).trans ((ao i hi10).trans (o1 i hb))

theorem len_vars (m : Nat -> Bool) : forall (i k : Nat), (varsFrom m i k).length = k
  | _, 0 => rfl
  | i, k + 1 => congrArg (fun t => t + 1) (len_vars m (i + 1) k)

theorem len_mksM (i k : Nat) : forall (L : List (List Nat)), LenM k (mks i k L)
  | [] => True.intro
  | _ :: L => And.intro (len_vars _ i k) (len_mksM i k L)

/-- **The starting table: k passes from the masks of the AND list.** -/
theorem start_tbl (k : Nat) (L : List (List Nat)) (R c : List Bool) (x : Nat -> List Bool) (hc : c.length = k)
    (h11 : x 11 = c) (h9 : x 9 = tblM [mks 0 k L] R) (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) :
    Exists fun y : Nat -> List Bool => Exists fun bs : List (List (List Bool)) =>
      RunsI splLP (splLT k [mks 0 k L]) 0 x 119 y /\ y 9 = tblM bs R /\ lensB bs = flat (insL L k) /\
      y 11 = [] /\ y 0 = [] /\ y 1 = [] /\ y 2 = [] /\ y 10 = x 10 /\ (forall i, 11 < i -> y i = x i) := by
  have hl : AllLen (k + 0) [mks 0 k L] := And.intro (len_mksM 0 k L) True.intro
  have ⟨y, r, b9, b11, b0, b1, b2, b10, bo⟩ := spl_loop 0 k [mks 0 k L] R c x hc hl h11 h9 h0 h1 h2
  refine ⟨y, ps k [mks 0 k L], r, b9, ?_, b11, b0, b1, b2, b10, bo⟩
  rw [lensB_ps, flat_insM]

end Found.Pnp2902

#print axioms Found.Pnp2902.ne_len
#print axioms Found.Pnp2902.len_hd0
#print axioms Found.Pnp2902.len_hd1
#print axioms Found.Pnp2902.len_rev
#print axioms Found.Pnp2902.all_pass
#print axioms Found.Pnp2902.all_ne
#print axioms Found.Pnp2902.fT
#print axioms Found.Pnp2902.spl_loop
#print axioms Found.Pnp2902.len_vars
#print axioms Found.Pnp2902.len_mksM
#print axioms Found.Pnp2902.start_tbl
