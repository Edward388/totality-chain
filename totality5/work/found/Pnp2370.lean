/-
  T330 piece 2370. found/Pnp2370 -- the body of the replay verifier (cell 3, step (S0')).

  coreP (864 instructions): the output pass outP (Pnp2369), the pass counter cntP (Pnp2368), the loop over all
  registers allP (Pnp2365), and on success two moves 38 -> 33 -> 16 that put the saved end stack of register 16 into
  the output register 16; every reject jump goes to a push of 0 on register 16. vOut p x t: the pass of every register 0, ..., |encP p| and the output pass accept, and the
  replayed answer recOut (Pnp2302) is true. core_run: from the invariant at index 0 with 16, 37, 38 empty, the run
  ends at the end of coreP with outBit of register 16 equal to vOut, within coreB steps (linear in |t| and |x| for a
  fixed program code).
    * vOut, coreP, coreB, inv_k, bnd_core1, bnd_core2, core_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2369
import lib.Semi

namespace Found.Pnp2370

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp238 (encP)
open Found.Pnp2302 (fin recOut)
open Found.Pnp2338 (rcode)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2345 (jmp_after)
open Found.Pnp2346 (memN)
open Found.Pnp2347 (frag_pre runs_N mvall_after)
open Found.Pnp2352 (WF rev_rev)
open Found.Pnp2353 (Inv regs out_of len_rev)
open Found.Pnp2360 (app_nil2)
open Found.Pnp2365 (okR allOk allP iterB AllR all_run)
open Found.Pnp2368 (cntP cnt_run)
open Found.Pnp2369 (outP outB OutR out_run)

def vOut (p : List Ins) (x : List Bool) (t : List (Option Bool)) : Bool :=
  (okR p x t 16 && allOk p x t 0 ((encP p).length + 1)) && recOut p x t

def coreP : List Ins :=
  outP 430 863 ++ (cntP.map (shift 430) ++ ((allP 406 417).map (shift 446) ++ ((mvallP 38 33).map (shift 852) ++
    ((mvallP 33 16).map (shift 857) ++ [.jmp 864, .push 16 false]))))

def coreB (p : List Ins) (t : List (Option Bool)) (X : Nat) : Nat :=
  outB p t X + (10 * (encP p).length + 4) + (((encP p).length + 1) * iterB p t X (0 + ((encP p).length + 1)) + 1) +
    (6 * (X + t.length) + 2) + 1

theorem inv_k (p : List Ins) (pc r : Nat) (w s : List Bool) (x y : Nat -> List Bool) (hI : Inv p pc w s r x)
    (hk : forall i, Nat.beq i 37 = false -> y i = x i) : Inv p pc w s r y :=
  Found.Pnp2353.Inv.mk ((hk 20 rfl).trans hI.h20) ((hk 21 rfl).trans hI.h21) ((hk 22 rfl).trans hI.h22)
    ((hk 23 rfl).trans hI.h23) ((hk 24 rfl).trans hI.h24) ((hk 25 rfl).trans hI.h25) ((hk 26 rfl).trans hI.h26)
    ((hk 27 rfl).trans hI.h27) ((hk 28 rfl).trans hI.h28) ((hk 29 rfl).trans hI.h29) ((hk 30 rfl).trans hI.h30)
    ((hk 31 rfl).trans hI.h31) ((hk 32 rfl).trans hI.h32) ((hk 33 rfl).trans hI.h33) ((hk 34 rfl).trans hI.h34)

theorem bnd_core1 (A B C D N1 N2 N3 : Nat) (h1 : N1 <= A) (h2 : N2 <= B) (h3 : N3 <= C) :
    N1 + N2 + N3 + 1 <= A + B + C + D + 1 :=
  Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add (Nat.add_le_add h1 h2) h3) (Nat.le_add_right _ D)) 1

theorem bnd_core2 (A B C X T N1 N2 N3 S : Nat) (h1 : N1 <= A) (h2 : N2 <= B) (h3 : N3 <= C) (h4 : S <= X + T) :
    N1 + N2 + N3 + (3 * S + 1) + (3 * (S + 0) + 1) + 1 <= A + B + C + (6 * (X + T) + 2) + 1 := by
  have e : A + B + C + (6 * (X + T) + 2) + 1 = A + B + C + (3 * (X + T) + 1) + (3 * ((X + T) + 0) + 1) + 1 := by lib_nat
  rw [e]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h4) 1)) (Nat.add_le_add_right (Nat.mul_le_mul_left 3
    (Nat.add_le_add_right h4 0)) 1)) 1


set_option maxRecDepth 10000 in
theorem core_run (prog : List Ins) (o : Nat) (hf : Frag prog o coreP) (p : List Ins) (hw : WF p)
    (t : List (Option Bool)) (x : Nat -> List Bool) (hI : Inv p 0 [] [] 0 x) (h36 : x 36 = rcode t) (h37 : x 37 = [])
    (h38 : x 38 = []) (h16 : x 16 = []) :
    Exists fun N => Exists fun y => N <= coreB p t (x 35).length /\ Runs prog N o x (o + 864) y /\
      Found.Owf4.outBit (y 16) = vOut p (x 35) t := by
  have hfo : Frag prog o (outP 430 863) := frag_pre prog o _ _ hf
  have hfc : Frag prog (o + 430) cntP := frag_mid prog o (outP 430 863) cntP _ hf
  have hfa : Frag prog (o + 446) (allP 406 417) :=
    frag_mid prog o (outP 430 863 ++ cntP.map (shift 430)) (allP 406 417) _ hf
  have hm1 : Frag prog (o + 852) (mvallP 38 33) :=
    frag_mid prog o (outP 430 863 ++ (cntP.map (shift 430) ++ (allP 406 417).map (shift 446))) (mvallP 38 33) _ hf
  have hm2 : Frag prog (o + 857) (mvallP 33 16) :=
    frag_mid prog o (outP 430 863 ++ (cntP.map (shift 430) ++ ((allP 406 417).map (shift 446) ++
      (mvallP 38 33).map (shift 852)))) (mvallP 33 16) _ hf
  cases out_run prog o 430 863 hfo p hw t x hI h36 h38 with
  | intro N1 hN1 =>
  cases hN1 with
  | intro y1 hy1 =>
  cases h16v : okR p (x 35) t 16 with
  | false =>
    have q := hy1.2
    rw [h16v] at q
    have s1 := Found.Pnp2345.push_after prog _ o x _ _ q 16 false (hf 863 _ rfl)
    have hv : vOut p (x 35) t = false := by
      show ((okR p (x 35) t 16 && allOk p (x 35) t 0 ((encP p).length + 1)) && recOut p (x 35) t) = false
      rw [h16v]
      rfl
    rw [hv]
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s1 ?_)))
    · exact Nat.le_trans (Nat.add_le_add_right hy1.1 1) (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) 1)
    · rw [upd_same]
      rfl
  | true =>
    have q := hy1.2
    rw [h16v] at q
    have I1 := q.2.1
    have K1 := q.2.2.2
    have y137 : y1 37 = [] := (K1 37 rfl rfl).trans h37
    cases cnt_run prog (o + 430) hfc y1 I1.h33 I1.h34 y137 with
    | intro y2 hy2 =>
    have s2 := runs_seq _ _ _ _ _ _ _ _ _ q.1 hy2.1
    rw [I1.h20] at s2
    have y237 := hy2.2.1
    rw [I1.h20] at y237
    have I2 : Inv p 0 [] [] 0 y2 := inv_k p 0 0 [] [] y1 y2 I1 hy2.2.2
    have y236 : y2 36 = rcode t := (hy2.2.2 36 rfl).trans ((K1 36 rfl rfl).trans h36)
    have y235 : y2 35 = x 35 := (hy2.2.2 35 rfl).trans (K1 35 rfl rfl)
    cases all_run prog (o + 446) 406 417 hfa p hw t ((encP p).length + 1) 0 y2 I2 y236 y237 with
    | intro N3 hN3 =>
    cases hN3 with
    | intro y3 hy3 =>
    have b3 := hy3.1
    rw [y235] at b3
    have q3 := hy3.2
    rw [y235] at q3
    have hst := (Found.Pnp2366.okR_true p (x 35) t 16 h16v).1
    have hfl : (fin p 16 0 (Found.Pnp59.inpR (x 35) 16) t).length <= (x 35).length + t.length :=
      Nat.le_trans (Found.Pnp2364.fin_len p 16 t 0 _ _ _ (Found.Pnp2366.stkO_stk p 16 t 0 _ hst))
        (Nat.add_le_add_right (Found.Pnp2365.inp_len (x 35) 16) _)
    cases ha : allOk p (x 35) t 0 ((encP p).length + 1) with
    | false =>
      rw [ha] at q3
      have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2 q3
      have s4 := Found.Pnp2345.push_after prog _ o x _ _ s3 16 false (hf 863 _ rfl)
      have hv : vOut p (x 35) t = false := by
        show ((okR p (x 35) t 16 && allOk p (x 35) t 0 ((encP p).length + 1)) && recOut p (x 35) t) = false
        rw [h16v, ha]
        rfl
      rw [hv]
      refine Exists.intro _ (Exists.intro _ (And.intro (bnd_core1 _ _ _ _ _ _ _ hy1.1 (Nat.le_refl _) b3) (And.intro s4 ?_)))
      rw [upd_same]
      rfl
    | true =>
      rw [ha] at q3
      have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2 q3.1
      have y338 : y3 38 = fin p 16 0 (Found.Pnp59.inpR (x 35) 16) t :=
        (q3.2.2.2 38 rfl rfl).trans ((hy2.2.2 38 rfl).trans q.2.2.1)
      have y316 : y3 16 = [] := (q3.2.2.2 16 rfl rfl).trans ((hy2.2.2 16 rfl).trans ((K1 16 rfl rfl).trans h16))
      have s4 := mvall_after prog _ o x _ _ s3 38 33 hm1 rfl
      rw [y338, q3.2.1.h33] at s4
      have z16 : upd (upd y3 38 []) 33 (revApp (fin p 16 0 (Found.Pnp59.inpR (x 35) 16) t) []) 16 = [] := by
        rw [upd_other _ 33 16 _ rfl, upd_other _ 38 16 _ rfl, y316]
      have z33 : upd (upd y3 38 []) 33 (revApp (fin p 16 0 (Found.Pnp59.inpR (x 35) 16) t) []) 33 =
          revApp (fin p 16 0 (Found.Pnp59.inpR (x 35) 16) t) [] := upd_same _ _ _
      generalize upd (upd y3 38 []) 33 (revApp (fin p 16 0 (Found.Pnp59.inpR (x 35) 16) t) []) = z1 at s4 z16 z33
      have s5 := mvall_after prog _ o x _ _ s4 33 16 hm2 rfl
      rw [z33, z16, len_rev] at s5
      have s6 := jmp_after prog _ o x _ _ s5 (o + 864) (hf 862 _ rfl)
      have hv : vOut p (x 35) t = recOut p (x 35) t := by
        show ((okR p (x 35) t 16 && allOk p (x 35) t 0 ((encP p).length + 1)) && recOut p (x 35) t) = _
        rw [h16v, ha]
        rfl
      rw [hv]
      refine Exists.intro _ (Exists.intro _ (And.intro (bnd_core2 _ _ _ (x 35).length t.length _ _ _ _ hy1.1
        (Nat.le_refl _) b3 hfl) (And.intro s6 ?_)))
      rw [upd_same, rev_rev, app_nil2]
      rfl

end Found.Pnp2370
#print axioms Found.Pnp2370.vOut
#print axioms Found.Pnp2370.coreP
#print axioms Found.Pnp2370.coreB
#print axioms Found.Pnp2370.inv_k
#print axioms Found.Pnp2370.bnd_core1
#print axioms Found.Pnp2370.bnd_core2
#print axioms Found.Pnp2370.core_run
