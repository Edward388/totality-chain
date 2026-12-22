/-
  T330 piece 2365. found/Pnp2365 -- the loop over all registers (cell 3, step (S0')).

  allP xD xR (406 instructions): the head pops the counter register 37; empty means every pass is done (exit xD);
  otherwise a register pass passP (Pnp2363), CLR 31 (the end stack), push one more 1 on the register index 32 and
  jump back. okR p x t r: the pass of register r accepts (stkO, Pnp2357, gives some (|p|, sf)); allOk p x t r k: the
  passes of r, r+1, ..., r+k-1 all accept. all_run: with 37 = 1^k the loop reaches xD with the invariant at index r+k
  when allOk is true and reaches xR when it is false, within k (passB + |x| + |t| + 4) + 1 steps (iterB).
    * okR, allOk, allP, iterB, passB_mono, inp_len, inv_37, inv_next, bnd_all, bnd_rej, AllR, all_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2364
import lib.Semi

namespace Found.Pnp2365

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other selR beq_refl')
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp59 (inpR)
open Found.Pnp70 (run1_pop_cons run1_pop_nil)
open Found.Pnp238 (encP)
open Found.Pnp2338 (rcode)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2345 (push_after jmp_after)
open Found.Pnp2346 (memN)
open Found.Pnp2347 (runs_N)
open Found.Pnp2349 (clr_after frag1)
open Found.Pnp2352 (WF)
open Found.Pnp2353 (Inv Keep regs out_of)
open Found.Pnp2356 (rb)
open Found.Pnp2357 (stkO stkO_le)
open Found.Pnp2361 (beq_lt)
open Found.Pnp2363 (passP passB PassR pass_run)
open Found.Pnp2364 (fin_len)

def okR (p : List Ins) (x : List Bool) (t : List (Option Bool)) (r : Nat) : Bool :=
  match stkO p r 0 (inpR x r) t with
  | some (pf, _) => Nat.beq pf p.length
  | none => false

def allOk (p : List Ins) (x : List Bool) (t : List (Option Bool)) : Nat -> Nat -> Bool
  | _, 0 => true
  | r, k + 1 => okR p x t r && allOk p x t (r + 1) k

def allP (xD xR : Nat) : List Ins :=
  [.pop 37 xD 1 1] ++ ((passP 401 404).map (shift 1) ++ [.pop 31 403 402 402, .push 32 true, .jmp 0, .jmp xR])

def iterB (p : List Ins) (t : List (Option Bool)) (X R : Nat) : Nat := passB p R t X + X + t.length + 4

theorem passB_mono (p : List Ins) (r d : Nat) (t : List (Option Bool)) (X : Nat) :
    passB p r t X <= passB p (r + d) t X := by
  have e : passB p (r + d) t X = passB p r t X + (8 * d + t.length * (8 * d)) := by
    unfold passB rb
    lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem inp_len (x : List Bool) (r : Nat) : (inpR x r).length <= x.length := by
  show (selR (Nat.beq r 13) x []).length <= x.length
  cases Nat.beq r 13 with
  | true => exact Nat.le_refl _
  | false => exact Nat.zero_le _

theorem inv_37 (p : List Ins) (pc r : Nat) (w s v : List Bool) (x : Nat -> List Bool) (hI : Inv p pc w s r x) :
    Inv p pc w s r (upd x 37 v) :=
  Found.Pnp2353.Inv.mk ((upd_other x 37 20 v rfl).trans hI.h20) ((upd_other x 37 21 v rfl).trans hI.h21) ((upd_other x 37 22 v rfl).trans hI.h22) ((upd_other x 37 23 v rfl).trans hI.h23) ((upd_other x 37 24 v rfl).trans hI.h24) ((upd_other x 37 25 v rfl).trans hI.h25) ((upd_other x 37 26 v rfl).trans hI.h26) ((upd_other x 37 27 v rfl).trans hI.h27) ((upd_other x 37 28 v rfl).trans hI.h28) ((upd_other x 37 29 v rfl).trans hI.h29) ((upd_other x 37 30 v rfl).trans hI.h30) ((upd_other x 37 31 v rfl).trans hI.h31) ((upd_other x 37 32 v rfl).trans hI.h32) ((upd_other x 37 33 v rfl).trans hI.h33) ((upd_other x 37 34 v rfl).trans hI.h34)

theorem inv_next (p : List Ins) (r : Nat) (sf : List Bool) (y : Nat -> List Bool) (hI : Inv p 0 [] sf r y) :
    Inv p 0 [] [] (r + 1) (upd (upd y 31 []) 32 (true :: upd y 31 [] 32)) :=
  Found.Pnp2353.Inv.mk
    (by rw [upd_other _ 32 20 _ rfl, upd_other _ 31 20 _ rfl]; exact hI.h20)
    (by rw [upd_other _ 32 21 _ rfl, upd_other _ 31 21 _ rfl]; exact hI.h21)
    (by rw [upd_other _ 32 22 _ rfl, upd_other _ 31 22 _ rfl]; exact hI.h22)
    (by rw [upd_other _ 32 23 _ rfl, upd_other _ 31 23 _ rfl]; exact hI.h23)
    (by rw [upd_other _ 32 24 _ rfl, upd_other _ 31 24 _ rfl]; exact hI.h24)
    (by rw [upd_other _ 32 25 _ rfl, upd_other _ 31 25 _ rfl]; exact hI.h25)
    (by rw [upd_other _ 32 26 _ rfl, upd_other _ 31 26 _ rfl]; exact hI.h26)
    (by rw [upd_other _ 32 27 _ rfl, upd_other _ 31 27 _ rfl]; exact hI.h27)
    (by rw [upd_other _ 32 28 _ rfl, upd_other _ 31 28 _ rfl]; exact hI.h28)
    (by rw [upd_other _ 32 29 _ rfl, upd_other _ 31 29 _ rfl]; exact hI.h29)
    (by rw [upd_other _ 32 30 _ rfl, upd_other _ 31 30 _ rfl]; exact hI.h30)
    (by rw [upd_other _ 32 31 _ rfl, upd_same])
    (by rw [upd_same, upd_other _ 31 32 _ rfl, hI.h32]; rfl)
    (by rw [upd_other _ 32 33 _ rfl, upd_other _ 31 33 _ rfl]; exact hI.h33)
    (by rw [upd_other _ 32 34 _ rfl, upd_other _ 31 34 _ rfl]; exact hI.h34)

theorem bnd_all (P X T k N1 S N2 : Nat) (h1 : N1 <= P) (h2 : S <= X + T) (h3 : N2 <= k * (P + X + T + 4) + 1) :
    1 + N1 + (S + 1) + 1 + 1 + N2 <= (k + 1) * (P + X + T + 4) + 1 := by
  have e : (k + 1) * (P + X + T + 4) + 1 = 1 + P + (X + T + 1) + 1 + 1 + (k * (P + X + T + 4) + 1) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h1 1)
    (Nat.add_le_add_right h2 1)) 1) 1) h3

theorem bnd_rej (P X T k N1 : Nat) (h1 : N1 <= P) : 1 + N1 + 1 <= (k + 1) * (P + X + T + 4) + 1 := by
  have e : (k + 1) * (P + X + T + 4) + 1 = 1 + P + 1 + (X + T + 3 + k * (P + X + T + 4)) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h1 1) 1) (Nat.le_add_right _ _)

/-- The outcome of the loop over registers. -/
def AllR (prog p : List Ins) (r k : Nat) (x : Nat -> List Bool) (N o xD xR : Nat) (y : Nat -> List Bool) : Bool -> Prop
  | true => Runs prog N o x (o + xD) y /\ Inv p 0 [] [] (r + k) y /\ y 37 = [] /\
      (forall i, memN i regs = false -> Nat.beq i 37 = false -> y i = x i)
  | false => Runs prog N o x (o + xR) y


set_option maxRecDepth 8000 in
theorem all_run (prog : List Ins) (o xD xR : Nat) (hf : Frag prog o (allP xD xR)) (p : List Ins) (hw : WF p)
    (t : List (Option Bool)) : forall (k r : Nat) (x : Nat -> List Bool), Inv p 0 [] [] r x -> x 36 = rcode t ->
    x 37 = tr k -> Exists fun N => Exists fun y => N <= k * iterB p t (x 35).length (r + k) + 1 /\
      AllR prog p r k x N o xD xR y (allOk p (x 35) t r k)
  | 0, r, x, hI, _, h37 => by
    have s0 := run1_pop_nil prog o 37 (o + xD) (o + 1) (o + 1) (hf 0 _ rfl) x h37
    refine Exists.intro 1 (Exists.intro x (And.intro ?_ (And.intro s0 (And.intro hI (And.intro h37 (fun _ _ _ => rfl))))))
    rw [Nat.zero_mul]
    exact Nat.le_refl 1
  | k + 1, r, x, hI, h36, h37 => by
    have hfp : Frag prog (o + 1) (passP 401 404) := frag_mid prog o [.pop 37 xD 1 1] (passP 401 404) _ hf
    have s0 := run1_pop_cons prog o 37 (o + xD) (o + 1) (o + 1) (hf 0 _ rfl) x true (tr k) h37
    have I1 : Inv p 0 [] [] r (upd x 37 (tr k)) := inv_37 p 0 r [] [] (tr k) x hI
    have h36' : upd x 37 (tr k) 36 = rcode t := (upd_other x 37 36 _ rfl).trans h36
    cases pass_run prog (o + 1) 401 404 hfp p hw r t (upd x 37 (tr k)) I1 h36' with
    | intro N1 hN1 =>
    cases hN1 with
    | intro y1 hy1 =>
    have pb : N1 <= passB p (r + (k + 1)) t (x 35).length :=
      Nat.le_trans hy1.1 (passB_mono p r (k + 1) t (x 35).length)
    have q := hy1.2
    change PassR prog p r (upd x 37 (tr k)) N1 (o + 1) 401 404 y1 (stkO p r 0 (inpR (x 35) r) t) at q
    have rej : Runs prog N1 (o + 1) (upd x 37 (tr k)) (o + 1 + 404) y1 -> okR p (x 35) t r = false ->
        Exists fun N => Exists fun y => N <= (k + 1) * iterB p t (x 35).length (r + (k + 1)) + 1 /\
          AllR prog p r (k + 1) x N o xD xR y (allOk p (x 35) t r (k + 1)) := by
      intro hr hok
      have s1 := runs_seq _ _ _ _ _ _ _ _ _ s0 hr
      have s2 := jmp_after prog _ o x _ _ s1 (o + xR) (hf 405 _ rfl)
      have ha : allOk p (x 35) t r (k + 1) = false := by
        show (okR p (x 35) t r && allOk p (x 35) t (r + 1) k) = false
        rw [hok]
        rfl
      rw [ha]
      exact Exists.intro _ (Exists.intro _ (And.intro (bnd_rej _ _ _ k N1 pb) s2))
    cases ho : stkO p r 0 (inpR (x 35) r) t with
    | none =>
      rw [ho] at q
      refine rej q ?_
      show (match stkO p r 0 (inpR (x 35) r) t with
        | some (pf, _) => Nat.beq pf p.length
        | none => false) = false
      rw [ho]
    | some v =>
      cases v with
      | mk pf sf =>
      rw [ho] at q
      have hle : pf <= p.length := stkO_le p hw r t 0 (inpR (x 35) r) pf sf (Nat.zero_le _) ho
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt =>
        refine rej (q.2 hlt) ?_
        show (match stkO p r 0 (inpR (x 35) r) t with
          | some (pf, _) => Nat.beq pf p.length
          | none => false) = false
        rw [ho]
        exact beq_lt pf p.length hlt
      | inr heq =>
        have qa := q.1 heq
        have hok : okR p (x 35) t r = true := by
          show (match stkO p r 0 (inpR (x 35) r) t with
            | some (pf, _) => Nat.beq pf p.length
            | none => false) = true
          rw [ho, heq]
          exact beq_refl' _
        have s1 := runs_seq _ _ _ _ _ _ _ _ _ s0 qa.1
        have s2 := clr_after prog _ o x _ _ s1 31 (frag1 prog (o + 402) _ (hf 402 _ rfl))
        have s3 := push_after prog _ o x _ _ s2 32 true (hf 403 _ rfl)
        have s4 := jmp_after prog _ o x _ _ s3 (o + 0) (hf 404 _ rfl)
        have hsf : y1 31 = sf := qa.2.1.h31
        rw [hsf] at s4
        have I2 := inv_next p r sf y1 qa.2.1
        have K : forall i, memN i regs = false -> Nat.beq i 37 = false ->
            upd (upd y1 31 []) 32 (true :: upd y1 31 [] 32) i = x i := by
          intro i hi h7
          have a := out_of i hi
          rw [upd_other _ 32 i _ a.a32, upd_other _ 31 i _ a.a31, qa.2.2 i hi]
          exact upd_other x 37 i _ h7
        have y37 : upd (upd y1 31 []) 32 (true :: upd y1 31 [] 32) 37 = tr k := by
          rw [upd_other _ 32 37 _ rfl, upd_other _ 31 37 _ rfl, qa.2.2 37 rfl, upd_same]
        generalize upd (upd y1 31 []) 32 (true :: upd y1 31 [] 32) = y2 at s4 I2 K y37
        have y36 : y2 36 = rcode t := (K 36 rfl rfl).trans h36
        have y35 : y2 35 = x 35 := K 35 rfl rfl
        have hsfl : sf.length <= (x 35).length + t.length :=
          Nat.le_trans (fin_len p r t 0 (inpR (x 35) r) pf sf ho) (Nat.add_le_add_right (inp_len (x 35) r) _)
        cases all_run prog o xD xR hf p hw t k (r + 1) y2 I2 y36 y37 with
        | intro N2 hN2 =>
        cases hN2 with
        | intro y3 hy3 =>
        rw [y35] at hy3
        have e : r + 1 + k = r + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
        have hb : N2 <= k * iterB p t (x 35).length (r + (k + 1)) + 1 := by
          rw [← e]
          exact hy3.1
        have hall : allOk p (x 35) t r (k + 1) = allOk p (x 35) t (r + 1) k := by
          show (okR p (x 35) t r && allOk p (x 35) t (r + 1) k) = _
          rw [hok]
          rfl
        have bd := bnd_all (passB p (r + (k + 1)) t (x 35).length) (x 35).length t.length k N1 sf.length N2 pb hsfl hb
        rw [hall]
        cases ha : allOk p (x 35) t (r + 1) k with
        | true =>
          have z := hy3.2
          rw [ha] at z
          have zI := z.2.1
          rw [e] at zI
          exact Exists.intro _ (Exists.intro y3 (And.intro bd (And.intro (runs_seq _ _ _ _ _ _ _ _ _ s4 z.1)
            (And.intro zI (And.intro z.2.2.1 (fun i hi h7 => (z.2.2.2 i hi h7).trans (K i hi h7)))))))
        | false =>
          have z := hy3.2
          rw [ha] at z
          exact Exists.intro _ (Exists.intro y3 (And.intro bd (runs_seq _ _ _ _ _ _ _ _ _ s4 z)))
#print axioms Found.Pnp2365.okR
#print axioms Found.Pnp2365.allOk
#print axioms Found.Pnp2365.allP
#print axioms Found.Pnp2365.iterB
#print axioms Found.Pnp2365.passB_mono
#print axioms Found.Pnp2365.inp_len
#print axioms Found.Pnp2365.inv_37
#print axioms Found.Pnp2365.inv_next
#print axioms Found.Pnp2365.bnd_all
#print axioms Found.Pnp2365.bnd_rej
#print axioms Found.Pnp2365.AllR
#print axioms Found.Pnp2365.all_run
