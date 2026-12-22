/-
  T330 piece 2369. found/Pnp2369 -- the output pass of the replay verifier (cell 3, step (S0')).

  The replayed program answers by the first bit of its register 16 at the end (recOut, Pnp2302). outP xA xR (430
  instructions): 16 pushes put the index 16 on register 32, a register pass (Pnp2363) checks register 16, two moves
  31 -> 33 -> 38 save its end stack in register 38 in order, CLR 32 resets the index. pushes_run: a chain of k pushes
  of a 1 on a unary register. out_run: from the invariant at index 0 with 38 empty, when the pass of register 16
  accepts (okR, Pnp2365) the run reaches xA with the invariant at index 0 and 38 = fin p 16 0 (inpR x 16) t; when it
  does not, the run reaches xR; both within outB steps.
    * pushes_run, outP, chainP16, outB, OutR, inv_31, bnd_o, bnd_or, inv_32, out_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2368
import lib.Semi

namespace Found.Pnp2369

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other nthI beq_refl')
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len)
open Found.Pnp59 (inpR)
open Found.Pnp2302 (fin)
open Found.Pnp2338 (rcode)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2345 (runs0 push_after jmp_after)
open Found.Pnp2346 (memN)
open Found.Pnp2347 (frag_pre runs_N mvall_after)
open Found.Pnp2349 (clr_after frag1)
open Found.Pnp2352 (WF rev_rev)
open Found.Pnp2353 (Inv Keep regs out_of len_rev)
open Found.Pnp2357 (stkO stkO_le stkO_some)
open Found.Pnp2360 (app_nil2)
open Found.Pnp2361 (beq_lt)
open Found.Pnp2363 (passP passB PassR pass_run)
open Found.Pnp2364 (fin_len)
open Found.Pnp2365 (okR inp_len)
open Found.Pnp2358 (keep_trans)

theorem pushes_run (prog : List Ins) (D : Nat) : forall (k P j : Nat) (x : Nat -> List Bool),
    (forall i, i < k -> nthI prog (P + i) = some (.push D true)) -> x D = tr j ->
    Exists fun y => Runs prog k P x (P + k) y /\ y D = tr (j + k) /\ (forall i, Nat.beq i D = false -> y i = x i)
  | 0, P, j, x, _, hx => Exists.intro x (And.intro (runs0 prog P x) (And.intro hx (fun _ _ => rfl)))
  | k + 1, P, j, x, H, hx => by
    have s0 := push_after prog 0 P x P x (runs0 prog P x) D true (H 0 (Nat.zero_lt_succ k))
    have H' : forall i, i < k -> nthI prog (P + 1 + i) = some (.push D true) := by
      intro i hi
      have e : P + 1 + i = P + (i + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 i]
      rw [e]
      exact H (i + 1) (Nat.succ_lt_succ hi)
    have hx' : upd x D (true :: x D) D = tr (j + 1) := by rw [upd_same, hx]; rfl
    cases pushes_run prog D k (P + 1) (j + 1) _ H' hx' with
    | intro y hy =>
    have s1 := runs_seq _ _ _ _ _ _ _ _ _ s0 hy.1
    have e : P + 1 + k = P + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
    rw [e] at s1
    refine Exists.intro y (And.intro (runs_N _ _ _ _ _ _ _ s1 ?_) (And.intro ?_ ?_))
    · show 0 + 1 + k = k + 1
      rw [Nat.zero_add, Nat.add_comm]
    · rw [hy.2.1]
      have e2 : j + 1 + k = j + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [e2]
    · intro i h
      rw [hy.2.2 i h, upd_other _ D i _ h]

def outP (xA xR : Nat) : List Ins :=
  [.push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true] ++ ((passP 401 413).map (shift 16) ++ ((mvallP 31 33).map (shift 417) ++
    ((mvallP 33 38).map (shift 422) ++ [.pop 32 428 427 427, .jmp xA, .jmp xR])))

set_option maxRecDepth 8000 in
theorem chainP16 (prog : List Ins) (o xA xR : Nat) (hf : Frag prog o (outP xA xR)) : forall i, i < 16 ->
    nthI prog (o + i) = some (.push 32 true) := by
  intro i hi
  cases i with
  | zero => exact hf 0 _ rfl
  | succ i =>
    have hi := Nat.lt_of_succ_lt_succ hi
    cases i with
    | zero => exact hf 1 _ rfl
    | succ i =>
      have hi := Nat.lt_of_succ_lt_succ hi
      cases i with
      | zero => exact hf 2 _ rfl
      | succ i =>
        have hi := Nat.lt_of_succ_lt_succ hi
        cases i with
        | zero => exact hf 3 _ rfl
        | succ i =>
          have hi := Nat.lt_of_succ_lt_succ hi
          cases i with
          | zero => exact hf 4 _ rfl
          | succ i =>
            have hi := Nat.lt_of_succ_lt_succ hi
            cases i with
            | zero => exact hf 5 _ rfl
            | succ i =>
              have hi := Nat.lt_of_succ_lt_succ hi
              cases i with
              | zero => exact hf 6 _ rfl
              | succ i =>
                have hi := Nat.lt_of_succ_lt_succ hi
                cases i with
                | zero => exact hf 7 _ rfl
                | succ i =>
                  have hi := Nat.lt_of_succ_lt_succ hi
                  cases i with
                  | zero => exact hf 8 _ rfl
                  | succ i =>
                    have hi := Nat.lt_of_succ_lt_succ hi
                    cases i with
                    | zero => exact hf 9 _ rfl
                    | succ i =>
                      have hi := Nat.lt_of_succ_lt_succ hi
                      cases i with
                      | zero => exact hf 10 _ rfl
                      | succ i =>
                        have hi := Nat.lt_of_succ_lt_succ hi
                        cases i with
                        | zero => exact hf 11 _ rfl
                        | succ i =>
                          have hi := Nat.lt_of_succ_lt_succ hi
                          cases i with
                          | zero => exact hf 12 _ rfl
                          | succ i =>
                            have hi := Nat.lt_of_succ_lt_succ hi
                            cases i with
                            | zero => exact hf 13 _ rfl
                            | succ i =>
                              have hi := Nat.lt_of_succ_lt_succ hi
                              cases i with
                              | zero => exact hf 14 _ rfl
                              | succ i =>
                                have hi := Nat.lt_of_succ_lt_succ hi
                                cases i with
                                | zero => exact hf 15 _ rfl
                                | succ i =>
                                  have hi := Nat.lt_of_succ_lt_succ hi
                                  exact absurd hi (Nat.not_lt_zero _)

def outB (p : List Ins) (t : List (Option Bool)) (X : Nat) : Nat := passB p 16 t X + 6 * (X + t.length) + 40

/-- The outcome of the output pass. -/
def OutR (prog p : List Ins) (t : List (Option Bool)) (x : Nat -> List Bool) (N o xA xR : Nat) (y : Nat -> List Bool) :
    Bool -> Prop
  | true => Runs prog N o x (o + xA) y /\ Inv p 0 [] [] 0 y /\ y 38 = fin p 16 0 (inpR (x 35) 16) t /\
      (forall i, memN i regs = false -> Nat.beq i 38 = false -> y i = x i)
  | false => Runs prog N o x (o + xR) y

theorem inv_31 (p : List Ins) (pc r : Nat) (w s : List Bool) (x y : Nat -> List Bool) (hI : Inv p pc w s r x)
    (h31 : y 31 = []) (h32 : y 32 = tr 0) (hk : forall i, Nat.beq i 31 = false -> Nat.beq i 32 = false -> Nat.beq i 33 = false ->
      Nat.beq i 38 = false -> y i = x i) (h33 : y 33 = []) : Inv p pc w [] 0 y :=
  Found.Pnp2353.Inv.mk ((hk 20 rfl rfl rfl rfl).trans hI.h20) ((hk 21 rfl rfl rfl rfl).trans hI.h21) ((hk 22 rfl rfl rfl rfl).trans hI.h22) ((hk 23 rfl rfl rfl rfl).trans hI.h23) ((hk 24 rfl rfl rfl rfl).trans hI.h24) ((hk 25 rfl rfl rfl rfl).trans hI.h25) ((hk 26 rfl rfl rfl rfl).trans hI.h26) ((hk 27 rfl rfl rfl rfl).trans hI.h27) ((hk 28 rfl rfl rfl rfl).trans hI.h28) ((hk 29 rfl rfl rfl rfl).trans hI.h29) ((hk 30 rfl rfl rfl rfl).trans hI.h30) h31 h32 h33 ((hk 34 rfl rfl rfl rfl).trans hI.h34)

theorem bnd_o (P X T N1 S : Nat) (h1 : N1 <= P) (h2 : S <= X + T) :
    16 + N1 + (3 * S + 1) + (3 * (S + 0) + 1) + (16 + 1) + 1 <= P + 6 * (X + T) + 40 := by
  have e : P + 6 * (X + T) + 40 = 16 + P + (3 * (X + T) + 1) + (3 * ((X + T) + 0) + 1) + (16 + 1) + 1 + 4 := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left h1 16) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h2) 1))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.add_le_add_right h2 0)) 1)) _) 1) (Nat.le_add_right _ _)

theorem bnd_or (P X T N1 : Nat) (h1 : N1 <= P) : 16 + N1 + 1 <= P + 6 * (X + T) + 40 := by
  have e : P + 6 * (X + T) + 40 = 16 + P + 1 + (6 * (X + T) + 23) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h1 16) 1) (Nat.le_add_right _ _)


theorem inv_32 (p : List Ins) (pc r r' : Nat) (w s : List Bool) (x y : Nat -> List Bool) (hI : Inv p pc w s r x)
    (h32 : y 32 = tr r') (hk : forall i, Nat.beq i 32 = false -> y i = x i) : Inv p pc w s r' y :=
  Found.Pnp2353.Inv.mk ((hk 20 rfl).trans hI.h20) ((hk 21 rfl).trans hI.h21) ((hk 22 rfl).trans hI.h22) ((hk 23 rfl).trans hI.h23) ((hk 24 rfl).trans hI.h24) ((hk 25 rfl).trans hI.h25) ((hk 26 rfl).trans hI.h26) ((hk 27 rfl).trans hI.h27) ((hk 28 rfl).trans hI.h28) ((hk 29 rfl).trans hI.h29) ((hk 30 rfl).trans hI.h30) ((hk 31 rfl).trans hI.h31) h32 ((hk 33 rfl).trans hI.h33) ((hk 34 rfl).trans hI.h34)

set_option maxRecDepth 8000 in
theorem out_run (prog : List Ins) (o xA xR : Nat) (hf : Frag prog o (outP xA xR)) (p : List Ins) (hw : WF p)
    (t : List (Option Bool)) (x : Nat -> List Bool) (hI : Inv p 0 [] [] 0 x) (h36 : x 36 = rcode t) (h38 : x 38 = []) :
    Exists fun N => Exists fun y => N <= outB p t (x 35).length /\ OutR prog p t x N o xA xR y (okR p (x 35) t 16) := by
  have hfp : Frag prog (o + 16) (passP 401 413) := frag_mid prog o [.push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true] (passP 401 413) _ hf
  have hm1 : Frag prog (o + 417) (mvallP 31 33) :=
    frag_mid prog o (([.push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true] : List Ins) ++ (passP 401 413).map (shift 16)) (mvallP 31 33) _ hf
  have hm2 : Frag prog (o + 422) (mvallP 33 38) :=
    frag_mid prog o (([.push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true, .push 32 true] : List Ins) ++ ((passP 401 413).map (shift 16) ++ (mvallP 31 33).map (shift 417))) (mvallP 33 38) _ hf
  cases pushes_run prog 32 16 o 0 x (chainP16 prog o xA xR hf) hI.h32 with
  | intro y0 hy0 =>
  have I0 : Inv p 0 [] [] 16 y0 := inv_32 p 0 0 16 [] [] x y0 hI hy0.2.1 hy0.2.2
  have y36 : y0 36 = rcode t := (hy0.2.2 36 rfl).trans h36
  have y35 : y0 35 = x 35 := hy0.2.2 35 rfl
  cases pass_run prog (o + 16) 401 413 hfp p hw 16 t y0 I0 y36 with
  | intro N1 hN1 =>
  cases hN1 with
  | intro y1 hy1 =>
  have q := hy1.2
  rw [y35] at q
  have pb : N1 <= passB p 16 t (x 35).length := by
    have b := hy1.1
    rw [y35] at b
    exact b
  have rej : Runs prog N1 (o + 16) y0 (o + 16 + 413) y1 -> okR p (x 35) t 16 = false ->
      Exists fun N => Exists fun y => N <= outB p t (x 35).length /\ OutR prog p t x N o xA xR y (okR p (x 35) t 16) := by
    intro hr hok
    have s1 := runs_seq _ _ _ _ _ _ _ _ _ hy0.1 hr
    have s2 := jmp_after prog _ o x _ _ s1 (o + xR) (hf 429 _ rfl)
    rw [hok]
    exact Exists.intro _ (Exists.intro _ (And.intro (bnd_or _ (x 35).length t.length N1 pb) s2))
  cases ho : stkO p 16 0 (inpR (x 35) 16) t with
  | none =>
    rw [ho] at q
    refine rej q ?_
    show (match stkO p 16 0 (inpR (x 35) 16) t with
      | some (pf, _) => Nat.beq pf p.length
      | none => false) = false
    rw [ho]
  | some v =>
    cases v with
    | mk pf sf =>
    rw [ho] at q
    have hle : pf <= p.length := stkO_le p hw 16 t 0 (inpR (x 35) 16) pf sf (Nat.zero_le _) ho
    cases Nat.lt_or_eq_of_le hle with
    | inl hlt =>
      refine rej (q.2 hlt) ?_
      show (match stkO p 16 0 (inpR (x 35) 16) t with
        | some (pf, _) => Nat.beq pf p.length
        | none => false) = false
      rw [ho]
      exact beq_lt pf p.length hlt
    | inr heq =>
      have qa := q.1 heq
      have hok : okR p (x 35) t 16 = true := by
        show (match stkO p 16 0 (inpR (x 35) 16) t with
          | some (pf, _) => Nat.beq pf p.length
          | none => false) = true
        rw [ho, heq]
        exact beq_refl' _
      have hfin : sf = fin p 16 0 (inpR (x 35) 16) t := (stkO_some p 16 t 0 (inpR (x 35) 16) pf sf ho).2.2
      have hsl : sf.length <= (x 35).length + t.length :=
        Nat.le_trans (fin_len p 16 t 0 (inpR (x 35) 16) pf sf ho) (Nat.add_le_add_right (inp_len (x 35) 16) _)
      have s1 := runs_seq _ _ _ _ _ _ _ _ _ hy0.1 qa.1
      have s2 := mvall_after prog _ o x _ _ s1 31 33 hm1 rfl
      have e31 : y1 31 = sf := qa.2.1.h31
      have e33 : y1 33 = [] := qa.2.1.h33
      rw [e31, e33] at s2
      have c33 : upd (upd y1 31 []) 33 (revApp sf []) 33 = revApp sf [] := upd_same _ _ _
      have c38 : upd (upd y1 31 []) 33 (revApp sf []) 38 = [] := by
        rw [upd_other _ 33 38 _ rfl, upd_other _ 31 38 _ rfl, qa.2.2 38 rfl, hy0.2.2 38 rfl, h38]
      have c32 : upd (upd y1 31 []) 33 (revApp sf []) 32 = tr 16 := by
        rw [upd_other _ 33 32 _ rfl, upd_other _ 31 32 _ rfl]
        exact qa.2.1.h32
      have c31 : upd (upd y1 31 []) 33 (revApp sf []) 31 = [] := by
        rw [upd_other _ 33 31 _ rfl, upd_same]
      have cK : forall i, Nat.beq i 31 = false -> Nat.beq i 33 = false -> upd (upd y1 31 []) 33 (revApp sf []) i = y1 i := by
        intro i a b
        rw [upd_other _ 33 i _ b, upd_other _ 31 i _ a]
      generalize upd (upd y1 31 []) 33 (revApp sf []) = z1 at s2 c33 c38 c32 c31 cK
      have s3 := mvall_after prog _ o x _ _ s2 33 38 hm2 rfl
      rw [c33, c38] at s3
      have d32 : upd (upd z1 33 []) 38 (revApp (revApp sf []) []) 32 = tr 16 := by
        rw [upd_other _ 38 32 _ rfl, upd_other _ 33 32 _ rfl, c32]
      have d38 : upd (upd z1 33 []) 38 (revApp (revApp sf []) []) 38 = sf := by
        rw [upd_same, rev_rev, app_nil2]
        rfl
      have d33 : upd (upd z1 33 []) 38 (revApp (revApp sf []) []) 33 = [] := by
        rw [upd_other _ 38 33 _ rfl, upd_same]
      have d31 : upd (upd z1 33 []) 38 (revApp (revApp sf []) []) 31 = [] := by
        rw [upd_other _ 38 31 _ rfl, upd_other _ 33 31 _ rfl, c31]
      have dK : forall i, Nat.beq i 31 = false -> Nat.beq i 33 = false -> Nat.beq i 38 = false ->
          upd (upd z1 33 []) 38 (revApp (revApp sf []) []) i = y1 i := by
        intro i a b c
        rw [upd_other _ 38 i _ c, upd_other _ 33 i _ b, cK i a b]
      generalize upd (upd z1 33 []) 38 (revApp (revApp sf []) []) = z2 at s3 d32 d38 d33 d31 dK
      have s4 := clr_after prog _ o x _ _ s3 32 (frag1 prog (o + 427) _ (hf 427 _ rfl))
      have s5 := jmp_after prog _ o x _ _ s4 (o + xA) (hf 428 _ rfl)
      rw [d32, tr_len, len_rev] at s5
      rw [hok]
      refine Exists.intro _ (Exists.intro _ (And.intro (bnd_o _ (x 35).length t.length N1 sf.length pb hsl)
        (And.intro s5 (And.intro ?_ (And.intro ?_ ?_)))))
      · refine inv_31 p 0 16 [] sf y1 _ qa.2.1 ?_ (upd_same _ _ _) ?_ ?_
        · rw [upd_other _ 32 31 _ rfl, d31]
        · intro i a b c d
          rw [upd_other _ 32 i _ b, dK i a c d]
        · rw [upd_other _ 32 33 _ rfl, d33]
      · rw [upd_other _ 32 38 _ rfl, d38, hfin]
      · intro i hi h8
        have a := out_of i hi
        rw [upd_other _ 32 i _ a.a32, dK i a.a31 a.a33 h8, qa.2.2 i hi, hy0.2.2 i a.a32]

end Found.Pnp2369
#print axioms Found.Pnp2369.pushes_run
#print axioms Found.Pnp2369.outP
#print axioms Found.Pnp2369.chainP16
#print axioms Found.Pnp2369.outB
#print axioms Found.Pnp2369.OutR
#print axioms Found.Pnp2369.inv_31
#print axioms Found.Pnp2369.bnd_o
#print axioms Found.Pnp2369.bnd_or
#print axioms Found.Pnp2369.inv_32
#print axioms Found.Pnp2369.out_run
