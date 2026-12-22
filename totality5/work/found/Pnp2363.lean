/-
  T330 piece 2363. found/Pnp2363 -- one register pass of the replay verifier (cell 3, step (S0')).

  passP xA xR (401 instructions): setupP (Pnp2362), the loop loopP (Pnp2358), the end check endP (Pnp2359) and two
  jumps (accept xA, reject xR). PassR records the outcome for the result of stkO (Pnp2357) from counter 0 and the
  starting stack inpR x r: some (|p|, sf) reaches xA with the invariant at counter 0, empty record and stack sf, every
  register outside 20--34 kept; some (pf, sf) with pf < |p| and none reach xR. pass_run: for a well-formed program the
  pass meets PassR within passB steps (linear in the record length, the input length, r and |encP p|).
    * passP, passB, PassR, bnd_p, bnd_q, pass_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2362
import lib.Semi

namespace Found.Pnp2363

set_option autoImplicit false

open Found.Pnp20 (Ins)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp59 (inpR)
open Found.Pnp238 (encP)
open Found.Pnp2338 (rcode)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2345 (jmp_after)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2352 (WF)
open Found.Pnp2353 (Inv Keep)
open Found.Pnp2356 (rb)
open Found.Pnp2357 (stkO stkO_le)
open Found.Pnp2358 (loopP loop_run keep_trans)
open Found.Pnp2359 (endP end_ok end_no)
open Found.Pnp2362 (setupP setup_run)

def passP (xA xR : Nat) : List Ins :=
  setupP ++ ((loopP 222 130).map (shift 62) ++ ((endP 115 116).map (shift 284) ++ [.jmp xA, .jmp xR]))

def passB (p : List Ins) (r : Nat) (t : List (Option Bool)) (X : Nat) : Nat :=
  10 * (rcode t).length + 10 * X + 8 * r + 30 + 1 + (t.length * (rb p r + 3) + 1) + (16 * (encP p).length + 21) + 1

def PassR (prog p : List Ins) (r : Nat) (x : Nat -> List Bool) (N o xA xR : Nat) (y : Nat -> List Bool) :
    Option (Nat × List Bool) -> Prop
  | some (pf, sf) => (pf = p.length -> Runs prog N o x (o + xA) y /\ Inv p 0 [] sf r y /\ Keep x y) /\
      (pf < p.length -> Runs prog N o x (o + xR) y)
  | none => Runs prog N o x (o + xR) y

theorem bnd_p (a b c A B C : Nat) (hA : A <= a) (hB : B <= b) (hC : C <= c) : A + 1 + B + C + 1 <= a + 1 + b + c + 1 :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hA 1) hB) hC) 1

theorem bnd_q (a b c A B : Nat) (hA : A <= a) (hB : B <= b) : A + 1 + B + 1 <= a + 1 + b + c + 1 :=
  Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hA 1) hB) (Nat.le_add_right _ c)) 1

set_option maxRecDepth 8000 in
theorem pass_run (prog : List Ins) (o xA xR : Nat) (hf : Frag prog o (passP xA xR)) (p : List Ins) (hw : WF p)
    (r : Nat) (t : List (Option Bool)) (x : Nat -> List Bool) (hI : Inv p 0 [] [] r x) (h36 : x 36 = rcode t) :
    Exists fun N => Exists fun y => N <= passB p r t (x 35).length /\
      PassR prog p r x N o xA xR y (stkO p r 0 (inpR (x 35) r) t) := by
  have hf0 : Frag prog o setupP := frag_pre prog o _ _ hf
  have hfl : Frag prog (o + 62) (loopP 222 130) := frag_mid prog o setupP (loopP 222 130) _ hf
  have hfe : Frag prog (o + 284) (endP 115 116) :=
    frag_mid prog o (setupP ++ (loopP 222 130).map (shift 62)) (endP 115 116) [.jmp xA, .jmp xR] hf
  cases setup_run prog o hf0 p r t x hI h36 with
  | intro N1 hN1 =>
  cases hN1 with
  | intro y1 hy1 =>
  have s1 := jmp_after prog _ o x _ _ hy1.2.1 (o + 62 + 217) (hf 62 _ rfl)
  cases loop_run prog (o + 62) 222 130 hfl p hw r t 0 (inpR (x 35) r) y1 (Nat.zero_le _) hy1.2.2.1 with
  | intro N2 hN2 =>
  cases hN2 with
  | intro y2 hy2 =>
  cases ho : stkO p r 0 (inpR (x 35) r) t with
  | none =>
    have q := hy2.2
    rw [ho] at q
    have s2 := runs_seq _ _ _ _ _ _ _ _ _ s1 q
    have s3 := jmp_after prog _ o x _ _ s2 (o + xR) (hf 400 _ rfl)
    exact Exists.intro _ (Exists.intro _ (And.intro (bnd_q _ _ _ _ _ hy1.1 hy2.1) s3))
  | some v =>
    cases v with
    | mk pf sf =>
    have q : Runs prog N2 (o + 62 + 217) y1 (o + 62 + 222) y2 /\ Inv p pf [] sf r y2 /\ Keep y1 y2 := by
      have q0 := hy2.2
      rw [ho] at q0
      exact q0
    have s2 := runs_seq _ _ _ _ _ _ _ _ _ s1 q.1
    have hle : pf <= p.length := stkO_le p hw r t 0 (inpR (x 35) r) pf sf (Nat.zero_le _) ho
    cases Nat.lt_or_eq_of_le hle with
    | inl hlt =>
      cases end_no prog (o + 284) 115 116 hfe p pf r hlt sf y2 q.2.1 with
      | intro N3 hN3 =>
      cases hN3 with
      | intro y3 hy3 =>
      have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2 hy3.2
      have s4 := jmp_after prog _ o x _ _ s3 (o + xR) (hf 400 _ rfl)
      refine Exists.intro _ (Exists.intro y3 (And.intro (bnd_p _ _ _ _ _ _ hy1.1 hy2.1 hy3.1) (And.intro ?_ (fun _ => s4))))
      intro he
      rw [he] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    | inr heq =>
      cases end_ok prog (o + 284) 115 116 hfe p pf r heq sf y2 q.2.1 with
      | intro N3 hN3 =>
      cases hN3 with
      | intro y3 hy3 =>
      have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2 hy3.2.1
      have s4 := jmp_after prog _ o x _ _ s3 (o + xA) (hf 399 _ rfl)
      refine Exists.intro _ (Exists.intro y3 (And.intro (bnd_p _ _ _ _ _ _ hy1.1 hy2.1 hy3.1) (And.intro
        (fun _ => And.intro s4 (And.intro hy3.2.2.1 (keep_trans _ _ _ (keep_trans _ _ _ hy1.2.2.2 q.2.2) hy3.2.2.2))) ?_)))
      intro hlt
      rw [heq] at hlt
      exact absurd hlt (Nat.lt_irrefl _)

end Found.Pnp2363
#print axioms Found.Pnp2363.passP
#print axioms Found.Pnp2363.passB
#print axioms Found.Pnp2363.PassR
#print axioms Found.Pnp2363.bnd_p
#print axioms Found.Pnp2363.bnd_q
#print axioms Found.Pnp2363.pass_run
