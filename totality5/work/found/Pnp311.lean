/-
  T330 piece 311. found/Pnp311 -- the counting loop of the instance builder (route W, step W4d).

  The instance of x is enc (tr L1) x = [false, true]^L1 ++ [true, true] ++ x with L1 linear in |x|.
  The loop loopAt o A pops register 2 bit by bit, pushes the bit onto register 13, and emits the
  word [false, true]^A onto register 3 (A pairs per input bit). From register 2 = l it reaches the
  exit in (|ftP A| + 3) |l| + 1 steps with register 2 empty, register 13 = revApp l (x 13) and
  register 3 = [true, false]^(A |l|) ++ x 3, other registers unchanged (loop_run).
    * ftP, tfP, tf_cons, rev_ft, rev_tf, tf_add, emit_id, emit_frag, run1 lemmas (pop_nil, pop_cons,
      push1, jmp1), loopAt, loop_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp310

namespace Found.Pnp311

open Found.Pnp20 (Ins Cfg run step exec upd selR nthI revApp upd_same upd_other popTo)
open Found.Pnp21 (Frag Runs runs_seq shift emit pushAll frag_emit_run)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)

def ftP : Nat -> List Bool
  | 0 => []
  | k + 1 => false :: true :: ftP k

def tfP : Nat -> List Bool
  | 0 => []
  | k + 1 => true :: false :: tfP k

theorem tf_cons : forall (k : Nat) (m : List Bool), tfP k ++ (true :: false :: m) = true :: false :: (tfP k ++ m)
  | 0, _ => rfl
  | k + 1, m => congrArg (fun u => true :: false :: u) (tf_cons k m)

theorem ft_cons : forall (k : Nat) (m : List Bool), ftP k ++ (false :: true :: m) = false :: true :: (ftP k ++ m)
  | 0, _ => rfl
  | k + 1, m => congrArg (fun u => false :: true :: u) (ft_cons k m)

theorem rev_ft : forall (k : Nat) (m : List Bool), revApp (ftP k) m = tfP k ++ m
  | 0, _ => rfl
  | k + 1, m => (rev_ft k (true :: false :: m)).trans (tf_cons k m)

theorem rev_tf : forall (k : Nat) (m : List Bool), revApp (tfP k) m = ftP k ++ m
  | 0, _ => rfl
  | k + 1, m => (rev_tf k (false :: true :: m)).trans (ft_cons k m)

theorem tf_add (b : Nat) : forall a : Nat, tfP a ++ tfP b = tfP (b + a)
  | 0 => rfl
  | a + 1 => congrArg (fun u => true :: false :: u) (tf_add b a)

theorem ft_add (b : Nat) : forall a : Nat, ftP a ++ ftP b = ftP (b + a)
  | 0 => rfl
  | a + 1 => congrArg (fun u => false :: true :: u) (ft_add b a)

theorem emit_id (r : Nat) : forall (w : List Bool) (i : Nat) (ins : Ins), nthI (emit r w) i = some ins ->
    forall a, shift a ins = ins
  | [], i, ins, h => by cases i <;> cases h
  | b :: w, 0, ins, h => by cases h; intro a; rfl
  | _ :: w, i + 1, ins, h => emit_id r w i ins h

theorem emit_frag (prog : List Ins) (o r : Nat) (w : List Bool) (h : Sub prog o (emit r w)) : Frag prog o (emit r w) :=
  fun i ins hi => by rw [h i ins hi, emit_id r w i ins hi o]

section
variable (prog : List Ins) (p : Nat) (x : Nat -> List Bool)

theorem pop_nil (r e z w : Nat) (h : nthI prog p = some (.pop r e z w)) (hx : x r = []) : Runs prog 1 p x e x := by
  show (exec (Cfg.mk p x) (nthI prog p)).pc = e /\ forall i, (exec (Cfg.mk p x) (nthI prog p)).regs i = x i
  rw [h]
  show (popTo (Cfg.mk p x) r e z w (x r)).pc = e /\ forall i, (popTo (Cfg.mk p x) r e z w (x r)).regs i = x i
  rw [hx]
  exact And.intro rfl (fun _ => rfl)

theorem pop_f (r e z w : Nat) (t : List Bool) (h : nthI prog p = some (.pop r e z w)) (hx : x r = false :: t) :
    Runs prog 1 p x z (upd x r t) := by
  show (exec (Cfg.mk p x) (nthI prog p)).pc = z /\ forall i, (exec (Cfg.mk p x) (nthI prog p)).regs i = _
  rw [h]
  show (popTo (Cfg.mk p x) r e z w (x r)).pc = z /\ forall i, (popTo (Cfg.mk p x) r e z w (x r)).regs i = _
  rw [hx]
  exact And.intro rfl (fun _ => rfl)

theorem pop_t (r e z w : Nat) (t : List Bool) (h : nthI prog p = some (.pop r e z w)) (hx : x r = true :: t) :
    Runs prog 1 p x w (upd x r t) := by
  show (exec (Cfg.mk p x) (nthI prog p)).pc = w /\ forall i, (exec (Cfg.mk p x) (nthI prog p)).regs i = _
  rw [h]
  show (popTo (Cfg.mk p x) r e z w (x r)).pc = w /\ forall i, (popTo (Cfg.mk p x) r e z w (x r)).regs i = _
  rw [hx]
  exact And.intro rfl (fun _ => rfl)

theorem push1 (r : Nat) (b : Bool) (h : nthI prog p = some (.push r b)) :
    Runs prog 1 p x (p + 1) (upd x r (b :: x r)) := by
  show (exec (Cfg.mk p x) (nthI prog p)).pc = p + 1 /\ forall i, (exec (Cfg.mk p x) (nthI prog p)).regs i = _
  rw [h]
  exact And.intro rfl (fun _ => rfl)

theorem jmp1 (l : Nat) (h : nthI prog p = some (.jmp l)) : Runs prog 1 p x l x := by
  show (exec (Cfg.mk p x) (nthI prog p)).pc = l /\ forall i, (exec (Cfg.mk p x) (nthI prog p)).regs i = x i
  rw [h]
  exact And.intro rfl (fun _ => rfl)

end

theorem sub1 (prog : List Ins) (o : Nat) (ins : Ins) (h : Sub prog o [ins]) : nthI prog o = some ins := h 0 ins rfl

/-- The counting loop at absolute offset o. -/
def loopAt (o A : Nat) : List Ins :=
  [.pop 2 (o + 1 + (((ftP A).length + 2) + ((ftP A).length + 2))) (o + 1) (o + 1 + ((ftP A).length + 2))] ++
    ([.push 13 false] ++ (emit 3 (ftP A) ++ ([.jmp o] ++ ([.push 13 true] ++ (emit 3 (ftP A) ++ [.jmp o])))))

theorem e_steps (c n : Nat) : c + (c * n + 1) = c * (n + 1) + 1 := by
  rw [Nat.mul_succ, <- Nat.add_assoc, Nat.add_comm c (c * n)]

/-- One pass of the loop body: pop b, push b to 13, emit ftP A to 3, jump back. -/
theorem body_run (prog : List Ins) (o A : Nat) (hs : Sub prog o (loopAt o A)) (b : Bool) (l : List Bool)
    (x : Nat -> List Bool) (hx : x 2 = b :: l) :
    Runs prog ((ftP A).length + 3) o x o
      (upd (upd (upd x 2 l) 13 (b :: x 13)) 3 (revApp (ftP A) (x 3))) := by
  let E := (ftP A).length
  have s0 : Sub prog o [.pop 2 (o + 1 + ((E + 2) + (E + 2))) (o + 1) (o + 1 + (E + 2))] := sub_app_l _ _ _ _ hs
  have sA := sub_app_r _ _ _ _ hs
  have sA1 : Sub prog (o + 1) [.push 13 false] := sub_app_l _ _ _ _ sA
  have sA2 := sub_app_r _ _ _ _ sA
  have sAe : Sub prog (o + 1 + 1) (emit 3 (ftP A)) := sub_app_l _ _ _ _ sA2
  have sA3 := sub_app_r _ _ _ _ sA2
  have sAj : Sub prog (o + 1 + 1 + (emit 3 (ftP A)).length) [.jmp o] := sub_app_l _ _ _ _ sA3
  have sB := sub_app_r _ _ _ _ sA3
  have sB1 : Sub prog (o + 1 + 1 + (emit 3 (ftP A)).length + 1) [.push 13 true] := sub_app_l _ _ _ _ sB
  have sB2 := sub_app_r _ _ _ _ sB
  have sBe : Sub prog (o + 1 + 1 + (emit 3 (ftP A)).length + 1 + 1) (emit 3 (ftP A)) := sub_app_l _ _ _ _ sB2
  have sBj : Sub prog (o + 1 + 1 + (emit 3 (ftP A)).length + 1 + 1 + (emit 3 (ftP A)).length) [.jmp o] :=
    sub_app_r _ _ _ _ sB2
  have le : (emit 3 (ftP A)).length = E := Found.Pnp24.len_emit 3 (ftP A)
  rw [le] at sAj sB1 sBe sBj
  -- registers after the pop and the push
  let x1 := upd x 2 l
  let x2 := upd x1 13 (b :: x1 13)
  have h13 : x1 13 = x 13 := upd_other x 2 13 l rfl
  have hpa : forall i, pushAll x2 3 (ftP A) i = upd (upd (upd x 2 l) 13 (b :: x 13)) 3 (revApp (ftP A) (x 3)) i := by
    intro i
    rw [Found.Pnp24.pushAll_eq]
    have e3 : x2 3 = x 3 := (upd_other x1 13 3 _ rfl).trans (upd_other x 2 3 l rfl)
    rw [e3]
    show upd x2 3 _ i = upd (upd x1 13 (b :: x 13)) 3 _ i
    rw [<- h13]
  have total : E + 3 = 1 + (1 + (E + 1)) := by
    rw [Nat.add_comm 1 (E + 1), Nat.add_assoc E 1 1, Nat.add_comm 1 (E + (1 + 1))]
  rw [total]
  cases b with
  | false =>
    have R1 := pop_f prog o x 2 _ _ _ l (sub1 _ _ _ s0) hx
    have R2 := push1 prog (o + 1) x1 13 false (sub1 _ _ _ sA1)
    have R3 := frag_emit_run prog 3 (ftP A) (o + 1 + 1) x2 (emit_frag _ _ _ _ sAe)
    have R4 := jmp1 prog (o + 1 + 1 + E) (pushAll x2 3 (ftP A)) o (sub1 _ _ _ sAj)
    have R34 := runs_seq prog _ _ _ _ _ _ _ _ R3 R4
    have R := runs_seq prog _ _ _ _ _ _ _ _ R1 (runs_seq prog _ _ _ _ _ _ _ _ R2 R34)
    exact And.intro R.1 (fun i => (R.2 i).trans (hpa i))
  | true =>
    have R1 := pop_t prog o x 2 _ _ _ l (sub1 _ _ _ s0) hx
    have hp : o + 1 + (E + 2) = o + 1 + 1 + E + 1 := by
      rw [Nat.add_assoc (o + 1) 1 E, Nat.add_comm 1 E]
      rfl
    rw [hp] at R1
    have R2 := push1 prog (o + 1 + 1 + E + 1) x1 13 true (sub1 _ _ _ sB1)
    have R3 := frag_emit_run prog 3 (ftP A) (o + 1 + 1 + E + 1 + 1) x2 (emit_frag _ _ _ _ sBe)
    have R4 := jmp1 prog (o + 1 + 1 + E + 1 + 1 + E) (pushAll x2 3 (ftP A)) o (sub1 _ _ _ sBj)
    have R34 := runs_seq prog _ _ _ _ _ _ _ _ R3 R4
    have R := runs_seq prog _ _ _ _ _ _ _ _ R1 (runs_seq prog _ _ _ _ _ _ _ _ R2 R34)
    exact And.intro R.1 (fun i => (R.2 i).trans (hpa i))

theorem loop_run (prog : List Ins) (o A : Nat) (hs : Sub prog o (loopAt o A)) : forall (l : List Bool) (x : Nat -> List Bool),
    x 2 = l -> Exists fun y => Runs prog (((ftP A).length + 3) * l.length + 1) o x
      (o + 1 + (((ftP A).length + 2) + ((ftP A).length + 2))) y /\ y 2 = [] /\ y 13 = revApp l (x 13) /\
      y 3 = tfP (A * l.length) ++ x 3 /\
      (forall i, Nat.beq i 2 = false -> Nat.beq i 13 = false -> Nat.beq i 3 = false -> y i = x i)
  | [], x, hx => by
    have s0 := sub_app_l _ _ _ _ hs
    exact Exists.intro x (And.intro (pop_nil prog o x 2 _ _ _ (sub1 _ _ _ s0) hx)
      (And.intro hx (And.intro rfl (And.intro rfl (fun _ _ _ _ => rfl)))))
  | b :: l, x, hx => by
    let x3 := upd (upd (upd x 2 l) 13 (b :: x 13)) 3 (revApp (ftP A) (x 3))
    have R1 := body_run prog o A hs b l x hx
    have h2 : x3 2 = l := (upd_other _ 3 2 _ rfl).trans ((upd_other _ 13 2 _ rfl).trans (upd_same x 2 l))
    have h13 : x3 13 = b :: x 13 := (upd_other _ 3 13 _ rfl).trans (upd_same _ 13 _)
    have h3 : x3 3 = tfP A ++ x 3 := (upd_same _ 3 _).trans (rev_ft A (x 3))
    have hO : forall i, Nat.beq i 2 = false -> Nat.beq i 13 = false -> Nat.beq i 3 = false -> x3 i = x i :=
      fun i a b' c => (upd_other _ 3 i _ c).trans ((upd_other _ 13 i _ b').trans (upd_other x 2 i l a))
    have ⟨y, R2, y2, y13, y3, yO⟩ := loop_run prog o A hs l x3 h2
    refine Exists.intro y (And.intro ?_ (And.intro y2 (And.intro ?_ (And.intro ?_ ?_))))
    · have R := runs_seq prog _ _ _ _ _ _ _ _ R1 R2
      rw [e_steps] at R
      exact R
    · rw [y13, h13]; rfl
    · rw [y3, h3, <- Found.Owf140.app_assoc', tf_add, Nat.add_comm A]
      rfl
    · exact fun i a b' c => (yO i a b' c).trans (hO i a b' c)

end Found.Pnp311

#print axioms Found.Pnp311.tf_cons
#print axioms Found.Pnp311.ft_cons
#print axioms Found.Pnp311.rev_ft
#print axioms Found.Pnp311.rev_tf
#print axioms Found.Pnp311.tf_add
#print axioms Found.Pnp311.ft_add
#print axioms Found.Pnp311.emit_id
#print axioms Found.Pnp311.emit_frag
#print axioms Found.Pnp311.pop_nil
#print axioms Found.Pnp311.pop_f
#print axioms Found.Pnp311.pop_t
#print axioms Found.Pnp311.push1
#print axioms Found.Pnp311.jmp1
#print axioms Found.Pnp311.sub1
#print axioms Found.Pnp311.e_steps
#print axioms Found.Pnp311.body_run
#print axioms Found.Pnp311.loop_run
