/-
  T330 piece 3588. found/Pnp3588 -- H67 route (i), step 8f-6k: the blocks with no clock jump only inside themselves.
  closedB n P (Pnp2367) says every jump target of P is at most n. If the called program F is closed at its length,
  the body block bodyLD with no clock placed at z is closed at its end eD z F + 11 (cl_body; its last jump goes back
  to o <= the end), the round roundAtD at o is closed at its exit exAD o F (cl_round), the copy-and-round block at its
  exit exAD (o + 17) F (cl_blk), and the call block at its end (cl_call). These are the parts of the closedness of the
  whole decider, which with Pnp2367.runs_inside gives runs that stay inside the program.
    * cl_step, cl_move, cl_clr, cl_rel, le_eD, le_z1, le_ex, cl_body, cl_round, cl_blk, cl_call.
  CIC dependence: none.
-/
import found.Pnp3582
import found.Pnp2418
import lib.Semi
namespace Found.Pnp3588
set_option autoImplicit false
open Found.Pnp20 (Ins move)
open Found.Pnp21 (shift)
open Found.Pnp67 (relocP)
open Found.Owf127 (maxR)
open Found.Owf169 (clrA rng)
open Found.Pnp2367 (closedB insB)
open Found.Pnp2404 (closed_app closed_mono closed_shift le_ble)
open Found.Pnp3578 (eD)
open Found.Pnp3580 (bodyLD callAtD)
open Found.Pnp3581 (z1AD exAD roundAtD)
open Found.Pnp3582 (roundBlkD)
open Found.Pnp2360 (dupP)

/-- **a closed head followed by a closed rest.** -/
theorem cl_step (n e : Nat) (A B : List Ins) (hA : closedB e A = true) (hle : e <= n) (hB : closedB n B = true) :
    closedB n (A ++ B) = true :=
  closed_app n B hB A (closed_mono e n hle A hA)

theorem cl_move (k r s : Nat) : closedB (k + 5) ((move r s).map (shift k)) = true :=
  closed_shift 5 k (move r s) rfl

theorem cl_clr : forall (rs : List Nat) (o : Nat), closedB (o + rs.length) (clrA o rs) = true
  | [], _ => rfl
  | r :: rs, o => by
    have e : o + (rs.length + 1) = o + 1 + rs.length := (Nat.add_assoc o rs.length 1).symm.trans (Nat.add_right_comm o rs.length 1)
    have h1 : o + 1 <= o + 1 + rs.length := Nat.le_add_right _ _
    have h0 : o <= o + 1 + rs.length := Nat.le_trans (Nat.le_succ o) h1
    show (insB (o + (rs.length + 1)) (Ins.pop r (o + 1) o o) && closedB (o + (rs.length + 1)) (clrA (o + 1) rs)) = true
    rw [e, cl_clr rs (o + 1)]
    show ((Nat.ble (o + 1) (o + 1 + rs.length) && (Nat.ble o (o + 1 + rs.length) && Nat.ble o (o + 1 + rs.length))) && true) = true
    rw [le_ble _ _ h1, le_ble _ _ h0]
    rfl

theorem cl_rel (z s : Nat) (F : List Ins) (hF : closedB F.length F = true) :
    closedB (z + 11 + F.length) ((relocP s F).map (shift (z + 11))) = true :=
  closed_shift F.length (z + 11) (relocP s F) (Found.Pnp2418.reloc_closed F.length s F hF)

theorem le_eD (z : Nat) (F : List Ins) : z + 11 <= eD z F :=
  Nat.le.intro (k := F.length + 10 + (maxR F + 17 + 1)) (by show z + 11 + (F.length + 10 + (maxR F + 17 + 1)) = z + 11 + F.length + 10 + (maxR F + 17 + 1); lib_nat)

theorem ar1 (z A M : Nat) : z + 5 + (A + M + 45) = z + 11 + A + 10 + (M + 17 + 1) + 11 := by lib_nat
theorem ar2 (z A M : Nat) : z + 5 + 5 + (A + M + 40) = z + 11 + A + 10 + (M + 17 + 1) + 11 := by lib_nat
theorem ar3 (z A M : Nat) : z + 11 + A + (M + 39) = z + 11 + A + 10 + (M + 17 + 1) + 11 := by lib_nat
theorem ar4 (z A M : Nat) : z + 11 + A + 5 + (M + 34) = z + 11 + A + 10 + (M + 17 + 1) + 11 := by lib_nat
theorem ar5 (z A M : Nat) : z + 11 + A + 5 + 5 + (M + 29) = z + 11 + A + 10 + (M + 17 + 1) + 11 := by lib_nat
theorem ar6 (z A M : Nat) : z + 11 + A + 10 + (M + 17 + 1) + 11 = z + 11 + A + 10 + (M + 17 + 1) + 11 := rfl
theorem ar7 (E : Nat) : E + 5 + 6 = E + 11 := by lib_nat
theorem ar8 (E : Nat) : E + 5 + 5 + 1 = E + 11 := by lib_nat

/-- **the body block with no clock is closed at its end.** -/
theorem cl_body (o z s S T C Tc U : Nat) (F : List Ins) (b : Bool) (hF : closedB F.length F = true)
    (ho : o <= eD z F + 11) : closedB (eD z F + 11) (bodyLD o z s S T C Tc U F b) = true := by
  have eN : eD z F + 11 = z + 11 + F.length + 10 + (maxR F + 17 + 1) + 11 := rfl
  have hclr : closedB (z + 11 + F.length + 10 + (maxR F + 17 + 1)) (clrA (z + 11 + F.length + 10) (C :: rng s (maxR F + 17))) = true := by
    have a := cl_clr (C :: rng s (maxR F + 17)) (z + 11 + F.length + 10)
    have l : (C :: rng s (maxR F + 17)).length = maxR F + 17 + 1 := congrArg Nat.succ (Found.Owf169.rng_len s _)
    rw [l] at a
    exact a
  have t9 : closedB (eD z F + 11) ((move T S).map (shift (eD z F + 5)) ++ [Ins.jmp o]) = true :=
    cl_step _ _ _ _ (cl_move (eD z F + 5) T S) (Nat.le.intro (ar8 (eD z F)))
      (Found.Pnp2418.cl_jmp _ o ho [] rfl)
  have t8 : closedB (eD z F + 11) ((move U T).map (shift (eD z F)) ++ ((move T S).map (shift (eD z F + 5)) ++ [Ins.jmp o])) = true :=
    cl_step _ _ _ _ (cl_move (eD z F) U T) (Nat.le.intro (ar7 (eD z F))) t9
  have t7 := cl_step _ _ _ _ hclr (Nat.le.intro (k := 11) eN.symm) t8
  have t6 := cl_step _ _ _ _ (cl_move (z + 11 + F.length + 5) Tc U) (Nat.le.intro (ar5 z F.length (maxR F))) t7
  have t5 := cl_step _ _ _ _ (cl_move (z + 11 + F.length) (16 + s) Tc) (Nat.le.intro (ar4 z F.length (maxR F))) t6
  have t4 := cl_step _ _ _ _ (cl_rel z s F hF) (Nat.le.intro (ar3 z F.length (maxR F))) t5
  have t3 := Found.Pnp2418.cl_push _ (13 + s) b _ t4
  have t2 := cl_step _ _ _ _ (cl_move (z + 5) T (13 + s)) (Nat.le.intro (ar2 z F.length (maxR F))) t3
  exact cl_step _ _ _ _ (cl_move z S T) (Nat.le.intro (ar1 z F.length (maxR F))) t2

/-- **the round with no clock is closed at its exit.** -/
theorem le_z1 (o : Nat) (F : List Ins) : o + 1 <= z1AD o F :=
  Nat.le_trans (Nat.le_add_right (o + 1) 11) (Nat.le_trans (le_eD (o + 1) F) (Nat.le_add_right _ 11))

theorem le_ex (o : Nat) (F : List Ins) : z1AD o F <= exAD o F :=
  Nat.le_trans (Nat.le_add_right _ 11) (Nat.le_trans (le_eD (z1AD o F) F) (Nat.le_add_right _ 11))

theorem cl_round (o s S T C Tc U Tb : Nat) (F : List Ins) (hF : closedB F.length F = true) :
    closedB (exAD o F) (roundAtD o s S T C Tc U Tb F) = true := by
  have hz : z1AD o F <= exAD o F := le_ex o F
  have ho1 : o + 1 <= z1AD o F := le_z1 o F
  have ho : o <= z1AD o F := Nat.le_trans (Nat.le_succ o) ho1
  have b1 := cl_body o (o + 1) s S T C Tc U F false hF ho
  have b2 := cl_body o (z1AD o F) s S T C Tc U F true hF (Nat.le_trans ho hz)
  have t := cl_step (exAD o F) (z1AD o F) _ _ b1 hz b2
  show (insB (exAD o F) (Ins.pop Tb (exAD o F) (o + 1) (z1AD o F)) &&
    closedB (exAD o F) (bodyLD o (o + 1) s S T C Tc U F false ++ bodyLD o (z1AD o F) s S T C Tc U F true)) = true
  rw [t]
  show ((Nat.ble (exAD o F) (exAD o F) && (Nat.ble (o + 1) (exAD o F) && Nat.ble (z1AD o F) (exAD o F))) && true) = true
  rw [le_ble _ _ (Nat.le_refl _), le_ble _ _ (Nat.le_trans ho1 hz), le_ble _ _ hz]
  rfl

/-- **the copy-and-round block with no clock is closed at its exit.** -/
theorem cl_blk (o Tsrc T1 T2 s S T C Tc U Tb : Nat) (F : List Ins) (hF : closedB F.length F = true) :
    closedB (exAD (o + 17) F) (roundBlkD o Tsrc T1 T2 s S T C Tc U Tb F) = true := by
  have hz : o + 17 <= exAD (o + 17) F := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (le_z1 (o + 17) F) (le_ex (o + 17) F))
  exact cl_step _ (o + 17) _ _ (closed_shift 17 o (dupP Tsrc Tb T1 T2) rfl) hz (cl_round (o + 17) s S T C Tc U Tb F hF)

/-- **the call block with no clock is closed at its end.** -/
theorem cl_call (z s S T C Tc U : Nat) (F : List Ins) (hF : closedB F.length F = true) :
    closedB (eD z F + 11) (callAtD z s S T C Tc U F) = true :=
  cl_body (eD z F + 11) z s S T C Tc U F false hF (Nat.le_refl _)

end Found.Pnp3588

#print axioms Found.Pnp3588.cl_step
#print axioms Found.Pnp3588.cl_move
#print axioms Found.Pnp3588.cl_clr
#print axioms Found.Pnp3588.cl_rel
#print axioms Found.Pnp3588.le_eD
#print axioms Found.Pnp3588.ar1
#print axioms Found.Pnp3588.ar2
#print axioms Found.Pnp3588.ar3
#print axioms Found.Pnp3588.ar4
#print axioms Found.Pnp3588.ar5
#print axioms Found.Pnp3588.ar6
#print axioms Found.Pnp3588.ar7
#print axioms Found.Pnp3588.ar8
#print axioms Found.Pnp3588.cl_body
#print axioms Found.Pnp3588.le_z1
#print axioms Found.Pnp3588.le_ex
#print axioms Found.Pnp3588.cl_round
#print axioms Found.Pnp3588.cl_blk
#print axioms Found.Pnp3588.cl_call
