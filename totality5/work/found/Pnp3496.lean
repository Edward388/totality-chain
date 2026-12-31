/-
  T330 piece 3496. found/Pnp3496 -- S5 w5_np, step 3: W5-STCONN is in P_RM and in NP_RM.
  The fold step hS of Pnp3495 is one program: its neighbourhood pF is a cut of tuple fields and constants
  (cf_pF), each of its 20 output bits is a constant-table lookup (Pnp271.cf_look, look_val) and the bits are joined
  (cf_rowO) and cut (cf_hS). The fold over the input with the constant start code and the 20-bit context is a
  program (Pnp2185.cf_foldC, cf_fin), and one more table lookup reads the acceptance bit. So [W5L z] is one program
  (bf_w5): W5L is in P_RM (w5_p, Pnp1062.inP_bf) and hence in NP_RM (w5_np, Pnp262.p_sub_np).
    * cf_pF, cf_bitT, cf_rowO, cf_hS, a0, cf_fin, bf_w5, w5_p, w5_np.
  CIC dependence: none.
-/
import found.Pnp3495
namespace Found.Pnp3496
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp2181 (fldT sEkT cf_fldT cf_sEkT)
open Found.Pnp3493 (W5L)
open Found.Pnp3495 (enS dT pF hS rowO fz len_pF hS_le fin_val acc_fin fin_len dA)

theorem cf_pF : CompF (fun _ => True) pF :=
  Found.Owf275.cf_tk2 _ (fun _ => tr 21) _ (Found.Pnp253.trk _ 21)
    (Found.Owf274.cf_app2 _ _ _ (cf_fldT 1)
      (Found.Owf274.cf_app2 _ _ _ (cf_sEkT 2) (Found.Pnp271.cf_const _ (fz 21))))
    (fun _ => 21) (fun _ _ => rfl)

/-- one output bit of the step table. -/
theorem cf_bitT (j : Nat) (hj : j < 20) : CompF (fun _ => True) (fun s => [dT (pF s) j]) :=
  cf_ext _ _ _ (Found.Pnp271.cf_look dT 21 20 (fun _ => True) pF (fun _ => j) cf_pF (Found.Pnp253.trk _ j)
    (fun s _ => len_pF s))
    (fun s _ => (Found.Pnp271.look_val dT 21 20 (pF s) (len_pF s) j hj).symm)

theorem cf_rowO : forall (m i : Nat), i + m <= 20 -> CompF (fun _ => True) (fun s => rowO (fun j => dT (pF s) j) i m)
  | 0, _, _ => Found.Owf222.cf_nil _
  | m + 1, i, h => by
    have hi : i < 20 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.succ_le_succ (Nat.le_add_right i m))) h
    have h' : i + 1 + m <= 20 := by
      have e : i + 1 + m = i + (m + 1) := by lib_nat
      rw [e]; exact h
    exact cf_ext _ _ _ (Found.Owf274.cf_app2 _ _ _ (cf_bitT i hi) (cf_rowO m (i + 1) h')) (fun _ _ => rfl)

theorem cf_hS : CompF (fun _ => True) hS :=
  Found.Owf275.cf_tk2 _ (fun s => tr (fldT 0 s).length) _ (Found.Pnp1023.cf_lenOf _ (fldT 0) (cf_fldT 0))
    (cf_rowO 20 0 (Nat.le_of_eq (Nat.zero_add 20))) (fun s => (fldT 0 s).length) (fun _ _ => rfl)

/-- the start code. -/
def a0 : List Bool := enS (Found.Pnp3494.inv (fun _ => false) 0)

/-- **the final state code is one program.** -/
theorem cf_fin : CompF (fun _ => True) (fun z => enS (Found.Pnp3494.inv (Found.Pnp191.asg z) z.length)) := by
  have c := Found.Pnp2185.cf_foldC (fun _ => True) hS cf_hS hS_le (fun _ => a0) (fun z => z) (fun _ => fz 20)
    (Found.Pnp271.cf_const _ a0) (Found.Owf219.cf_id _) (Found.Pnp271.cf_const _ (fz 20)) (.add .x (.c 20))
    (fun _ _ => Nat.le_refl 20) (fun z _ => by rw [Found.Pnp3495.len_fz]; exact Nat.le_refl _)
  exact cf_ext _ _ _ c (fun z _ => (fin_val z).symm)

/-- **[W5L z] is one program.** -/
theorem bf_w5 : Found.Pnp1010.BF (fun _ => True) W5L :=
  cf_ext _ _ _ (Found.Pnp271.cf_look dA 20 1 (fun _ => True) _ (fun _ => 0) cf_fin (Found.Pnp253.trk _ 0)
    (fun z _ => fin_len z))
    (fun z _ => by
      rw [Found.Pnp271.look_val dA 20 1 _ (fin_len z) 0 (Nat.zero_lt_succ 0), acc_fin])

/-- **W5-STCONN is in P_RM.** -/
theorem w5_p : Found.Owf4.InPrm W5L := Found.Pnp1062.inP_bf W5L bf_w5

/-- **W5-STCONN is in NP_RM.** -/
theorem w5_np : Found.Owf4.InNPrm W5L := Found.Pnp262.p_sub_np W5L w5_p

end Found.Pnp3496

#print axioms Found.Pnp3496.cf_pF
#print axioms Found.Pnp3496.cf_bitT
#print axioms Found.Pnp3496.cf_rowO
#print axioms Found.Pnp3496.cf_hS
#print axioms Found.Pnp3496.cf_fin
#print axioms Found.Pnp3496.bf_w5
#print axioms Found.Pnp3496.w5_p
#print axioms Found.Pnp3496.w5_np
