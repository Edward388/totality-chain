/-
  T330 piece 2698. found/Pnp2698 -- W53s: the Chinese remainder split of separation.
  The top gate of W53s reads the number of gates that are on, mod 6. By the Chinese remainder theorem for 6 = 2 * 3
  that number mod 6 is fixed by its values mod 2 and mod 3 (md6_eq; a finite check six_det). So a gate list fails to
  separate AND as soon as one input with a zero keeps the count of gates that are on both mod 2 and mod 3 (sep_crt).
  This splits the W53s attack into a parity part and a mod-3 part on the same input.
    * md2_of6, md3_of6, six_det, md6_eq, sep_crt.
  CIC dependence: none.
-/
import found.Pnp2683
import found.Pnp2659
namespace Found.Pnp2698
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Sep)

theorem six_q (q : Nat) : 6 * q = 2 * (3 * q) := by lib_nat
theorem six_q3 (q : Nat) : 6 * q = 3 * (2 * q) := by lib_nat

theorem md2_of6 (a : Nat) : md 2 (md 6 a) = md 2 a := by
  have e : md 6 a + 6 * LibMod.dv 6 a = a := ((LibMod.spec 6 a).trans (Nat.add_comm _ _)).symm
  calc md 2 (md 6 a) = md 2 (md 6 a + 2 * (3 * LibMod.dv 6 a)) := (LibMod.md_add_mul (Nat.zero_lt_succ 1) _ _).symm
    _ = md 2 a := by rw [<- six_q, e]

theorem md3_of6 (a : Nat) : md 3 (md 6 a) = md 3 a := by
  have e : md 6 a + 6 * LibMod.dv 6 a = a := ((LibMod.spec 6 a).trans (Nat.add_comm _ _)).symm
  calc md 3 (md 6 a) = md 3 (md 6 a + 3 * (2 * LibMod.dv 6 a)) := (LibMod.md_add_mul (Nat.zero_lt_succ 2) _ _).symm
    _ = md 3 a := by rw [<- six_q3, e]

theorem six_det (r s : Nat) (hr : r < 6) (hs : s < 6) (h2 : md 2 r = md 2 s) (h3 : md 3 r = md 3 s) : r = s := by
  obtain e|e|e|e|e|e := Found.Pnp2659.lt6 r hr <;> obtain f|f|f|f|f|f := Found.Pnp2659.lt6 s hs <;>
    (subst e; subst f; first
      | rfl
      | exact absurd h2 (Nat.ne_of_beq_eq_false rfl)
      | exact absurd h3 (Nat.ne_of_beq_eq_false rfl))

/-- **Mod 6 from mod 2 and mod 3.** -/
theorem md6_eq (a b : Nat) (h2 : md 2 a = md 2 b) (h3 : md 3 a = md 3 b) : md 6 a = md 6 b :=
  six_det _ _ (LibMod.md_lt (Nat.zero_lt_succ 5) a) (LibMod.md_lt (Nat.zero_lt_succ 5) b)
    (by rw [md2_of6, md2_of6]; exact h2) (by rw [md3_of6, md3_of6]; exact h3)

/-- **Separation fails once one input with a zero keeps the on-count mod 2 and mod 3.** -/
theorem sep_crt (N : Nat) (gs : List Gate) (x : Nat -> Bool) (k : Nat) (hk : k < N) (h0 : x k = false)
    (h2 : md 2 (cnt N x gs) = md 2 (cnt N (fun _ => true) gs))
    (h3 : md 3 (cnt N x gs) = md 3 (cnt N (fun _ => true) gs)) : Not (Sep N gs) :=
  fun hS => hS (fun _ => true) x (Found.Pnp2678.andB_one N) (Found.Pnp2683.andB_zero x N k hk h0)
    (md6_eq _ _ h2.symm h3.symm)

end Found.Pnp2698

#print axioms Found.Pnp2698.six_q
#print axioms Found.Pnp2698.six_q3
#print axioms Found.Pnp2698.md2_of6
#print axioms Found.Pnp2698.md3_of6
#print axioms Found.Pnp2698.six_det
#print axioms Found.Pnp2698.md6_eq
#print axioms Found.Pnp2698.sep_crt
