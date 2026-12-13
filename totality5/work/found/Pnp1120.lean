/-
  T330 piece 1120. found/Pnp1120 -- each level and its co-level sit inside the middle class one
  level up (route (a)-3: a language whose complement is at level k is at level k + 1, with the
  empty witness and the test x |-> not (not L) (first part of enc x y); a language at level k is
  at co-level k + 1 by the same with L and its complement exchanged; with Pnp1089 sig_lift both
  give DeltaK (k + 1)).

  pi_sig, sig_pi, sig_delta, pi_delta.
    * pi_sig, sig_pi, sig_delta, pi_delta.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1117
import found.Pnp1089

namespace Found.Pnp1120

open Found.Pnp3 (PE)
open Found.Pnp914 (SigK)
open Found.Pnp1086 (sigK_congr sigK_fET)
open Found.Pnp1117 (PiK DeltaK)

theorem pi_sig (k : Nat) (L : List Bool -> Bool) (h : PiK k L) : SigK (k + 1) L :=
  ⟨fun u => !(L (Found.Pnp261.fET u)), .c 0, sigK_fET k _ h, fun x => by
    constructor
    · intro hx
      refine ⟨[], Nat.zero_le _, ?_⟩
      show (!(!(L (Found.Pnp261.fET (Found.Pnp4.enc x []))))) = true
      rw [Found.Pnp261.fET_enc, hx]
      rfl
    · intro ⟨y, _, hy⟩
      have e : (!(!(L (Found.Pnp261.fET (Found.Pnp4.enc x y))))) = true := hy
      rw [Found.Pnp261.fET_enc] at e
      cases hL : L x with
      | true => rfl
      | false => rw [hL] at e; exact Bool.noConfusion e⟩

theorem nn (b : Bool) : (!(!b)) = b := by cases b <;> rfl

theorem sig_pi (k : Nat) (L : List Bool -> Bool) (h : SigK k L) : PiK (k + 1) L :=
  pi_sig k (fun x => !(L x)) (sigK_congr k _ _ h (fun x => (nn (L x)).symm))

theorem sig_delta (k : Nat) (L : List Bool -> Bool) (h : SigK k L) : DeltaK (k + 1) L :=
  ⟨Found.Pnp1089.sig_lift k L h, sig_pi k L h⟩

theorem pi_delta (k : Nat) (L : List Bool -> Bool) (h : PiK k L) : DeltaK (k + 1) L :=
  ⟨pi_sig k L h, Found.Pnp1089.sig_lift k _ h⟩

end Found.Pnp1120

#print axioms Found.Pnp1120.pi_sig
#print axioms Found.Pnp1120.nn
#print axioms Found.Pnp1120.sig_pi
#print axioms Found.Pnp1120.sig_delta
#print axioms Found.Pnp1120.pi_delta
