/-
  T330 piece 574. found/Pnp574 -- counting free variables (route W, algorithmic side: the measure
  that makes the rounds of Pnp572.procQ stop).

  nfree rho n is the number of variables below n left free by rho. Extending a restriction does
  not raise it (nfree_mono), fixing one more variable below n lowers it (nfree_lt), and when it is
  0 every variable below n is fixed (nfree_zero).
    * fr, nfree; fr_le, add_zero_eq, nfree_mono, nfree_lt, nfree_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp573
import lib.Semi

namespace Found.Pnp574

open Found.Pnp335 (Ext)

def fr : Option Bool -> Nat
  | none => 1
  | some true => 0
  | some false => 0

/-- The number of variables below n left free by rho. -/
def nfree (rho : Nat -> Option Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => nfree rho n + fr (rho n)

theorem fr_le : forall o : Option Bool, fr o <= 1
  | none => Nat.le_refl 1
  | some true => Nat.zero_le 1
  | some false => Nat.zero_le 1

theorem fr_some : forall b : Bool, fr (some b) = 0
  | true => rfl
  | false => rfl

theorem fr_mono (o1 o2 : Option Bool) (h : forall b, o1 = some b -> o2 = some b) : fr o2 <= fr o1 := by
  cases o1 with
  | none => exact fr_le o2
  | some b =>
    rw [h b rfl, fr_some b]
    exact Nat.zero_le _

theorem nfree_mono (rho sigma : Nat -> Option Bool) (he : Ext rho sigma) : forall n, nfree sigma n <= nfree rho n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (nfree_mono rho sigma he n) (fr_mono (rho n) (sigma n) (fun b h => he n b h))

theorem e0 (a f : Nat) : a + f + 1 = (a + 1) + f := by lib_nat

theorem nfree_lt (rho sigma : Nat -> Option Bool) (he : Ext rho sigma) (v : Nat) (b : Bool)
    (h1 : rho v = none) (h2 : sigma v = some b) : forall n, v < n -> nfree sigma n + 1 <= nfree rho n
  | 0, hv => absurd hv (Nat.not_lt_zero v)
  | n + 1, hv => by
    cases Nat.lt_or_ge v n with
    | inl hlt =>
      have ih := nfree_lt rho sigma he v b h1 h2 n hlt
      have hf := fr_mono (rho n) (sigma n) (fun c h => he n c h)
      show nfree sigma n + fr (sigma n) + 1 <= nfree rho n + fr (rho n)
      have e : nfree sigma n + fr (sigma n) + 1 = (nfree sigma n + 1) + fr (sigma n) :=
        e0 (nfree sigma n) (fr (sigma n))
      rw [e]
      exact Nat.add_le_add ih hf
    | inr hge =>
      have ev : v = n := Nat.le_antisymm (Nat.le_of_lt_succ hv) hge
      rw [ev] at h1 h2
      show nfree sigma n + fr (sigma n) + 1 <= nfree rho n + fr (rho n)
      rw [h1, h2, fr_some b]
      exact Nat.succ_le_succ (nfree_mono rho sigma he n)

theorem add_zero_eq (a b : Nat) (h : a + b = 0) : a = 0 /\ b = 0 := by
  cases b with
  | zero => exact ⟨h, rfl⟩
  | succ b => exact Nat.noConfusion h

theorem nfree_zero (rho : Nat -> Option Bool) : forall n, nfree rho n = 0 -> forall u, u < n -> rho u = none -> False
  | 0, _, u, hu, _ => absurd hu (Nat.not_lt_zero u)
  | n + 1, h, u, hu, hn => by
    have h' := add_zero_eq (nfree rho n) (fr (rho n)) h
    cases Nat.lt_or_ge u n with
    | inl hlt => exact nfree_zero rho n h'.1 u hlt hn
    | inr hge =>
      have eu : u = n := Nat.le_antisymm (Nat.le_of_lt_succ hu) hge
      rw [eu] at hn
      have h2 := h'.2
      rw [hn] at h2
      exact Nat.noConfusion h2

end Found.Pnp574

#print axioms Found.Pnp574.fr_le
#print axioms Found.Pnp574.fr_some
#print axioms Found.Pnp574.fr_mono
#print axioms Found.Pnp574.nfree_mono
#print axioms Found.Pnp574.e0
#print axioms Found.Pnp574.nfree_lt
#print axioms Found.Pnp574.add_zero_eq
#print axioms Found.Pnp574.nfree_zero
