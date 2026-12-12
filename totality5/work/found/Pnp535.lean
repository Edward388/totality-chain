/-
  T330 piece 535. found/Pnp535 -- division with remainder by structural recursion (route W,
  algorithmic side: the parameters of the counting algorithm, L n = floor(n / c) stars per level and
  the blocks of k + 2 stars at the last level).

  dm c n = (q, r) is computed by counting up to n with a running remainder; for c >= 1
      n = c * q + r,  r < c                                                       (dm_spec).
  Hence c * dv c n <= n (dv_le) and c * m <= n implies m <= dv c n (dv_ge).
    * dmStep, dm, dv, md, dm_spec, dv_le, dv_ge.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp534

namespace Found.Pnp535

/-- Quotient and remainder of n by c. -/
def dmStep (p : Nat × Nat) : Bool -> Nat × Nat
  | true => (p.1 + 1, 0)
  | false => (p.1, p.2 + 1)

def dm (c : Nat) : Nat -> Nat × Nat
  | 0 => (0, 0)
  | n + 1 => dmStep (dm c n) (Nat.beq ((dm c n).2 + 1) c)

def dv (c n : Nat) : Nat := (dm c n).1
def md (c n : Nat) : Nat := (dm c n).2

theorem dm_spec (c : Nat) (hc : 1 <= c) : forall n : Nat, n = c * (dm c n).1 + (dm c n).2 /\ (dm c n).2 < c
  | 0 => ⟨(Nat.mul_zero c).symm, hc⟩
  | n + 1 => by
    have ⟨ih1, ih2⟩ := dm_spec c hc n
    show n + 1 = c * (dmStep (dm c n) (Nat.beq ((dm c n).2 + 1) c)).1 +
        (dmStep (dm c n) (Nat.beq ((dm c n).2 + 1) c)).2 /\
      (dmStep (dm c n) (Nat.beq ((dm c n).2 + 1) c)).2 < c
    cases e : Nat.beq ((dm c n).2 + 1) c with
    | true =>
      have ec : (dm c n).2 + 1 = c := Found.Pnp329.beq_eq _ _ e
      refine ⟨?_, hc⟩
      show n + 1 = c * (dm c n).1 + c
      refine (congrArg (fun x => x + 1) ih1).trans ?_
      show c * (dm c n).1 + (dm c n).2 + 1 = c * (dm c n).1 + c
      rw [Nat.add_assoc, ec]
    | false =>
      refine ⟨?_, ?_⟩
      · show n + 1 = c * (dm c n).1 + ((dm c n).2 + 1)
        exact congrArg (fun x => x + 1) ih1
      · show (dm c n).2 + 1 < c
        cases Nat.lt_or_ge ((dm c n).2 + 1) c with
        | inl h => exact h
        | inr h =>
          have eq : (dm c n).2 + 1 = c := Nat.le_antisymm ih2 h
          rw [eq, Found.Pnp115.beq_self] at e
          cases e

theorem dv_le (c : Nat) (hc : 1 <= c) (n : Nat) : c * dv c n <= n := by
  have h := (dm_spec c hc n).1
  show c * (dm c n).1 <= n
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h.symm)

theorem dv_ge (c : Nat) (hc : 1 <= c) (n m : Nat) (h : c * m <= n) : m <= dv c n := by
  have ⟨h1, h2⟩ := dm_spec c hc n
  cases Nat.lt_or_ge (dv c n) m with
  | inr g => exact g
  | inl g =>
    have g2 : c * (dm c n).1 + c <= c * m := Nat.mul_le_mul_left c g
    have g3 : n < c * (dm c n).1 + c := Nat.lt_of_le_of_lt (Nat.le_of_eq h1) (Nat.add_lt_add_left h2 _)
    exact absurd (Nat.le_trans g2 h) (Nat.not_le_of_gt g3)

end Found.Pnp535

#print axioms Found.Pnp535.dm_spec
#print axioms Found.Pnp535.dv_le
#print axioms Found.Pnp535.dv_ge
