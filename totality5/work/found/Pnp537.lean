/-
  T330 piece 537. found/Pnp537 -- the leaf bounds along the calls and the stars of the last level
  for the concrete parameters (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012,
  Section 3).

  Mu M N k i iterates the leaf bound update Pnp501.nb with N in place of the number of stars; it is
  increasing (mu_le) and bounds the leaf bounds of all calls on at most N variables, so
  Pnp536.Bnd holds with Mb = Mu M N k T (bnd_of). With L n = dv c n the last level has at least m
  stars when c^(t+1) m <= n (li_ge).
    * Mu, nb_ge, mu_le, bnd_of, a8, li_ge.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp536

namespace Found.Pnp537

open Found.Pnp501 (nb nb_mono)
open Found.Pnp528 (Li)
open Found.Pnp535 (dv dv_ge)
open Found.Pnp536 (Bnd dv_le_n)

/-- The leaf bound after i levels with N stars at every level. -/
def Mu (M N k : Nat) : Nat -> Nat
  | 0 => M
  | i + 1 => nb (Mu M N k i) N k

theorem nb_ge (M P k : Nat) : M <= nb M P k :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one M).symm) (Nat.mul_le_mul_left M (Nat.succ_le_succ (Nat.zero_le _)))

theorem mu_le (M N k i : Nat) : forall j : Nat, i <= j -> Mu M N k i <= Mu M N k j
  | 0, h => by
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact absurd h (Nat.not_succ_le_zero i)
  | j + 1, h => by
    cases Nat.lt_or_ge i (j + 1) with
    | inl hl => exact Nat.le_trans (mu_le M N k i j (Nat.le_of_lt_succ hl)) (nb_ge _ N k)
    | inr hg => rw [Nat.le_antisymm h hg]; exact Nat.le_refl _

/-- The leaf bounds along the calls stay below Mu M N k T. -/
theorem bnd_of (c k M0 N T : Nat) (hc : 1 <= c) : forall (s n M j : Nat), n <= N -> M <= Mu M0 N k j ->
    j + s <= T -> Bnd c k (Mu M0 N k T) s n M
  | 0, _, _, j, _, hM, hj => Nat.le_trans hM (mu_le M0 N k j T hj)
  | s + 1, n, M, j, hn, hM, hj => by
    refine ⟨Nat.le_trans hM (mu_le M0 N k j T (Nat.le_trans (Nat.le_add_right j (s + 1)) hj)), ?_⟩
    refine bnd_of c k M0 N T hc s (dv c n) (nb M (dv c n) k) (j + 1)
      (Nat.le_trans (dv_le_n c hc n) hn)
      (nb_mono _ _ _ _ k hM (Nat.le_trans (dv_le_n c hc n) hn)) ?_
    rw [Nat.add_right_comm]
    exact hj

theorem a8 (c P m : Nat) : c * (P * m) = P * c * m := by lib_nat

/-- The last level has at least m stars. -/
theorem li_ge (c : Nat) (hc : 1 <= c) : forall (t n m : Nat), c ^ (t + 1) * m <= n -> m <= Li (dv c) t n
  | 0, n, m, h => dv_ge c hc n m (by
      have e : c ^ (0 + 1) * m = c * m := by show 1 * c * m = c * m; rw [Nat.one_mul]
      rw [e] at h
      exact h)
  | t + 1, n, m, h =>
    li_ge c hc t (dv c n) m (dv_ge c hc n (c ^ (t + 1) * m) (by
      rw [a8]
      exact h))

end Found.Pnp537

#print axioms Found.Pnp537.nb_ge
#print axioms Found.Pnp537.mu_le
#print axioms Found.Pnp537.bnd_of
#print axioms Found.Pnp537.a8
#print axioms Found.Pnp537.li_ge
