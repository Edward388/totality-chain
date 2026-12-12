/-
  bsd/Genocchi3.lean — T39 cycle 82: Genocchi family, piece (3): the classes of E' : y² = x³ + 4(pq)²x that
  contain p (d = p, 2p, pq, 2pq; those with q are the same with p and q exchanged).

  Lean 4 core plus bsd/CongruentDescent (neg1_nonres, nonres_dv, shift_neg, dv_sq, cancel_square), lib/Semi.
  p = 4n + 3 prime:
    sum2sq     p ∣ X² + Y²  ⇒  p ∣ X and p ∣ Y                  ((−1 | p) = −1)
    core       p ∣ K·(M⁴ + (Ze²)²), p ∤ K, p ∤ Z  ⇒  p ∣ M and p ∣ e
    class_p    N² = pM⁴ + 4pq²e⁴        ⇒ p ∣ M, p ∣ e   (p ∤ 2q)
    class_2p   N² = 2pM⁴ + 2pq²e⁴       ⇒ p ∣ M, p ∣ e
    class_pq   N² = pqM⁴ + 4pqe⁴        ⇒ p ∣ M, p ∣ e
    class_2pq  N² = 2pqM⁴ + 2pqe⁴       ⇒ p ∣ M, p ∣ e
-/
import bsd.CongruentDescent
import lib.Semi

namespace Genocchi3
open FTAChain FrobChain QRChain ESChain BSDChain CongruentDescent

theorem sum2sq (n X Y : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1))
    (e : rem ((n + n + 1) + (n + n + 1) + 1) (X * X + Y * Y) = 0) :
    Dv ((n + n + 1) + (n + n + 1) + 1) X ∧ Dv ((n + n + 1) + (n + n + 1) + 1) Y := by
  have s := shift_neg (n + n + 1) (X * X) (Y * Y) e
  have hY := nonres_dv (n + n + 1) hp _ X Y (neg1_nonres n hp) s
  refine ⟨?_, hY⟩
  apply dv_sq _ X hp
  apply dv_of_rem_zero
  rw [s]
  exact rem_zero_of_dv _ _ (dv_mul_left _ _ _ (dv_mul_left _ _ _ hY))

theorem core (n K Z M e : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1))
    (hK : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) K) (hZ : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) Z)
    (h : Dv ((n + n + 1) + (n + n + 1) + 1) (K * ((M * M) * (M * M) + (Z * (e * e)) * (Z * (e * e))))) :
    Dv ((n + n + 1) + (n + n + 1) + 1) M ∧ Dv ((n + n + 1) + (n + n + 1) + 1) e := by
  have h2 : Dv ((n + n + 1) + (n + n + 1) + 1) ((M * M) * (M * M) + (Z * (e * e)) * (Z * (e * e))) :=
    match euclid _ _ _ hp h with
    | Or.inl d => absurd d hK
    | Or.inr d => d
  have ⟨a, b⟩ := sum2sq n _ _ hp (rem_zero_of_dv _ _ h2)
  refine ⟨dv_sq _ M hp a, ?_⟩
  cases euclid _ _ _ hp b with
  | inl d => exact absurd d hZ
  | inr d => exact dv_sq _ e hp d

/-- From N² = P·Y to P ∣ Y. -/
theorem dv_of_sq_eq (n N Y : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1))
    (e : N * N = ((n + n + 1) + (n + n + 1) + 1) * Y) : Dv ((n + n + 1) + (n + n + 1) + 1) Y := by
  have hN : Dv ((n + n + 1) + (n + n + 1) + 1) N := dv_sq _ N hp ⟨Y, by rw [e, nmul_comm]⟩
  have ⟨c, hc⟩ := cancel_square _ N Y (Nat.zero_lt_succ _) hN e
  exact ⟨c * c, by rw [← hc, nmul_comm]⟩

theorem one_nd (n : Nat) : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) 1 :=
  fun d => not_dv_of_lt _ 1 Nat.zero_lt_one (Nat.succ_lt_succ (Nat.zero_lt_succ _)) d

theorem class_p (n q N M e : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1))
    (h2 : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) 2) (hq : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) q)
    (eq : N * N = ((n + n + 1) + (n + n + 1) + 1) * (M * M * (M * M))
      + 4 * ((n + n + 1) + (n + n + 1) + 1) * (q * q) * (e * e * (e * e))) :
    Dv ((n + n + 1) + (n + n + 1) + 1) M ∧ Dv ((n + n + 1) + (n + n + 1) + 1) e := by
  have key : ∀ P : Nat, P * (M * M * (M * M)) + 4 * P * (q * q) * (e * e * (e * e))
      = P * ((1) * ((M * M) * (M * M) + ((2 * q) * (e * e)) * ((2 * q) * (e * e)))) := fun P => by lib_nat
  rw [key] at eq
  exact core n (1) (2 * q) M e hp (one_nd n) (fun d => (euclid _ _ _ hp d).elim h2 hq) (dv_of_sq_eq n N _ hp eq)

theorem class_2p (n q N M e : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1))
    (h2 : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) 2) (hq : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) q)
    (eq : N * N = 2 * ((n + n + 1) + (n + n + 1) + 1) * (M * M * (M * M))
      + 2 * ((n + n + 1) + (n + n + 1) + 1) * (q * q) * (e * e * (e * e))) :
    Dv ((n + n + 1) + (n + n + 1) + 1) M ∧ Dv ((n + n + 1) + (n + n + 1) + 1) e := by
  have key : ∀ P : Nat, 2 * P * (M * M * (M * M)) + 2 * P * (q * q) * (e * e * (e * e))
      = P * ((2) * ((M * M) * (M * M) + ((q) * (e * e)) * ((q) * (e * e)))) := fun P => by lib_nat
  rw [key] at eq
  exact core n (2) (q) M e hp h2 hq (dv_of_sq_eq n N _ hp eq)

theorem class_pq (n q N M e : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1))
    (h2 : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) 2) (hq : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) q)
    (eq : N * N = ((n + n + 1) + (n + n + 1) + 1) * q * (M * M * (M * M))
      + 4 * ((n + n + 1) + (n + n + 1) + 1) * q * (e * e * (e * e))) :
    Dv ((n + n + 1) + (n + n + 1) + 1) M ∧ Dv ((n + n + 1) + (n + n + 1) + 1) e := by
  have key : ∀ P : Nat, P * q * (M * M * (M * M)) + 4 * P * q * (e * e * (e * e))
      = P * ((q) * ((M * M) * (M * M) + ((2) * (e * e)) * ((2) * (e * e)))) := fun P => by lib_nat
  rw [key] at eq
  exact core n (q) (2) M e hp hq h2 (dv_of_sq_eq n N _ hp eq)

theorem class_2pq (n q N M e : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1))
    (h2 : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) 2) (hq : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) q)
    (eq : N * N = 2 * ((n + n + 1) + (n + n + 1) + 1) * q * (M * M * (M * M))
      + 2 * ((n + n + 1) + (n + n + 1) + 1) * q * (e * e * (e * e))) :
    Dv ((n + n + 1) + (n + n + 1) + 1) M ∧ Dv ((n + n + 1) + (n + n + 1) + 1) e := by
  have key : ∀ P : Nat, 2 * P * q * (M * M * (M * M)) + 2 * P * q * (e * e * (e * e))
      = P * ((2 * q) * ((M * M) * (M * M) + ((1) * (e * e)) * ((1) * (e * e)))) := fun P => by lib_nat
  rw [key] at eq
  exact core n (2 * q) (1) M e hp (fun d => (euclid _ _ _ hp d).elim h2 hq) (one_nd n) (dv_of_sq_eq n N _ hp eq)


end Genocchi3

#print axioms Genocchi3.sum2sq
#print axioms Genocchi3.core
#print axioms Genocchi3.dv_of_sq_eq
#print axioms Genocchi3.one_nd
#print axioms Genocchi3.class_p
#print axioms Genocchi3.class_2p
#print axioms Genocchi3.class_pq
#print axioms Genocchi3.class_2pq
