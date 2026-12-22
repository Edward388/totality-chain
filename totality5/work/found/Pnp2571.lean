/-
  T330 piece 2571. found/Pnp2571 -- W53 attack (d), step D4d: the greedy restriction is consistent.
  Same r steps as Pnp2570.iter_steps, keeping two invariants: the fixed variables are never free (Disj) and no
  variable is fixed to two values (Cons). Starting from no fixed pairs and all variables free, the final restriction
  is consistent and avoids the final free list (iter_cons).
    * Disj, Cons, cons_step, disj_step, iter_cons.
  CIC dependence: none.
-/
import found.Pnp2570
namespace Found.Pnp2571
set_option autoImplicit false
open Found.Pnp2567 (Tm)
open Found.Pnp2565 (ers ers_len ND)
open Found.Pnp2568 (cntL step_count cnt_next)
open Found.Pnp2570 (ers_sub ers_nd ers_not le_add conv_step)

def Disj (rho : List (Nat × Bool)) (Fr : List Nat) : Prop := forall q, List.Mem q rho -> Not (List.Mem q.1 Fr)
def Cons (rho : List (Nat × Bool)) : Prop := forall q1 q2, List.Mem q1 rho -> List.Mem q2 rho -> q1.1 = q2.1 -> q1.2 = q2.2

theorem cons_step (rho : List (Nat × Bool)) (Fr : List Nat) (j : Nat) (b : Bool) (hc : Cons rho) (hd : Disj rho Fr)
    (hj : List.Mem j Fr) : Cons ((j, b) :: rho) := fun q1 q2 h1 h2 e => by
  cases h1 with
  | head =>
    cases h2 with
    | head => rfl
    | tail _ m2 => exact absurd ((show j = q2.1 from e) ▸ hj) (hd q2 m2)
  | tail _ m1 =>
    cases h2 with
    | head => exact absurd ((show j = q1.1 from e.symm) ▸ hj) (hd q1 m1)
    | tail _ m2 => exact hc q1 q2 m1 m2 e

theorem disj_step (rho : List (Nat × Bool)) (Fr : List Nat) (j : Nat) (b : Bool) (hd : Disj rho Fr) (hnd : ND Fr) :
    Disj ((j, b) :: rho) (ers j Fr) := fun q hq => by
  cases hq with
  | head => exact ers_not j Fr hnd
  | tail _ m => exact fun h => hd q m (ers_sub j Fr q.1 h)

/-- **Consistent r greedy steps.** -/
theorem iter_cons (d Q F : Nat) (hQ : Q + (d + 1) = 2 * F) (Ts : List Tm) (f : Nat) : forall (r : Nat)
    (Fr : List Nat) (rho : List (Nat × Bool)), ND Fr -> Fr.length = f + r -> Fr.length ≤ F -> Cons rho -> Disj rho Fr ->
    exists rho' Fr', Fr'.length = f /\ ND Fr' /\ (forall i, List.Mem i Fr' -> List.Mem i Fr) /\ Cons rho' /\
      Disj rho' Fr' /\ (2 * F) ^ r * cntL d rho' Fr' Ts ≤ Q ^ r * cntL d rho Fr Ts
  | 0, Fr, rho, hnd, hl, _, hc, hd => ⟨rho, Fr, hl, hnd, fun _ h => h, hc, hd, by
      rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _⟩
  | r + 1, [], _, _, hl, _, _, _ => Nat.noConfusion hl
  | r + 1, j0 :: Fr0, rho, hnd, hl, hF, hc, hd => by
    obtain ⟨j, b, hj, hs⟩ := step_count d rho j0 Fr0 Ts
    have hlen : (ers j (j0 :: Fr0)).length = f + r := Nat.succ.inj ((ers_len j (j0 :: Fr0) hj).trans hl)
    have hnd1 := ers_nd j (j0 :: Fr0) hnd
    have hF1 : (ers j (j0 :: Fr0)).length ≤ F := by
      rw [hlen]; exact Nat.le_trans (Nat.le_add_right (f + r) 1) (show f + (r + 1) ≤ F from hl ▸ hF)
    obtain ⟨rho', Fr', h1, h2, h3, h4, h5, h6⟩ := iter_cons d Q F hQ Ts f r (ers j (j0 :: Fr0)) ((j, b) :: rho)
      hnd1 hlen hF1 (cons_step rho _ j b hc hd hj) (disj_step rho _ j b hd hnd)
    refine ⟨rho', Fr', h1, h2, fun i hi => ers_sub j _ i (h3 i hi), h4, h5, ?_⟩
    obtain ⟨e, he⟩ := le_add hF
    have hLle : cntL d ((j, b) :: rho) (ers j (j0 :: Fr0)) Ts ≤ cntL d rho (j0 :: Fr0) Ts :=
      Nat.le_trans (Nat.le_add_right _ _) (cnt_next d rho (j0 :: Fr0) j b Ts)
    have hQ' : Q + (d + 1) = 2 * ((Fr0.length + 1) + e) := by rw [hQ, he]; rfl
    have hc0 := conv_step d Q (Fr0.length + 1) e _ _ hQ' hLle hs
    have hFe : F = Fr0.length + 1 + e := he
    have hc' : 2 * F * cntL d ((j, b) :: rho) (ers j (j0 :: Fr0)) Ts ≤ Q * cntL d rho (j0 :: Fr0) Ts := by
      rw [hFe]; exact hc0
    rw [Nat.pow_succ, Nat.pow_succ]
    calc (2 * F) ^ r * (2 * F) * cntL d rho' Fr' Ts = (2 * F) * ((2 * F) ^ r * cntL d rho' Fr' Ts) := by lib_nat
      _ ≤ (2 * F) * (Q ^ r * cntL d ((j, b) :: rho) (ers j (j0 :: Fr0)) Ts) := Nat.mul_le_mul_left _ h6
      _ = Q ^ r * (2 * F * cntL d ((j, b) :: rho) (ers j (j0 :: Fr0)) Ts) := by lib_nat
      _ ≤ Q ^ r * (Q * cntL d rho (j0 :: Fr0) Ts) := Nat.mul_le_mul_left _ hc'
      _ = Q ^ r * Q * cntL d rho (j0 :: Fr0) Ts := by lib_nat

end Found.Pnp2571

#print axioms Found.Pnp2571.cons_step
#print axioms Found.Pnp2571.disj_step
#print axioms Found.Pnp2571.iter_cons
