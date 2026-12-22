/-
  T330 piece 2570. found/Pnp2570 -- W53 attack (d), step D4c: r greedy restriction steps.
  With Q + (d+1) = 2F and a distinct free list of length f + r <= F, r steps of Pnp2568.step_count give a restriction
  rho' (each new pair fixes a variable that was free and is no longer free), a distinct free list of length f inside
  the old one, and (2F)^r #long' <= Q^r #long (iter_steps).
    * ers_sub, ers_nd, ers_not, idC1, idC2, idC3, le_add, add_le_cancel, idC4, conv_step, iter_steps.
  CIC dependence: none.
-/
import found.Pnp2568
namespace Found.Pnp2570
set_option autoImplicit false
open Found.Pnp2567 (Tm)
open Found.Pnp2565 (ers ers_len ND beq_self)
open Found.Pnp2568 (cntL step_count cnt_next)

theorem ers_sub (j : Nat) : forall (L : List Nat) (i : Nat), List.Mem i (ers j L) -> List.Mem i L
  | [], _, h => nomatch h
  | k :: L, i, h => by
    have h' : List.Mem i (cond (Nat.beq k j) L (k :: ers j L)) := h
    cases hb : Nat.beq k j with
    | true => rw [hb] at h'; exact List.Mem.tail _ h'
    | false =>
      rw [hb] at h'
      cases h' with
      | head => exact List.Mem.head _
      | tail _ h2 => exact List.Mem.tail _ (ers_sub j L i h2)

theorem ers_nd (j : Nat) : forall L : List Nat, ND L -> ND (ers j L)
  | [], _ => trivial
  | k :: L, h => by
    show ND (cond (Nat.beq k j) L (k :: ers j L))
    cases Nat.beq k j with
    | true => exact h.2
    | false => exact ⟨fun hm => h.1 (ers_sub j L k hm), ers_nd j L h.2⟩

theorem ers_not (j : Nat) : forall L : List Nat, ND L -> Not (List.Mem j (ers j L))
  | [], _, h => nomatch h
  | k :: L, hnd, h => by
    have h' : List.Mem j (cond (Nat.beq k j) L (k :: ers j L)) := h
    cases hb : Nat.beq k j with
    | true => rw [hb] at h'; rw [<- LibMod.beq_true hb] at h'; exact hnd.1 h'
    | false =>
      rw [hb] at h'
      cases h' with
      | head => rw [beq_self] at hb; exact Bool.noConfusion hb
      | tail _ h2 => exact ers_not j L hnd.2 h2

theorem idC1 (a e L L' : Nat) : 2 * (a + e) * L' + (2 * a * L) = (2 * a * L' + 2 * e * L') + 2 * a * L := by lib_nat
theorem idC2 (a e L : Nat) : 2 * (a + e) * L = 2 * a * L + 2 * e * L := by lib_nat
theorem idC3 (Q d L : Nat) : (Q + (d + 1)) * L = Q * L + (d + 1) * L := by lib_nat

theorem le_add : forall {a b : Nat}, a ≤ b -> exists e, b = a + e := by
  intro a b h
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨e, he⟩ := ih; exact ⟨e + 1, by rw [he]; rfl⟩

theorem add_le_cancel : forall (a b c : Nat), a + c ≤ b + c -> a ≤ b
  | _, _, 0, h => h
  | a, b, c + 1, h => add_le_cancel a b c (Nat.le_of_succ_le_succ h)

theorem idC4 (a e L' Y : Nat) : 2 * (a + e) * L' + Y = (2 * a * L' + Y) + 2 * e * L' := by lib_nat

/-- From one step with free count a (F = a + e) to the uniform factor Q / (2F). -/
theorem conv_step (d Q a e L L' : Nat) (hQ : Q + (d + 1) = 2 * (a + e)) (hL : L' ≤ L)
    (h : 2 * a * L' + (d + 1) * L ≤ 2 * a * L) : 2 * (a + e) * L' ≤ Q * L := by
  apply add_le_cancel _ _ ((d + 1) * L)
  calc 2 * (a + e) * L' + (d + 1) * L = (2 * a * L' + (d + 1) * L) + 2 * e * L' := idC4 a e L' _
    _ ≤ 2 * a * L + 2 * e * L := Nat.add_le_add h (Nat.mul_le_mul_left _ hL)
    _ = 2 * (a + e) * L := (idC2 a e L).symm
    _ = (Q + (d + 1)) * L := by rw [hQ]
    _ = Q * L + (d + 1) * L := idC3 Q d L

/-- **r greedy steps.** -/
theorem iter_steps (d Q F : Nat) (hQ : Q + (d + 1) = 2 * F) (Ts : List Tm) (f : Nat) : forall (r : Nat)
    (Fr : List Nat) (rho : List (Nat × Bool)), ND Fr -> Fr.length = f + r -> Fr.length ≤ F ->
    exists rho' Fr', Fr'.length = f /\ ND Fr' /\ (forall i, List.Mem i Fr' -> List.Mem i Fr) /\
      (forall q, List.Mem q rho' -> List.Mem q rho \/ (List.Mem q.1 Fr /\ Not (List.Mem q.1 Fr'))) /\
      (2 * F) ^ r * cntL d rho' Fr' Ts ≤ Q ^ r * cntL d rho Fr Ts
  | 0, Fr, rho, hnd, hl, _ => ⟨rho, Fr, hl, hnd, fun _ h => h, fun q h => Or.inl h, by
      rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _⟩
  | r + 1, [], _, _, hl, _ => Nat.noConfusion hl
  | r + 1, j0 :: Fr0, rho, hnd, hl, hF => by
    obtain ⟨j, b, hj, hs⟩ := step_count d rho j0 Fr0 Ts
    have hlen : (ers j (j0 :: Fr0)).length = f + r := by
      have q := ers_len j (j0 :: Fr0) hj
      exact Nat.succ.inj (q.trans hl)
    have hnd1 := ers_nd j (j0 :: Fr0) hnd
    have hF1 : (ers j (j0 :: Fr0)).length ≤ F := by
      rw [hlen]; exact Nat.le_trans (Nat.le_add_right (f + r) 1) (show f + (r + 1) ≤ F from hl ▸ hF)
    obtain ⟨rho', Fr', h1, h2, h3, h4, h5⟩ := iter_steps d Q F hQ Ts f r (ers j (j0 :: Fr0)) ((j, b) :: rho) hnd1 hlen hF1
    refine ⟨rho', Fr', h1, h2, fun i hi => ers_sub j _ i (h3 i hi), fun q hq => ?_, ?_⟩
    · cases h4 q hq with
      | inl m =>
        cases m with
        | head => exact Or.inr ⟨hj, fun hm => ers_not j (j0 :: Fr0) hnd (h3 j hm)⟩
        | tail _ m' => exact Or.inl m'
      | inr m => exact Or.inr ⟨ers_sub j _ q.1 m.1, m.2⟩
    · obtain ⟨e, he⟩ := le_add hF
      have hLle : cntL d ((j, b) :: rho) (ers j (j0 :: Fr0)) Ts ≤ cntL d rho (j0 :: Fr0) Ts :=
        Nat.le_trans (Nat.le_add_right _ _) (cnt_next d rho (j0 :: Fr0) j b Ts)
      have hQ' : Q + (d + 1) = 2 * ((Fr0.length + 1) + e) := by rw [hQ, he]; rfl
      have hc := conv_step d Q (Fr0.length + 1) e _ _ hQ' hLle hs
      have hFe : F = Fr0.length + 1 + e := he
      have hc' : 2 * F * cntL d ((j, b) :: rho) (ers j (j0 :: Fr0)) Ts ≤ Q * cntL d rho (j0 :: Fr0) Ts := by
        rw [hFe]; exact hc
      rw [Nat.pow_succ, Nat.pow_succ]
      calc (2 * F) ^ r * (2 * F) * cntL d rho' Fr' Ts = (2 * F) * ((2 * F) ^ r * cntL d rho' Fr' Ts) := by lib_nat
        _ ≤ (2 * F) * (Q ^ r * cntL d ((j, b) :: rho) (ers j (j0 :: Fr0)) Ts) := Nat.mul_le_mul_left _ h5
        _ = Q ^ r * (2 * F * cntL d ((j, b) :: rho) (ers j (j0 :: Fr0)) Ts) := by lib_nat
        _ ≤ Q ^ r * (Q * cntL d rho (j0 :: Fr0) Ts) := Nat.mul_le_mul_left _ hc'
        _ = Q ^ r * Q * cntL d rho (j0 :: Fr0) Ts := by lib_nat

end Found.Pnp2570

#print axioms Found.Pnp2570.ers_sub
#print axioms Found.Pnp2570.ers_nd
#print axioms Found.Pnp2570.ers_not
#print axioms Found.Pnp2570.idC1
#print axioms Found.Pnp2570.idC2
#print axioms Found.Pnp2570.idC3
#print axioms Found.Pnp2570.le_add
#print axioms Found.Pnp2570.add_le_cancel
#print axioms Found.Pnp2570.idC4
#print axioms Found.Pnp2570.conv_step
#print axioms Found.Pnp2570.iter_steps
