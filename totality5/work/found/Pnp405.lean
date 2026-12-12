/-
  T330 piece 405. found/Pnp405 -- the actions of all tapes one after another (direction TM -> RM
  of P_RM = P_TM).

  Tape j keeps its left stack in register rL j = dbl j + 20 and its right stack in
  rR j = dbl j + 21; these registers are all different. chainT runs the action tree (Pnp404) of
  the tapes i, i + 1, ..., i + k - 1 one after another and then t. Proved (chain_sem): it ends in t
  with registers y such that every tape j in the range holds the flat stacks of its stack step
  P j = mvS (V j) (Mv j) (Ls j) (Rs j), every other register is unchanged, and it takes at most
  3 (c + 1) steps per tape (cells of c + 1 bits).
    * rL, rR, chainT, Post;
    * beq_addr, beq_dbl, beq_dbl1, beq_dbl1', rLL, rLR, rRL, rRR, chain_sem.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp404

namespace Found.Pnp405

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp386 (Mv)
open Found.Pnp388 (dbl)
open Found.Pnp400 (tailC mvS beq_lt)
open Found.Pnp402 (PT tgT rgT stT)
open Found.Pnp403 (tree_congr)
open Found.Pnp404 (flat AllLen actT act_sem beq_symm)

def rL (j : Nat) : Nat := dbl j + 20
def rR (j : Nat) : Nat := dbl j + 21

/-- The actions of the tapes i .. i + k - 1, then t. -/
def chainT (n : Nat) (V : Nat -> List Bool) (M : Nat -> Mv) (t : PT) : Nat -> Nat -> PT
  | 0, _ => t
  | k + 1, i => actT n (rL i) (rR i) (V i) (chainT n V M t k (i + 1)) (M i)

theorem beq_addr (a b : Nat) : forall c : Nat, Nat.beq (a + c) (b + c) = Nat.beq a b
  | 0 => rfl
  | c + 1 => beq_addr a b c

theorem beq_dbl : forall a b : Nat, Nat.beq (dbl a) (dbl b) = Nat.beq a b
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_dbl a b

theorem beq_dbl1 : forall a b : Nat, Nat.beq (dbl a) (dbl b + 1) = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_dbl1 a b

theorem beq_dbl1' (a b : Nat) : Nat.beq (dbl a + 1) (dbl b) = false := beq_symm _ _ (beq_dbl1 b a)

theorem rLL (a b : Nat) (h : Nat.beq a b = false) : Nat.beq (rL a) (rL b) = false := by
  show Nat.beq (dbl a + 20) (dbl b + 20) = false
  rw [beq_addr, beq_dbl]
  exact h

theorem rLR (a b : Nat) : Nat.beq (rL a) (rR b) = false := by
  show Nat.beq (dbl a + 20) ((dbl b + 1) + 20) = false
  rw [beq_addr]
  exact beq_dbl1 a b

theorem rRL (a b : Nat) : Nat.beq (rR a) (rL b) = false := by
  show Nat.beq ((dbl a + 1) + 20) (dbl b + 20) = false
  rw [beq_addr]
  exact beq_dbl1' a b

theorem rRR (a b : Nat) (h : Nat.beq a b = false) : Nat.beq (rR a) (rR b) = false := by
  show Nat.beq ((dbl a + 1) + 20) ((dbl b + 1) + 20) = false
  rw [beq_addr]
  show Nat.beq (dbl a) (dbl b) = false
  rw [beq_dbl]
  exact h

/-- y after the actions of the tapes i .. i + k - 1 from x. -/
def Post (V : Nat -> List Bool) (M : Nat -> Mv) (Ls Rs : Nat -> List (List Bool)) (i k : Nat)
    (x y : Nat -> List Bool) : Prop :=
  (forall j, i <= j -> j < i + k ->
    y (rL j) = flat (mvS (V j) (M j) (Ls j) (Rs j)).1 /\ y (rR j) = flat (mvS (V j) (M j) (Ls j) (Rs j)).2) /\
  (forall r, (forall j, i <= j -> j < i + k -> Nat.beq r (rL j) = false /\ Nat.beq r (rR j) = false) -> y r = x r)

theorem chain_sem (c : Nat) (V : Nat -> List Bool) (M : Nat -> Mv) (Ls Rs : Nat -> List (List Bool)) (t : PT) :
    forall (k i : Nat) (x : Nat -> List Bool),
    (forall j, i <= j -> j < i + k -> (V j).length = c + 1 /\ AllLen (c + 1) (Ls j) /\
      x (rL j) = flat (Ls j) /\ x (rR j) = flat (tailC (Rs j))) ->
    Exists fun y => Post V M Ls Rs i k x y /\ tgT (chainT (c + 1) V M t k i) x = tgT t y /\
      (forall r, rgT (chainT (c + 1) V M t k i) x r = rgT t y r) /\
      stT (chainT (c + 1) V M t k i) x <= stT t y + (c + 1 + (c + 1) + (c + 1)) * k
  | 0, i, x, _ => ⟨x, ⟨fun j h1 h2 => False.elim (Nat.lt_irrefl j (Nat.lt_of_lt_of_le h2 h1)), fun _ _ => rfl⟩,
      rfl, fun _ => rfl, Nat.le_add_right _ _⟩
  | k + 1, i, x, h => by
    have ⟨hv, hwf, hl, hr⟩ := h i (Nat.le_refl i) (Nat.lt_succ_of_le (Nat.le_add_right i k))
    have ⟨a1, a2, a3⟩ := act_sem c (rL i) (rR i) (rLR i i) (V i) hv (M i) (Ls i) (Rs i) hwf
      (chainT (c + 1) V M t k (i + 1)) x hl hr
    have hlt : forall j, i + 1 <= j -> Nat.beq j i = false :=
      fun j hj => beq_symm _ _ (beq_lt i j hj)
    have h1 : forall j, i + 1 <= j -> j < i + 1 + k -> (V j).length = c + 1 /\ AllLen (c + 1) (Ls j) /\
        upd (upd x (rL i) (flat (mvS (V i) (M i) (Ls i) (Rs i)).1)) (rR i) (flat (mvS (V i) (M i) (Ls i) (Rs i)).2) (rL j) =
          flat (Ls j) /\
        upd (upd x (rL i) (flat (mvS (V i) (M i) (Ls i) (Rs i)).1)) (rR i) (flat (mvS (V i) (M i) (Ls i) (Rs i)).2) (rR j) =
          flat (tailC (Rs j)) := by
      intro j hj1 hj2
      have hj2' : j < i + (k + 1) := by
        rw [Nat.add_right_comm i 1 k] at hj2
        exact hj2
      have ⟨b1, b2, b3, b4⟩ := h j (Nat.le_trans (Nat.le_succ i) hj1) hj2'
      refine ⟨b1, b2, ?_, ?_⟩
      · rw [upd_other _ _ _ _ (rLR j i), upd_other _ _ _ _ (rLL j i (hlt j hj1))]
        exact b3
      · rw [upd_other _ _ _ _ (rRR j i (hlt j hj1)), upd_other _ _ _ _ (rRL j i)]
        exact b4
    have ⟨y, ⟨p1, p2⟩, q1, q2, q3⟩ := chain_sem c V M Ls Rs t k (i + 1) _ h1
    refine ⟨y, ⟨?_, ?_⟩, a1.trans q1, fun r => (a2 r).trans (q2 r), ?_⟩
    · intro j hj1 hj2
      cases Nat.lt_or_ge i j with
      | inl hij =>
        have hj2' : j < i + 1 + k := by
          rw [Nat.add_right_comm i 1 k]
          exact hj2
        exact p1 j hij hj2'
      | inr hji =>
        have ej : j = i := Nat.le_antisymm hji hj1
        subst ej
        have hoL : forall j', j + 1 <= j' -> j' < j + 1 + k ->
            Nat.beq (rL j) (rL j') = false /\ Nat.beq (rL j) (rR j') = false :=
          fun j' hj' _ => ⟨rLL j j' (beq_lt j j' hj'), rLR j j'⟩
        have hoR : forall j', j + 1 <= j' -> j' < j + 1 + k ->
            Nat.beq (rR j) (rL j') = false /\ Nat.beq (rR j) (rR j') = false :=
          fun j' hj' _ => ⟨rRL j j', rRR j j' (beq_lt j j' hj')⟩
        refine ⟨?_, ?_⟩
        · rw [p2 (rL j) hoL, upd_other _ _ _ _ (rLR j j), upd_same]
        · rw [p2 (rR j) hoR, upd_same]
    · intro r hr
      have ho : forall j', i + 1 <= j' -> j' < i + 1 + k ->
          Nat.beq r (rL j') = false /\ Nat.beq r (rR j') = false := by
        intro j' hj1 hj2
        have hj2' : j' < i + (k + 1) := by
          rw [Nat.add_right_comm i 1 k] at hj2
          exact hj2
        exact hr j' (Nat.le_trans (Nat.le_succ i) hj1) hj2'
      have ⟨hrL, hrR⟩ := hr i (Nat.le_refl i) (Nat.lt_succ_of_le (Nat.le_add_right i k))
      rw [p2 r ho, upd_other _ _ _ _ hrR, upd_other _ _ _ _ hrL]
    · exact Nat.le_trans a3 (Nat.le_trans (Nat.add_le_add_right q3 _)
        (Nat.le_of_eq (Nat.add_assoc _ _ _)))

end Found.Pnp405

#print axioms Found.Pnp405.beq_addr
#print axioms Found.Pnp405.beq_dbl
#print axioms Found.Pnp405.beq_dbl1
#print axioms Found.Pnp405.beq_dbl1'
#print axioms Found.Pnp405.rLL
#print axioms Found.Pnp405.rLR
#print axioms Found.Pnp405.rRL
#print axioms Found.Pnp405.rRR
#print axioms Found.Pnp405.chain_sem
