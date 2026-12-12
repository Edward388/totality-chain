/-
  T330 piece 709. found/Pnp709 -- the head moves one cell per step, so a run started far from the
  left end stays inside (route (a)-3, step (a3-2): no left-end case for the circuit).

  The head of a multi-track machine moves by one cell per step: after t steps it is at most t cells
  to the right and at most t cells to the left of where it started (pos_up, pos_down). So if the
  run starts with the head at cell h = T + 1, then for every t < T the head is at some cell p + 1 with
  p + 2 < h + T + 2 (inside_far): the hypothesis Inside of the circuit simulation (Pnp44.simulate,
  Pnp703) holds with W = h + T + 2, and the left end of the tape is never reached. Register programs
  run on their track machine from any home cell (Pnp57.rm_on_tm takes the home h), so the home can
  be put at T + 1.
    * pos_step, pos_up, pos_down, inside_far.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp706

namespace Found.Pnp709

open Found.Pnp43 (TMk)
open Found.Pnp44 (TCk tmStep tmRun Inside)

theorem pos_step (M : TMk) (c : TCk) :
    (tmStep M c).pos <= c.pos + 1 /\ c.pos <= (tmStep M c).pos + 1 := by
  show Found.Pnp12.selN (M.right c.q (Found.Pnp43.symAt M c.tape c.pos)) (c.pos + 1) (c.pos - 1) <= c.pos + 1 /\
    c.pos <= Found.Pnp12.selN (M.right c.q (Found.Pnp43.symAt M c.tape c.pos)) (c.pos + 1) (c.pos - 1) + 1
  cases M.right c.q (Found.Pnp43.symAt M c.tape c.pos) with
  | true => exact ⟨Nat.le_refl _, Nat.le_succ_of_le (Nat.le_succ _)⟩
  | false =>
    cases c.pos with
    | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | succ n => exact ⟨Nat.le_succ_of_le (Nat.le_succ n), Nat.le_refl _⟩

theorem pos_up (M : TMk) (c : TCk) : forall t, (tmRun M t c).pos <= c.pos + t
  | 0 => Nat.le_refl _
  | t + 1 => Nat.le_trans (pos_step M (tmRun M t c)).1 (Nat.succ_le_succ (pos_up M c t))

theorem pos_down (M : TMk) (c : TCk) : forall t, c.pos <= (tmRun M t c).pos + t
  | 0 => Nat.le_refl _
  | t + 1 => by
    have h1 := pos_down M c t
    have h2 := (pos_step M (tmRun M t c)).2
    show c.pos <= (tmStep M (tmRun M t c)).pos + (t + 1)
    rw [<- Nat.add_assoc]
    exact Nat.le_trans h1 (Nat.add_le_add_right h2 t |> fun q => by
      rw [Nat.add_right_comm] at q; exact q)

/-- A run started at cell T + 1 stays inside the width T + 1 + T + 2 for T steps. -/
theorem inside_far (M : TMk) (c : TCk) (T : Nat) (hc : c.pos = T + 1) : Inside M (T + 1 + T + 2) T c := by
  intro t ht
  have d := pos_down M c t
  rw [hc] at d
  cases e : (tmRun M t c).pos with
  | zero =>
    rw [e, Nat.zero_add] at d
    exact absurd (Nat.lt_of_lt_of_le ht (Nat.le_of_succ_le d)) (Nat.lt_irrefl t)
  | succ p =>
    refine ⟨p, rfl, ?_⟩
    have u := pos_up M c t
    rw [hc, e] at u
    have u2 : p + 1 + 1 <= T + 1 + t + 1 := Nat.succ_le_succ u
    have q : T + 1 + t + 1 < T + 1 + T + 1 := Nat.add_lt_add_left (Nat.succ_lt_succ ht) (T + 1)
    exact Nat.lt_of_le_of_lt u2 (Nat.lt_succ_of_lt q)

end Found.Pnp709

#print axioms Found.Pnp709.pos_step
#print axioms Found.Pnp709.pos_up
#print axioms Found.Pnp709.pos_down
#print axioms Found.Pnp709.inside_far
