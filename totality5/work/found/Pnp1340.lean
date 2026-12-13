/-
  T330 piece 1340. found/Pnp1340 -- a chain of blocks paid with a potential (route (a)-2, step (viii),
  PNP_MAP note 91 progress 47, parts (c2) and (c5): the record loader (Pnp1339) is bounded in
  potential form, N + Phi y <= c + Phi x with Phi = 6 ones of the binary position, so chaining loaders
  over the registers needs the potential to telescope. chain_pot: if every block r takes a state
  with P r to one with P (r + 1), ending at o (r + 1), with N + Phi y <= cost r + Phi x, then the
  chain of K blocks has N + Phi y <= sumN cost K + Phi x. chain_potX: the same when each block may
  instead leave to a rejecting exit Nn (with the same bound)).

  e_pot, chain_pot, chain_potX.
    * chain_pot, chain_potX.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1339

namespace Found.Pnp1340

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1333 (sumN)

theorem e_pot (N1 N2 P0 P1 P2 S c : Nat) (h1 : N1 + P1 <= S + P0) (h2 : N2 + P2 <= c + P1) :
    N1 + N2 + P2 <= S + c + P0 := by
  have t := Nat.add_le_add h1 h2
  have e : N1 + P1 + (N2 + P2) = N1 + N2 + P2 + P1 := by lib_nat
  have f : S + P0 + (c + P1) = S + c + P0 + P1 := by lib_nat
  rw [e, f] at t
  exact Found.Owf117.cancel_r _ _ _ t

/-- A chain of blocks paid with a potential. -/
theorem chain_pot (xs : List (List Bool)) (q : List IIns) (o : Nat -> Nat) (P : Nat -> (Nat -> List Bool) -> Prop)
    (Phi : (Nat -> List Bool) -> Nat) (cost : Nat -> Nat) (K : Nat)
    (step : forall r x, r < K -> P r x -> Exists fun N => Exists fun y => N + Phi y <= cost r + Phi x /\
      IRuns xs q N (o r) x (o (r + 1)) y /\ P (r + 1) y) :
    forall (n : Nat) (x : Nat -> List Bool), n <= K -> P 0 x ->
      Exists fun N => Exists fun y => N + Phi y <= sumN cost n + Phi x /\ IRuns xs q N (o 0) x (o n) y /\ P n y
  | 0, x, _, h => ⟨0, x, by rw [Nat.zero_add]; exact Nat.le_of_eq (Nat.zero_add _).symm, ⟨rfl, fun _ => rfl⟩, h⟩
  | n + 1, x, hn, h => by
    obtain ⟨N1, y1, b1, R1, p1⟩ := chain_pot xs q o P Phi cost K step n x (Nat.le_of_succ_le hn) h
    obtain ⟨N2, y2, b2, R2, p2⟩ := step n y1 hn p1
    exact ⟨N1 + N2, y2, e_pot N1 N2 _ _ _ _ _ b1 b2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, p2⟩

/-- The same, when a block may leave to a rejecting exit. -/
theorem chain_potX (xs : List (List Bool)) (q : List IIns) (o : Nat -> Nat) (Nn : Nat)
    (P : Nat -> (Nat -> List Bool) -> Prop) (Phi : (Nat -> List Bool) -> Nat) (cost : Nat -> Nat) (K : Nat)
    (step : forall r x, r < K -> P r x -> Exists fun N => Exists fun y => N + Phi y <= cost r + Phi x /\
      ((IRuns xs q N (o r) x (o (r + 1)) y /\ P (r + 1) y) \/ IRuns xs q N (o r) x Nn y)) :
    forall (n : Nat) (x : Nat -> List Bool), n <= K -> P 0 x ->
      Exists fun N => Exists fun y => N + Phi y <= sumN cost n + Phi x /\
        ((IRuns xs q N (o 0) x (o n) y /\ P n y) \/ IRuns xs q N (o 0) x Nn y)
  | 0, x, _, h => ⟨0, x, by rw [Nat.zero_add]; exact Nat.le_of_eq (Nat.zero_add _).symm,
      Or.inl ⟨⟨rfl, fun _ => rfl⟩, h⟩⟩
  | n + 1, x, hn, h => by
    obtain ⟨N1, y1, b1, r1⟩ := chain_potX xs q o Nn P Phi cost K step n x (Nat.le_of_succ_le hn) h
    cases r1 with
    | inr R1 =>
      refine ⟨N1, y1, Nat.le_trans b1 ?_, Or.inr R1⟩
      exact Nat.add_le_add_right (Nat.le_add_right _ _) _
    | inl c1 =>
      obtain ⟨R1, p1⟩ := c1
      obtain ⟨N2, y2, b2, r2⟩ := step n y1 hn p1
      refine ⟨N1 + N2, y2, e_pot N1 N2 _ _ _ _ _ b1 b2, ?_⟩
      cases r2 with
      | inl c2 => exact Or.inl ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 c2.1, c2.2⟩
      | inr R2 => exact Or.inr (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2)

end Found.Pnp1340

#print axioms Found.Pnp1340.e_pot
#print axioms Found.Pnp1340.chain_pot
#print axioms Found.Pnp1340.chain_potX
