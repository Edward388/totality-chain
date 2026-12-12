/-
  T330 piece 763. found/Pnp763 -- most truth tables have no short circuit description (route (a)-3:
  the Shannon count for circuits, the counting step of Kannan-type fixed-polynomial lower bounds
  and of the hardness side of the easy-witness method).

  The strings of length at most L (allLe L) number pow2 (L + 1) - 1 (len_allLe). Their decoded
  truth tables on n inputs (Pnp760.tabD) are fewer than pow2 (L + 1); if pow2 (L + 1) <= pow2 (pow2 n)
  some table p of length pow2 n is missed (Pnp17.missing), and then no circuit with a description
  of length at most L has table p (circ_shannon), since its description decodes to it
  (Pnp760.tabD_encD). With L + 1 = pow2 n: some function of n bits has no circuit description
  shorter than pow2 n (circ_shannon_full).
    * allLe, len_app', len_map', InL_map, len_allLe, mem_allLe, circ_shannon, circ_shannon_full.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp760
import found.Pnp17

namespace Found.Pnp763

open Found.Pnp8 (allBits InL InL_app_l InL_app_r allBits_complete)
open Found.Pnp9 (pow2 length_allBits)
open Found.Pnp17 (memL missing mem_of_InL)
open Found.Pnp679 (Circ)
open Found.Pnp760 (encD tabC tabD tabD_encD)

/-- All strings of length at most L. -/
def allLe : Nat -> List (List Bool)
  | 0 => allBits 0
  | L + 1 => allLe L ++ allBits (L + 1)

theorem len_app' {α : Type} : forall (A B : List α), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add B.length).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app' A B, Nat.add_right_comm]

theorem len_map' {α β : Type} (f : α -> β) : forall A : List α, (A.map f).length = A.length
  | [] => rfl
  | _ :: A => congrArg Nat.succ (len_map' f A)

theorem InL_map (f : List Bool -> List Bool) (d : List Bool) : forall A, InL d A -> InL (f d) (A.map f)
  | [], h => h
  | _ :: A, h => by
    cases h with
    | inl e => exact Or.inl (congrArg f e)
    | inr h' => exact Or.inr (InL_map f d A h')

theorem len_allLe : forall L, (allLe L).length + 1 = pow2 (L + 1)
  | 0 => by
    show (allBits 0).length + 1 = pow2 0 + pow2 0
    rw [length_allBits]
    rfl
  | L + 1 => by
    show (allLe L ++ allBits (L + 1)).length + 1 = pow2 (L + 1) + pow2 (L + 1)
    rw [len_app', length_allBits, Nat.add_right_comm, len_allLe L]

theorem mem_allLe (d : List Bool) : forall L, d.length <= L -> InL d (allLe L)
  | 0, h => by
    have e : d.length = 0 := Nat.le_antisymm h (Nat.zero_le _)
    have hc := allBits_complete d
    rw [e] at hc
    exact hc
  | L + 1, h => by
    cases Nat.eq_or_lt_of_le h with
    | inl e =>
      have hc := allBits_complete d
      rw [e] at hc
      exact InL_app_r d _ (allLe L) hc
    | inr hl => exact InL_app_l d _ (allLe L) (mem_allLe d L (Nat.le_of_lt_succ hl))

/-- If pow2 (L + 1) <= pow2 (pow2 n), some table on n inputs has no circuit with a description of
    length at most L. -/
theorem circ_shannon (n L : Nat) (h : pow2 (L + 1) <= pow2 (pow2 n)) :
    Exists fun p : List Bool => p.length = pow2 n /\
      forall (C : Circ) (o : Nat), (encD C o).length <= L -> Not (tabC n C o = p) := by
  have hA : ((allLe L).map (tabD (fun _ => n) [])).length < pow2 (pow2 n) := by
    rw [len_map']
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq (len_allLe L))) h
  have ⟨p, hp, hm⟩ := missing (pow2 n) _ hA
  refine ⟨p, hp, fun C o hl he => ?_⟩
  have hin := InL_map (tabD (fun _ => n) []) _ _ (mem_allLe _ L hl)
  have e : tabD (fun _ => n) [] (encD C o) = p := (tabD_encD (fun _ => n) [] C o).trans he
  rw [e] at hin
  rw [mem_of_InL p _ hin] at hm
  exact Bool.noConfusion hm

/-- Some function of n bits has no circuit description shorter than pow2 n. -/
theorem circ_shannon_full (n : Nat) : Exists fun p : List Bool => p.length = pow2 n /\
    forall (C : Circ) (o : Nat), Nat.succ (encD C o).length <= pow2 n -> Not (tabC n C o = p) := by
  cases e : pow2 n with
  | zero =>
    refine ⟨[], rfl, fun C o hl => absurd hl (Nat.not_succ_le_zero _)⟩
  | succ L =>
    have ⟨p, hp, hc⟩ := circ_shannon n L (by rw [e]; exact Nat.le_refl _)
    exact ⟨p, hp.trans e, fun C o hl => hc C o (Nat.le_of_succ_le_succ hl)⟩

end Found.Pnp763

#print axioms Found.Pnp763.len_app'
#print axioms Found.Pnp763.len_map'
#print axioms Found.Pnp763.InL_map
#print axioms Found.Pnp763.len_allLe
#print axioms Found.Pnp763.mem_allLe
#print axioms Found.Pnp763.circ_shannon
#print axioms Found.Pnp763.circ_shannon_full
