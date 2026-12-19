/-
  T330 piece 1852. found/Pnp1852 -- finite choice of the item record lists (route (a)-2, PNP_MAP note 91
  progress 509, completeness step H9d1e25-7q): honI_coneW (Pnp1848) gives each cone item i < n its own
  record list only as an existence. The witness needs them as one function of i. For finitely many items
  no choice principle is used: by induction on n, a list with one entry per item is built by appending
  the witness of item n to the list for items below n (fin_choice); its entries are read with nthD and
  a default for indices past the end.

  nthD, fin_choice.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1849

namespace Found.Pnp1852

set_option autoImplicit false

open Found.Pnp1849 (len_app')

/-- Entry i of a list, d past the end. -/
def nthD {A : Type} (d : A) : List A -> Nat -> A
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthD d l i

theorem nthD_app1 {A : Type} (d : A) : forall (l m : List A) (i : Nat), i < l.length -> nthD d (l ++ m) i = nthD d l i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, m, i + 1, h => nthD_app1 d l m i (Nat.lt_of_succ_lt_succ h)

theorem nthD_last {A : Type} (d : A) : forall (l : List A) (a : A), nthD d (l ++ [a]) l.length = a
  | [], _ => rfl
  | _ :: l, a => nthD_last d l a

theorem len_snoc {A : Type} : forall (l : List A) (a : A), (l ++ [a]).length = l.length + 1
  | [], _ => rfl
  | _ :: l, a => congrArg (fun x => x + 1) (len_snoc l a)

theorem fin_choice {A : Type} (d : A) (P : Nat -> A -> Prop) :
    forall n, (forall i, i < n -> Exists fun x => P i x) ->
      Exists fun l : List A => l.length = n /\ forall i, i < n -> P i (nthD d l i)
  | 0, _ => ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨l, hl, hp⟩ := fin_choice d P n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨a, ha⟩ := h n (Nat.lt_succ_self n)
    refine ⟨l ++ [a], by rw [len_snoc, hl], fun i hi => ?_⟩
    cases Nat.lt_or_ge i n with
    | inl hlt =>
      rw [nthD_app1 d l [a] i (by rw [hl]; exact hlt)]
      exact hp i hlt
    | inr hge =>
      have hin : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
      rw [hin, <- hl, nthD_last]
      rw [hl]
      exact ha

end Found.Pnp1852

#print axioms Found.Pnp1852.nthD_app1
#print axioms Found.Pnp1852.nthD_last
#print axioms Found.Pnp1852.len_snoc
#print axioms Found.Pnp1852.fin_choice
