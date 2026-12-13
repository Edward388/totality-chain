/-
  T330 piece 1467. found/Pnp1467 -- the predecessors of a covered block (route (a)-2, PNP_MAP note 91
  progress 103, (iv)): the predecessor list prP k C (j + 1) of Pnp1287 is j followed, for each r < k
  and e < 2, by dflt (clm (C (j + 1) r e)) j. If each claim C (j + 1) r e is decC of an entry that
  passes cov1 against A and B, every predecessor is j or the node binV u of a set flag with A u or B u.

  mem_app, prc_mem, prp_mem.
    * mem_app, prc_mem, prp_mem.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1466
import found.Pnp1287

namespace Found.Pnp1467

open Found.Pnp774 (binV)
open Found.Pnp1286 (clm)
open Found.Pnp741 (dflt)
open Found.Pnp1287 (prC prP)
open Found.Pnp1456 (cov1)
open Found.Pnp1466 (decC cov_dflt)

theorem mem_app {α : Type} (u : α) : forall (l m : List α), u ∈ l ++ m -> u ∈ l \/ u ∈ m
  | [], _, h => Or.inr h
  | a :: l, m, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app u l m h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem prc_mem (C : Nat -> Nat -> Prod Bool Nat) (j : Nat) (A B : List Bool -> Prop) (ent : Nat -> Nat -> List Bool)
    (hC : forall r e, C r e = decC (ent r e)) :
    forall k, (forall r e, r < k -> e < 2 -> cov1 (ent r e) A B) ->
      forall u, u ∈ prC C j k -> u = j \/ Exists fun c => (A c \/ B c) /\ u = binV c
  | 0, _, _, h => nomatch h
  | k + 1, hv, u, h => by
    cases mem_app u (prC C j k) _ h with
    | inl h1 => exact prc_mem C j A B ent hC k (fun r e hr he => hv r e (Nat.lt_succ_of_lt hr) he) u h1
    | inr h2 =>
      have one : forall e, e < 2 -> u = dflt (clm (C k e).1 (C k e).2) j -> u = j \/ Exists fun c => (A c \/ B c) /\ u = binV c :=
        fun e he2 hu => by
          rw [hC k e] at hu
          cases cov_dflt (ent k e) A B j (hv k e (Nat.lt_succ_self k) he2) with
          | inl d => exact Or.inl (hu.trans d)
          | inr d =>
            obtain ⟨c, hc, ec⟩ := d
            exact Or.inr ⟨c, hc, hu.trans ec⟩
      cases h2 with
      | head => exact one 0 (Nat.zero_lt_succ 1) rfl
      | tail _ h3 =>
        cases h3 with
        | head => exact one 1 (Nat.lt_succ_self 1) rfl
        | tail _ h4 => exact nomatch h4

theorem prp_mem (k : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (j : Nat) (A B : List Bool -> Prop)
    (ent : Nat -> Nat -> List Bool) (hC : forall r e, C (j + 1) r e = decC (ent r e))
    (hv : forall r e, r < k -> e < 2 -> cov1 (ent r e) A B)
    (u : Nat) (h : u ∈ prP k C (j + 1)) : u = j \/ Exists fun c => (A c \/ B c) /\ u = binV c := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact prc_mem (C (j + 1)) j A B ent hC k hv u h'

end Found.Pnp1467

#print axioms Found.Pnp1467.mem_app
#print axioms Found.Pnp1467.prc_mem
#print axioms Found.Pnp1467.prp_mem
