/-
  T165, IST, part 2 (shared: fine ultrafilters). found/Ist2 — in the
  classical point, for every type J there is an ultrafilter on the finite
  lists of elements of J that is fine: for every b, the lists containing b
  form a member of the ultrafilter. Built from the prime filter theorem
  (found/PrimeFilter) on the Boolean algebra of predicates on lists; the
  lists containing b have the finite intersection property (a list
  containing finitely many given elements).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.PrimeFilter
import found.Los

namespace Found

namespace IST

open CP PF

/-- predicates on a type as a Heyting algebra -/
def PowHA (X : Type) : HA.{0} where
  car := X → Prop
  le A B := ∀ x, A x → B x
  le_refl _ _ h := h
  le_trans h1 h2 x h := h2 x (h1 x h)
  top := fun _ => True
  bot := fun _ => False
  meet A B := fun x => A x ∧ B x
  join A B := fun x => A x ∨ B x
  imp A B := fun x => A x → B x
  le_top _ _ _ := trivial
  bot_le _ _ h := h.elim
  meet_l _ _ _ h := h.1
  meet_r _ _ _ h := h.2
  meet_univ h1 h2 x h := ⟨h1 x h, h2 x h⟩
  join_l _ _ _ h := Or.inl h
  join_r _ _ _ h := Or.inr h
  join_univ h1 h2 x h := h.elim (h1 x) (h2 x)
  imp_adj := ⟨fun h x hc ha => h x ⟨hc, ha⟩, fun h x hca => h x hca.1 hca.2⟩

variable (K : Classical') (J : Type)

/-- the generators: lists containing b -/
def Bfine (A : List J → Prop) : Prop := ∃ b : J, A = fun l => b ∈ l

theorem mL_holds : (L : List (List J → Prop)) → (∀ A, A ∈ L → Bfine J A) →
    ∃ l0 : List J, ∀ A, A ∈ L → (∀ l, (∀ x, x ∈ l0 → x ∈ l) → A l)
  | [], _ => ⟨[], fun _ m => nomatch m⟩
  | A :: L, h => match mL_holds L (fun A' m => h A' (.tail _ m)), h A (.head _) with
    | ⟨l0, hl0⟩, ⟨b, e⟩ => ⟨b :: l0, fun A' m l hl => by
        cases m with
        | head => rw [e]; exact hl b (.head _)
        | tail _ m' => exact hl0 A' m' l (fun x hx => hl x (.tail _ hx))⟩

theorem mL_at (L : List (List J → Prop)) (l : List J) (h : ∀ A, A ∈ L → A l) : mL (PowHA (List J)) L l :=
  match L, h with
  | [], _ => trivial
  | A :: L, h => ⟨h A (.head _), mL_at L l (fun A' m => h A' (.tail _ m))⟩

theorem fip : ¬ Gen (PowHA (List J)) (Bfine J) (PowHA (List J)).bot := fun ⟨L, hL, hle⟩ =>
  match mL_holds J L hL with
  | ⟨l0, hl0⟩ => hle l0 (mL_at J L l0 (fun A m => hl0 A m l0 (fun _ h => h)))

/-- a fine ultrafilter on the finite lists of J -/
def fineU : Los.Ultra (List J) where
  mem A := F K (PowHA (List J)) (Bfine J) (PowHA (List J)).bot A
  univ := gen_top _ _
  up h hA := gen_up _ hA h
  inter hA hB := gen_meet _ hA hB
  proper := F_avoids K (PowHA (List J)) (Bfine J) (PowHA (List J)).bot (fip J)
  ultra A := F_prime K (PowHA (List J)) (Bfine J) (PowHA (List J)).bot (fip J) A (fun l => ¬ A l)
    (gen_up _ (gen_top _ _) (fun l _ => K.lem (A l)))

theorem fineU_fine (b : J) : (fineU K J).mem (fun l => b ∈ l) := gen_of _ (Or.inl ⟨b, rfl⟩)

end IST

end Found

#print axioms Found.IST.fip
#print axioms Found.IST.fineU
#print axioms Found.IST.fineU_fine
#print axioms Found.IST.mL_holds
#print axioms Found.IST.mL_at
