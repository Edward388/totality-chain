/-
  T330 piece 463. found/Pnp463 -- the list of all region sequences of the iterated depth
  reduction, and its covering property (route W, algorithmic side: Impagliazzo, Matthews and
  Paturi 2012, Lemma 3.4 iterated).

  itL k n b f rhos lists the region sequences along the iteration of Pnp462: at each level the
  regions of the switching algorithm (Pnp446 regs) of the current circuit under the restriction of
  that level, followed by the region sequences of the step circuit. Every assignment consistent
  with all restrictions has a sequence in the list along which it lies in every region
  (it_cover); every listed sequence has one pair per restriction (it_len); so on a layered circuit
  with t + s levels and s restrictions every assignment is evaluated by a circuit with t levels
  taken from the list (it_eval).
    * bindL, consAll, itL, AllCons;
    * mem_appL, mem_appR, mem_bindL, mem_consAll, mem_consAll_inv, mem_bindL_inv, it_cover,
      it_len, it_eval.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp462
import found.Pnp329
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp446
import found.Pnp451
import found.Pnp461

namespace Found.Pnp463

open Found.Pnp329 (Cons)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp446 (regs)
open Found.Pnp451 (InReg cover)
open Found.Pnp461 (pre stepC)
open Found.Pnp462 (RR iterC GoodIt iter_ev)

def bindL {α β : Type} (g : α -> List β) : List α -> List β
  | [] => []
  | x :: xs => g x ++ bindL g xs

def consAll (r : RR) : List (List RR) -> List (List RR)
  | [] => []
  | x :: xs => (r :: x) :: consAll r xs

/-- All region sequences of the iteration, one pair per restriction. -/
def itL (k : Nat) : Nat -> Bool -> LC -> List (Nat -> Option Bool) -> List (List RR)
  | 0, _, _, _ => [[]]
  | _ + 1, _, _, [] => [[]]
  | n + 1, b, f, rho :: rhos =>
      bindL (fun pm => consAll (rho, pm) (itL k n b (stepC k n b f rho pm) rhos))
        (regs k (lvD (pre (n + 1) b f)) rho)

def AllCons (a : Nat -> Bool) : List (Nat -> Option Bool) -> Prop
  | [] => True
  | rho :: rhos => Cons a rho /\ AllCons a rhos

theorem mem_appL {α : Type} {x : α} : forall (l1 l2 : List α), x ∈ l1 -> x ∈ l1 ++ l2
  | [], _, h => nomatch h
  | _ :: _, _, .head _ => .head _
  | _ :: t, l2, .tail _ h => .tail _ (mem_appL t l2 h)

theorem mem_appR {α : Type} {x : α} : forall (l1 l2 : List α), x ∈ l2 -> x ∈ l1 ++ l2
  | [], _, h => h
  | _ :: t, l2, h => .tail _ (mem_appR t l2 h)

theorem mem_bindL {α β : Type} (g : α -> List β) {y : β} : forall (l : List α) (x : α),
    x ∈ l -> y ∈ g x -> y ∈ bindL g l
  | [], _, h, _ => nomatch h
  | _ :: xs, _, .head _, hy => mem_appL _ (bindL g xs) hy
  | z :: xs, x, .tail _ h, hy => mem_appR (g z) _ (mem_bindL g xs x h hy)

theorem mem_consAll (r : RR) {x : List RR} : forall L : List (List RR), x ∈ L -> (r :: x) ∈ consAll r L
  | [], h => nomatch h
  | _ :: _, .head _ => .head _
  | _ :: t, .tail _ h => .tail _ (mem_consAll r t h)

theorem mem_app_inv {α : Type} {x : α} : forall (l1 l2 : List α), x ∈ l1 ++ l2 -> x ∈ l1 \/ x ∈ l2
  | [], _, h => Or.inr h
  | _ :: _, _, .head _ => Or.inl (.head _)
  | _ :: t, l2, .tail _ h =>
    match mem_app_inv t l2 h with
    | Or.inl h' => Or.inl (.tail _ h')
    | Or.inr h' => Or.inr h'

theorem mem_bindL_inv {α β : Type} (g : α -> List β) {y : β} : forall l : List α,
    y ∈ bindL g l -> Exists fun x => x ∈ l /\ y ∈ g x
  | [], h => nomatch h
  | z :: xs, h =>
    match mem_app_inv (g z) (bindL g xs) h with
    | Or.inl h' => ⟨z, .head _, h'⟩
    | Or.inr h' =>
      match mem_bindL_inv g xs h' with
      | ⟨x, hx, hy⟩ => ⟨x, .tail _ hx, hy⟩

theorem mem_consAll_inv (r : RR) {y : List RR} : forall L : List (List RR), y ∈ consAll r L ->
    Exists fun x => x ∈ L /\ y = r :: x
  | [], h => nomatch h
  | x0 :: t, h => by
    have h' : y ∈ (r :: x0) :: consAll r t := h
    cases Found.Pnp115.mem_cons_cases h' with
    | inl e => exact ⟨x0, List.Mem.head _, e⟩
    | inr h2 =>
      obtain ⟨x, hx, e⟩ := mem_consAll_inv r t h2
      exact ⟨x, List.Mem.tail _ hx, e⟩

/-- Every consistent assignment lies along some listed region sequence. -/
theorem it_cover (k : Nat) (a : Nat -> Bool) : forall (n : Nat) (b : Bool) (f : LC)
    (rhos : List (Nat -> Option Bool)), AllCons a rhos ->
    Exists fun rs => rs ∈ itL k n b f rhos /\ GoodIt k a n b f rs
  | 0, _, _, _, _ => ⟨[], .head _, trivial⟩
  | _ + 1, _, _, [], _ => ⟨[], .head _, trivial⟩
  | n + 1, b, f, rho :: rhos, ⟨hc, hcs⟩ => by
    obtain ⟨pm, hm, hin⟩ := cover k a (lvD (pre (n + 1) b f)) rho hc
    obtain ⟨rs, hrs, hg⟩ := it_cover k a n b (stepC k n b f rho pm) rhos hcs
    refine ⟨(rho, pm) :: rs, ?_, ⟨hc, hin, hg⟩⟩
    exact mem_bindL (fun pm => consAll (rho, pm) (itL k n b (stepC k n b f rho pm) rhos))
      (regs k (lvD (pre (n + 1) b f)) rho) pm hm (mem_consAll (rho, pm) _ hrs)

/-- Listed sequences have one pair per restriction (when there are at most n restrictions). -/
theorem it_len (k : Nat) : forall (n : Nat) (b : Bool) (f : LC) (rhos : List (Nat -> Option Bool))
    (rs : List RR), rs ∈ itL k n b f rhos -> rhos.length <= n -> rs.length = rhos.length
  | 0, _, _, [], rs, h, _ => by
    cases h with
    | head => rfl
    | tail _ h' => cases h'
  | 0, _, _, _ :: _, _, _, hl => by cases hl
  | _ + 1, _, _, [], rs, h, _ => by
    cases h with
    | head => rfl
    | tail _ h' => cases h'
  | n + 1, b, f, rho :: rhos, rs, h, hl => by
    obtain ⟨pm, _, h2⟩ := mem_bindL_inv _ _ h
    obtain ⟨x, hx, e⟩ := mem_consAll_inv _ _ h2
    rw [e]
    show x.length + 1 = rhos.length + 1
    rw [it_len k n b (stepC k n b f rho pm) rhos x hx (Nat.le_of_succ_le_succ hl)]

/-- Depth reduction of a whole layered circuit on the listed regions. -/
theorem it_eval (k t s : Nat) (a : Nat -> Bool) (b : Bool) (f : LC) (rhos : List (Nat -> Option Bool))
    (hl : Lay (t + s) b f) (hn : rhos.length = s) (hc : AllCons a rhos) :
    Exists fun rs => rs ∈ itL k (t + s) b f rhos /\
      Lay t b (iterC k (t + s) b f rs) /\ evC a (iterC k (t + s) b f rs) = evC a f := by
  obtain ⟨rs, hm, hg⟩ := it_cover k a (t + s) b f rhos hc
  have hle : rhos.length <= t + s := by
    rw [hn]; exact Nat.le_add_left s t
  have hlen : rs.length = s := (it_len k (t + s) b f rhos rs hm hle).trans hn
  exact ⟨rs, hm, iter_ev k t a b s f rs hl hlen hg⟩

end Found.Pnp463

#print axioms Found.Pnp463.mem_appL
#print axioms Found.Pnp463.mem_appR
#print axioms Found.Pnp463.mem_bindL
#print axioms Found.Pnp463.mem_consAll
#print axioms Found.Pnp463.mem_app_inv
#print axioms Found.Pnp463.mem_bindL_inv
#print axioms Found.Pnp463.mem_consAll_inv
#print axioms Found.Pnp463.it_cover
#print axioms Found.Pnp463.it_len
#print axioms Found.Pnp463.it_eval
