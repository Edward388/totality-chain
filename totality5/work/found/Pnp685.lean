/-
  T330 piece 685. found/Pnp685 -- renaming the variables of the layer formulas (route (a)-3, step
  (a3-1): the formulas LF of a layered machine (Pnp314) placed on wire numbers of a circuit).

  renF g F renames the variables of F by g; its value is the value of F under the composed
  assignment (ev_renF). VarsP P F says every variable of F satisfies P; the Shannon expansion over
  vs reads only variables of vs (vars_tabV). Every variable of the layer formula LF of cell j <= W
  is a cell at most W and a bit below k (vars_LF), so after renaming the cell (c, b) to the wire
  o + c * k + b it reads only wires below o + (W + 1) * k (reads_renF): one layer of the circuit
  reads only the previous layer.
    * renF, VarsP; ev_renF, vars_tabV, mem_cv, left_le, mem_wv, vars_LF, reads_renF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp682
import found.Pnp678
import found.Pnp362

namespace Found.Pnp685

open Found.Pnp9 (leftIdx)
open Found.Pnp314 (FmV evV tabV cv wv LF selF)
open Found.Pnp682 (ReadsLt)
open Found.Pnp362 (mem_app_inv)

/-- Rename the variables. -/
def renF {A B : Type} (g : A -> B) : FmV A -> FmV B
  | .var v => .var (g v)
  | .cst b => .cst b
  | .neg f => .neg (renF g f)
  | .and f h => .and (renF g f) (renF g h)
  | .or f h => .or (renF g f) (renF g h)

/-- Every variable satisfies P. -/
def VarsP {A : Type} (P : A -> Prop) : FmV A -> Prop
  | .var v => P v
  | .cst _ => True
  | .neg f => VarsP P f
  | .and f h => VarsP P f /\ VarsP P h
  | .or f h => VarsP P f /\ VarsP P h

theorem ev_renF {A B : Type} (g : A -> B) (a : B -> Bool) : forall F : FmV A, evV a (renF g F) = evV (fun v => a (g v)) F
  | .var _ => rfl
  | .cst _ => rfl
  | .neg f => congrArg (fun b => !b) (ev_renF g a f)
  | .and f h => by
    show (evV a (renF g f) && evV a (renF g h)) = (evV _ f && evV _ h)
    rw [ev_renF g a f, ev_renF g a h]
  | .or f h => by
    show (evV a (renF g f) || evV a (renF g h)) = (evV _ f || evV _ h)
    rw [ev_renF g a f, ev_renF g a h]

theorem vars_tabV {A : Type} (P : A -> Prop) : forall (vs : List A) (g : List Bool -> Bool),
    (forall v, v ∈ vs -> P v) -> VarsP P (tabV vs g)
  | [], _, _ => True.intro
  | v :: vs, _, h =>
    have hv : P v := h v (List.Mem.head vs)
    have h' : forall w, w ∈ vs -> P w := fun w hw => h w (List.Mem.tail v hw)
    ⟨⟨hv, vars_tabV P vs _ h'⟩, ⟨hv, vars_tabV P vs _ h'⟩⟩

theorem mem_cv (c : Nat) : forall (s n : Nat) (p : Nat × Nat), p ∈ cv c s n -> p.1 = c /\ p.2 < s + n
  | _, 0, _, h => nomatch h
  | s, n + 1, p, h => by
    cases h with
    | head => exact ⟨rfl, Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.succ_le_succ (Nat.le_add_right s n))⟩
    | tail _ h' =>
      have q := mem_cv c (s + 1) n p h'
      refine ⟨q.1, ?_⟩
      have e : s + 1 + n = s + (n + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 n]
      rw [<- e]; exact q.2

theorem left_le (W : Nat) : forall j, j <= W -> leftIdx W j <= W
  | 0, _ => Nat.le_refl W
  | _ + 1, h => Nat.le_of_succ_le h

theorem mem_wv (k W j : Nat) (hj : j < W) (p : Nat × Nat) (h : p ∈ wv k W j) : p.1 <= W /\ p.2 < k := by
  have e0 : forall c (q : Nat × Nat), q ∈ cv c 0 k -> q.1 = c /\ q.2 < k := fun c q hq => by
    have r := mem_cv c 0 k q hq
    rw [Nat.zero_add] at r
    exact r
  cases mem_app_inv _ _ h with
  | inl h1 =>
    have r := e0 _ p h1
    exact ⟨by rw [r.1]; exact left_le W j (Nat.le_of_lt hj), r.2⟩
  | inr h2 =>
    cases mem_app_inv _ _ h2 with
    | inl h3 =>
      have r := e0 _ p h3
      exact ⟨by rw [r.1]; exact Nat.le_of_lt hj, r.2⟩
    | inr h4 =>
      have r := e0 _ p h4
      exact ⟨by rw [r.1]; exact hj, r.2⟩

/-- Every variable of the layer formula of cell j <= W is a cell at most W and a bit below k. -/
theorem vars_LF (delta : List Bool -> Nat -> Bool) (k W j b : Nat) (hj : j <= W) :
    VarsP (fun p : Nat × Nat => p.1 <= W /\ p.2 < k) (LF delta k W j b) := by
  show VarsP _ (selF _ (Nat.beq j W) (.cst false) (tabV (wv k W j) (fun x => delta x b)))
  cases e : Nat.beq j W with
  | true => exact True.intro
  | false =>
    have hlt : j < W := by
      cases Nat.lt_or_ge j W with
      | inl q => exact q
      | inr q =>
        rw [Nat.le_antisymm hj q, Found.Pnp678.beq_self W] at e
        exact Bool.noConfusion e
    exact vars_tabV _ (wv k W j) _ (fun p hp => mem_wv k W j hlt p hp)

/-- Renamed to wires that are each below n, the formula reads only wires below n. -/
theorem reads_renF {A : Type} (P : A -> Prop) (g : A -> Sum Nat Nat) (n : Nat)
    (hg : forall v, P v -> ReadsLt n (.var (g v))) : forall F : FmV A, VarsP P F -> ReadsLt n (renF g F)
  | .var v, h => hg v h
  | .cst _, _ => True.intro
  | .neg f, h => reads_renF P g n hg f h
  | .and f h', h => ⟨reads_renF P g n hg f h.1, reads_renF P g n hg h' h.2⟩
  | .or f h', h => ⟨reads_renF P g n hg f h.1, reads_renF P g n hg h' h.2⟩

end Found.Pnp685

#print axioms Found.Pnp685.ev_renF
#print axioms Found.Pnp685.vars_tabV
#print axioms Found.Pnp685.mem_cv
#print axioms Found.Pnp685.left_le
#print axioms Found.Pnp685.mem_wv
#print axioms Found.Pnp685.vars_LF
#print axioms Found.Pnp685.reads_renF
