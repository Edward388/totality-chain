/-
  T330 piece 352. found/Pnp352 -- the decoder recovers rho from the code (route W, algorithmic
  side: fifteenth piece toward satisfiability of bounded-depth circuits; the last step of one
  round of Razborov's decoding).

  clr r B frees the variables of the list B. Let t be a term not falsified by rho, B a list of
  variables free in rho such that every variable of t is in B or assigned in rho (the situation
  after a full block of the canonical tree, Pnp347). Then freeing B in rho extended by trueL t gives
  back rho, pointwise (clr_code).
    * memB, clr;
    * memB_of_mem, mem_of_memB, mem_vs, vs_mem, clr_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp351

namespace Found.Pnp352

open Found.Pnp329 (beq_eq)
open Found.Pnp337 (Term)
open Found.Pnp339 (falsT vs Asg)
open Found.Pnp344 (updL)
open Found.Pnp350 (trueL trueL_mem)
open Found.Pnp351 (ext_trueL updL_out)
open Found.Pnp115 (beq_self mem_cons_cases)

def memB (w : Nat) : List Nat -> Bool
  | [] => false
  | v :: B => Nat.beq w v || memB w B

/-- Free the variables of B. -/
def clr (r : Nat -> Option Bool) (B : List Nat) : Nat -> Option Bool := fun w =>
  match memB w B with
  | true => none
  | false => r w

theorem memB_of_mem (w : Nat) : forall B : List Nat, w ∈ B -> memB w B = true
  | [], h => nomatch h
  | v :: B, h => by
    show (Nat.beq w v || memB w B) = true
    cases mem_cons_cases h with
    | inl e => rw [e, beq_self v]; rfl
    | inr h' => rw [memB_of_mem w B h']; cases Nat.beq w v <;> rfl

theorem mem_of_memB (w : Nat) : forall B : List Nat, memB w B = true -> w ∈ B
  | [], h => nomatch h
  | v :: B, h => by
    have h' : (Nat.beq w v || memB w B) = true := h
    cases e : Nat.beq w v with
    | true => rw [beq_eq w v e]; exact List.Mem.head B
    | false =>
      rw [e] at h'
      exact List.Mem.tail v (mem_of_memB w B h')

theorem mem_vs : forall (t : Term) (w : Nat), w ∈ vs t ->
    Exists fun l : Bool × Nat => l ∈ t /\ l.2 = w
  | [], _, h => nomatch h
  | m :: t, w, h => by
    cases mem_cons_cases h with
    | inl e => exact ⟨m, List.Mem.head t, e.symm⟩
    | inr h' =>
      obtain ⟨l, hl, e⟩ := mem_vs t w h'
      exact ⟨l, List.Mem.tail m hl, e⟩

theorem vs_mem : forall (t : Term) (l : Bool × Nat), l ∈ t -> l.2 ∈ vs t
  | [], _, h => nomatch h
  | m :: t, l, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr h' => exact List.Mem.tail _ (vs_mem t l h')

/-- Freeing the block's variables in the code gives back rho. -/
theorem clr_code (rho : Nat -> Option Bool) (t : Term) (B : List Nat)
    (hf : falsT rho t = false) (hB : forall w, w ∈ B -> rho w = none)
    (hcov : forall w, w ∈ vs t -> w ∈ B \/ Asg rho w) :
    forall w, clr (updL rho (trueL t)) B w = rho w := by
  intro w
  show (match memB w B with
    | true => none
    | false => updL rho (trueL t) w) = rho w
  cases eb : memB w B with
  | true => exact (hB w (mem_of_memB w B eb)).symm
  | false =>
    show updL rho (trueL t) w = rho w
    cases ev : memB w (vs t) with
    | true =>
      cases hcov w (mem_of_memB w (vs t) ev) with
      | inl hb => rw [memB_of_mem w B hb] at eb; cases eb
      | inr ha =>
        obtain ⟨b, hb⟩ := ha
        rw [hb]; exact ext_trueL rho t hf w b hb
    | false =>
      refine updL_out w (trueL t) rho (fun x hx => ?_)
      obtain ⟨l, hl, e⟩ := trueL_mem t x hx
      rw [e]
      cases ew : Nat.beq w l.2 with
      | false => rfl
      | true =>
        have h1 : w ∈ vs t := by rw [beq_eq w l.2 ew]; exact vs_mem t l hl
        rw [memB_of_mem w (vs t) h1] at ev; cases ev

end Found.Pnp352

#print axioms Found.Pnp352.memB
#print axioms Found.Pnp352.clr
#print axioms Found.Pnp352.memB_of_mem
#print axioms Found.Pnp352.mem_of_memB
#print axioms Found.Pnp352.mem_vs
#print axioms Found.Pnp352.vs_mem
#print axioms Found.Pnp352.clr_code
