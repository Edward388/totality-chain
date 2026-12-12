/-
  T330 piece 360. found/Pnp360 -- one step of the multi-block decoder (route W, algorithmic side:
  twenty-third piece toward satisfiability of bounded-depth circuits).

  The state before block j is a = rho pi_1 ... pi_{j-1}; the code still to be read is
  r = a sigma_j sigma_{j+1} ... = updL (updL a (sig t B)) q, where q (the later sigmas) writes only
  variables free in a pi_j. Then (i) the first term not falsified by r is t, at position |D1|
  (step_find); (ii) freeing B in r and writing the true answers pi_j gives, pointwise, the next state
  updL (updL a pi_j) q (step_next).
    * written_some, step_ext, step_notF, step_find, step_next.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp359

namespace Found.Pnp360

open Found.Pnp327 (upd upd_same upd_other)
open Found.Pnp329 (beq_eq)
open Found.Pnp335 (Ext)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (falsT vs Asg)
open Found.Pnp344 (updL)
open Found.Pnp349 (firstNF firstNF_find)
open Found.Pnp350 (Cst lits_notF)
open Found.Pnp351 (updL_out)
open Found.Pnp352 (memB clr memB_of_mem mem_of_memB vs_mem)
open Found.Pnp358 (sig sig_mem sig_lits)
open Found.Pnp359 (ext_updL_free onL onL_false updL_in updL_agree)
open Found.Pnp115 (mem_cons_cases)

/-- A variable written by q is assigned afterwards. -/
theorem written_some (w : Nat) : forall (q : List (Nat × Bool)) (c : Nat -> Option Bool),
    onL w q = true -> Asg (updL c q) w
  | [], _, h => nomatch h
  | (v, b) :: q, c, h => by
    show Asg (updL (upd c v b) q) w
    cases eq : onL w q with
    | true => exact written_some w q (upd c v b) eq
    | false =>
      have hv : Nat.beq w v = true := by
        have h' : (Nat.beq w v || onL w q) = true := h
        rw [eq] at h'
        cases e : Nat.beq w v with
        | true => rfl
        | false => rw [e] at h'; cases h'
      refine ⟨b, ?_⟩
      rw [updL_out w q (upd c v b) (onL_false w q eq), beq_eq w v hv, upd_same c v b]

/-- q writes no variable assigned in c. -/
theorem not_written (c : Nat -> Option Bool) (q : List (Nat × Bool)) (hq : forall x, x ∈ q -> c x.1 = none)
    (w : Nat) (hw : Asg c w) : forall x, x ∈ q -> Nat.beq w x.1 = false := by
  intro x hx
  cases e : Nat.beq w x.1 with
  | false => rfl
  | true =>
    obtain ⟨b, hb⟩ := hw
    rw [beq_eq w x.1 e, hq x hx] at hb; cases hb

section
variable (a : Nat -> Option Bool) (t : Term) (B : List Nat) (pi q : List (Nat × Bool))
  (hBfree : forall v, v ∈ B -> a v = none)
  (hpiB : forall x, x ∈ pi -> x.1 ∈ B) (hBpi : forall v, v ∈ B -> onL v pi = true)
  (hq : forall x, x ∈ q -> updL a pi x.1 = none)

include hBfree hpiB hq in
theorem step_ext : Ext a (updL (updL a (sig t B)) q) := by
  have e1 : Ext a (updL a (sig t B)) :=
    ext_updL_free a (sig t B) a (fun _ _ h => h) (fun x hx => hBfree x.1 (sig_mem t B x hx).1)
  have epi : Ext a (updL a pi) :=
    ext_updL_free a pi a (fun _ _ h => h) (fun x hx => hBfree x.1 (hpiB x hx))
  refine ext_updL_free a q _ e1 (fun x hx => ?_)
  cases e : a x.1 with
  | none => rfl
  | some b =>
    have h2 : updL a pi x.1 = none := hq x hx
    rw [epi x.1 b e] at h2; cases h2

include hBfree hpiB hBpi hq in
theorem step_notF (hc : Cst t) (hf : falsT a t = false)
    (hcov : forall w, w ∈ vs t -> w ∈ B \/ Asg a w) :
    falsT (updL (updL a (sig t B)) q) t = false := by
  refine lits_notF _ t (fun l hl => ?_)
  have hX := sig_lits a t B hc hf hcov l hl
  have hasg : Asg (updL a pi) l.2 := by
    cases hcov l.2 (vs_mem t l hl) with
    | inl hb => exact written_some l.2 pi a (hBpi l.2 hb)
    | inr ha =>
      obtain ⟨b, hb⟩ := ha
      exact ⟨b, ext_updL_free a pi a (fun _ _ h => h) (fun x hx => hBfree x.1 (hpiB x hx)) l.2 b hb⟩
  rw [updL_out l.2 q _ (not_written (updL a pi) q hq l.2 hasg)]
  exact hX

include hBfree hpiB hBpi hq in
theorem step_find (hc : Cst t) (hf : falsT a t = false)
    (hcov : forall w, w ∈ vs t -> w ∈ B \/ Asg a w) (D1 D2 : DNF)
    (hD1 : forall u, u ∈ D1 -> falsT a u = true) :
    firstNF (updL (updL a (sig t B)) q) (D1 ++ t :: D2) = some D1.length :=
  firstNF_find a _ (step_ext a t B pi q hBfree hpiB hq) t D2
    (step_notF a t B pi q hBfree hpiB hBpi hq hc hf hcov) D1 hD1

include hBpi hq in
theorem step_next : forall w,
    updL (clr (updL (updL a (sig t B)) q) B) pi w = updL (updL a pi) q w := by
  intro w
  cases ew : onL w pi with
  | true =>
    rw [updL_out w q (updL a pi) (not_written (updL a pi) q hq w (written_some w pi a ew))]
    exact updL_in w pi _ a ew
  | false =>
    rw [updL_out w pi _ (onL_false w pi ew)]
    have hwB : memB w B = false := by
      cases e : memB w B with
      | false => rfl
      | true => rw [hBpi w (mem_of_memB w B e)] at ew; cases ew
    show (match memB w B with
      | true => none
      | false => updL (updL a (sig t B)) q w) = updL (updL a pi) q w
    rw [hwB]
    refine updL_agree w q _ _ ?_
    rw [updL_out w pi a (onL_false w pi ew)]
    refine updL_out w (sig t B) a (fun x hx => ?_)
    cases e : Nat.beq w x.1 with
    | false => rfl
    | true =>
      have h1 : x.1 ∈ B := (sig_mem t B x hx).1
      have h1' : w ∈ B := by rw [beq_eq w x.1 e]; exact h1
      rw [memB_of_mem w B h1'] at hwB; cases hwB
end

end Found.Pnp360

#print axioms Found.Pnp360.written_some
#print axioms Found.Pnp360.not_written
#print axioms Found.Pnp360.step_ext
#print axioms Found.Pnp360.step_notF
#print axioms Found.Pnp360.step_find
#print axioms Found.Pnp360.step_next
