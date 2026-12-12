/-
  T330 piece 359. found/Pnp359 -- tools for the multi-block decoding invariant (route W,
  algorithmic side: twenty-second piece toward satisfiability of bounded-depth circuits).

  Writing free variables extends: if c extends a and every variable of q is free in a, then c
  extended by q extends a (ext_updL_free). A variable written by q has a value that depends only on q
  (updL_in, with onL w q telling whether q writes w). Two assignments that agree at w still agree
  at w after the same list (updL_agree).
    * onL;
    * ext_updL_free, onL_false, onL_true, updL_in, updL_agree.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp358

namespace Found.Pnp359

open Found.Pnp327 (upd upd_same upd_other)
open Found.Pnp329 (beq_eq)
open Found.Pnp335 (Ext)
open Found.Pnp344 (updL)
open Found.Pnp115 (beq_self mem_cons_cases)

/-- Writing variables free in a keeps every value of a. -/
theorem ext_updL_free (a : Nat -> Option Bool) : forall (q : List (Nat × Bool)) (c : Nat -> Option Bool),
    Ext a c -> (forall x, x ∈ q -> a x.1 = none) -> Ext a (updL c q)
  | [], _, h, _ => h
  | (v, b) :: q, c, h, hq => by
    refine ext_updL_free a q (upd c v b) (fun w x hw => ?_) (fun x hx => hq x (List.Mem.tail _ hx))
    cases e : Nat.beq w v with
    | true =>
      have hv : a v = none := hq (v, b) (List.Mem.head q)
      rw [beq_eq w v e, hv] at hw; cases hw
    | false => rw [upd_other c v w b e]; exact h w x hw

/-- Whether some pair of q is on w. -/
def onL (w : Nat) : List (Nat × Bool) -> Bool
  | [] => false
  | x :: q => Nat.beq w x.1 || onL w q

theorem onL_false (w : Nat) : forall q : List (Nat × Bool), onL w q = false ->
    forall x, x ∈ q -> Nat.beq w x.1 = false
  | [], _, _, hx => nomatch hx
  | y :: q, h, x, hx => by
    have h' : (Nat.beq w y.1 || onL w q) = false := h
    cases mem_cons_cases hx with
    | inl e => rw [e]; exact Found.Pnp351.or_false_l _ _ h'
    | inr hx' => exact onL_false w q (Found.Pnp351.or_false_r _ _ h') x hx'

theorem onL_true (w : Nat) : forall q : List (Nat × Bool), onL w q = true ->
    Exists fun x : Nat × Bool => x ∈ q /\ x.1 = w
  | [], h => nomatch h
  | y :: q, h => by
    have h' : (Nat.beq w y.1 || onL w q) = true := h
    cases e : Nat.beq w y.1 with
    | true => exact ⟨y, List.Mem.head q, (beq_eq w y.1 e).symm⟩
    | false =>
      rw [e] at h'
      obtain ⟨x, hx, ex⟩ := onL_true w q h'
      exact ⟨x, List.Mem.tail y hx, ex⟩

/-- A variable written by q gets the same value from any start. -/
theorem updL_in (w : Nat) : forall (q : List (Nat × Bool)) (c c' : Nat -> Option Bool),
    onL w q = true -> updL c q w = updL c' q w
  | [], _, _, h => nomatch h
  | (v, b) :: q, c, c', h => by
    show updL (upd c v b) q w = updL (upd c' v b) q w
    cases eq : onL w q with
    | true => exact updL_in w q (upd c v b) (upd c' v b) eq
    | false =>
      have hv : Nat.beq w v = true := by
        have h' : (Nat.beq w v || onL w q) = true := h
        rw [eq] at h'
        cases e : Nat.beq w v with
        | true => rfl
        | false => rw [e] at h'; cases h'
      rw [Found.Pnp351.updL_out w q (upd c v b) (onL_false w q eq),
        Found.Pnp351.updL_out w q (upd c' v b) (onL_false w q eq), beq_eq w v hv,
        upd_same c v b, upd_same c' v b]

/-- Agreement at w survives the same list. -/
theorem updL_agree (w : Nat) : forall (q : List (Nat × Bool)) (c c' : Nat -> Option Bool),
    c w = c' w -> updL c q w = updL c' q w := by
  intro q c c' h
  cases eq : onL w q with
  | true => exact updL_in w q c c' eq
  | false =>
    rw [Found.Pnp351.updL_out w q c (onL_false w q eq), Found.Pnp351.updL_out w q c' (onL_false w q eq)]
    exact h

end Found.Pnp359

#print axioms Found.Pnp359.onL
#print axioms Found.Pnp359.ext_updL_free
#print axioms Found.Pnp359.onL_false
#print axioms Found.Pnp359.onL_true
#print axioms Found.Pnp359.updL_in
#print axioms Found.Pnp359.updL_agree
