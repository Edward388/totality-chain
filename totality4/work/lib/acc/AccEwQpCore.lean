/-
  lib/acc/AccEwQpCore.lean — T46 shared library, P vs NP cell 4 (A3-EW, EW_qp of window 5, REQUESTS 2026-12-20 12:40):
  the last step of the easy-witness argument without excluded middle. The finder (AccFindHard.findH) decides at each
  length whether a hard instance exists. If a hard instance at length n gives a simulation that works at n (Sim n),
  and the hierarchy is in the strong form (an explicit N after which no simulation works), then from N on every
  length has easy witnesses:
    ew_eventually   find n = none ⇒ Easy n, find n = some _ ⇒ Sim n, ∃ N, ∀ n ≥ N, ¬ Sim n  ⊢  ∃ N, ∀ n ≥ N, Easy n
    ew_findH        the same with findH and findH_none: from N on, every witness of every instance has an easy formula
    ew_all          plus easy witnesses below N gives every length
  The weak hierarchy form ¬ (∀ N, ∃ n ≥ N, Sim n) gives only ¬ (∀ N, ∃ n ≥ N, hard at n); passing from it to
  ∃ N, ∀ n ≥ N, easy needs a principle (Markov/LPO type), so the strong form is the one to state.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFindHard

namespace LibAccEwQpCore
open Found.Pnp815 LibAccFindHard LibAccEncLenA LibAccTabP LibAccModelTr LibAccHardExists LibAccEwAF2

theorem ew_eventually {α : Type} (find : Nat → Option α) (Easy Sim : Nat → Prop)
    (hnone : ∀ n, find n = none → Easy n) (hsim : ∀ n x, find n = some x → Sim n)
    (hier : ∃ N, ∀ n, N ≤ n → ¬ Sim n) : ∃ N, ∀ n, N ≤ n → Easy n :=
  match hier with
  | ⟨N, hN⟩ => ⟨N, fun n hn =>
    match h : find n with
    | none => hnone n h
    | some x => absurd (hsim n x h) (hN n hn)⟩

/-- easy witnesses at length l for the verifier V (the conclusion of findH_none). -/
def EasyAt (V : List Bool → List Bool → Bool) (w Mh d Fb B l : Nat) : Prop :=
  ∀ x : List Bool, x.length = l → ∀ y0 : List Bool, y0.length = 2 ^ w → V x y0 = true →
    ∃ f : AF, ModLe Mh f ∧ dpA f ≤ d + 2 ∧ mzP f < Fb ∧ (encAP f []).length < B ∧ V x (tabA w f) = true

/-- **Easy witnesses from N on**, with the finder of AccFindHard (parameters may depend on the length). -/
theorem ew_findH (V : List Bool → List Bool → Bool) (w Mh d Fb B : Nat → Nat) (Sim : Nat → Prop)
    (hsim : ∀ n x, findH V n (w n) (Mh n) (d n) (Fb n) (B n) = some x → Sim n)
    (hier : ∃ N, ∀ n, N ≤ n → ¬ Sim n) :
    ∃ N, ∀ n, N ≤ n → EasyAt V (w n) (Mh n) (d n) (Fb n) (B n) n :=
  ew_eventually (fun n => findH V n (w n) (Mh n) (d n) (Fb n) (B n)) _ Sim
    (fun n h x hx y0 hy hV => findH_none V n (w n) (Mh n) (d n) (Fb n) (B n) h x hx y0 hy hV) hsim hier

theorem ew_all (Easy : Nat → Prop) (N : Nat) (hbig : ∀ n, N ≤ n → Easy n) (hsmall : ∀ n, n < N → Easy n) :
    ∀ n, Easy n := fun n =>
  match Nat.lt_or_ge n N with
  | .inl h => hsmall n h
  | .inr h => hbig n h

/-- the weak hierarchy form only removes "hard infinitely often". -/
theorem ew_weak {α : Type} (find : Nat → Option α) (Sim : Nat → Prop) (hsim : ∀ n x, find n = some x → Sim n)
    (hier : ¬ ∀ N, ∃ n, N ≤ n ∧ Sim n) : ¬ ∀ N, ∃ n, N ≤ n ∧ ∃ x, find n = some x := fun h =>
  hier (fun N => match h N with
    | ⟨n, hn, x, hx⟩ => ⟨n, hn, hsim n x hx⟩)

end LibAccEwQpCore

#print axioms LibAccEwQpCore.ew_eventually
#print axioms LibAccEwQpCore.ew_findH
#print axioms LibAccEwQpCore.ew_all
#print axioms LibAccEwQpCore.ew_weak
