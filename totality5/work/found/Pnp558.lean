/-
  T330 piece 558. found/Pnp558 -- one level of the depth reduction on a leaf of the adaptive tree,
  for every layered circuit (route W, algorithmic side: Pnp461.step_any with partial-cube regions
  and computed witness trees in place of the regions with side constraints).

  The switching algorithm sees pre (t + 1) b f (f, or its negation negC f when the leaves are CNFs,
  Pnp461). On a leaf sigma with witness list Ts fitting the leaf DNFs of that circuit, the step
  circuit stepL t b f Ts (the collapsed next-level circuit, negated back for CNF leaves) is layered
  with one level less and has the value of f on the region of sigma (stepL_any).
    * stepL; stepL_any.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp557
import found.Pnp461

namespace Found.Pnp558

open Found.Pnp329 (Cons)
open Found.Pnp337 (not_not')
open Found.Pnp339 (DT)
open Found.Pnp383 (LC evC col ev_col)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp460 (negC ev_neg lay_neg)
open Found.Pnp461 (kd pre alld_pre)
open Found.Pnp555 (Fit)
open Found.Pnp556 (nxK nxK_ev nxK_lay)

/-- The step circuit on a leaf of the adaptive tree. -/
def stepL (t : Nat) (b : Bool) (f : LC) (Ts : List DT) : LC :=
  match kd (t + 1) b with
  | true => col (nxK f Ts)
  | false => negC (col (nxK (negC f) Ts))

/-- One level of the depth reduction on a leaf of the adaptive tree. -/
theorem stepL_any (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f) (Ts : List DT)
    (sigma : Nat -> Option Bool) (hf : Fit k (lvD (pre (t + 1) b f)) Ts sigma) :
    Lay t b (stepL t b f Ts) /\ forall a, Cons a sigma -> evC a (stepL t b f Ts) = evC a f := by
  have hd := alld_pre (t + 1) b f hl
  unfold pre at hd hf
  unfold stepL
  cases e : kd (t + 1) b with
  | true =>
    rw [e] at hd hf
    exact ⟨nxK_lay k t b f hl hd Ts sigma hf, fun a hc => by rw [ev_col, nxK_ev k f hd Ts sigma hf a hc]⟩
  | false =>
    rw [e] at hd hf
    have hn := lay_neg (t + 1) b f hl
    have h1 := nxK_lay k t (!b) (negC f) hn hd Ts sigma hf
    refine ⟨?_, fun a hc => ?_⟩
    · have h4 := lay_neg t (!b) _ h1
      rw [not_not'] at h4
      exact h4
    · show evC a (negC (col (nxK (negC f) Ts))) = evC a f
      rw [ev_neg, ev_col, nxK_ev k (negC f) hd Ts sigma hf a hc, ev_neg, not_not']

end Found.Pnp558

#print axioms Found.Pnp558.stepL_any
