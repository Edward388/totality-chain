/-
  T330 piece 461. found/Pnp461 -- one level of the depth reduction for every layered circuit
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.4).

  The kind of the leaves of a layered circuit Lay t b f is fixed by t and b: kd 0 b = b and
  kd (t + 1) b = kd t (!b); the leaves are DNFs when kd t b = true (lay_alld) and CNFs otherwise
  (lay_allc). The circuit seen by the switching algorithm is pre f = f for DNF leaves and negC f
  for CNF leaves (Pnp460), whose leaves are DNFs. On the region pm of an assignment, the step
  circuit stepC k t b f rho pm (the collapsed region circuit, negated back for CNF leaves) is
  layered with one level less, has leaves of width at most k, and has the value of f (step_any).
    * kd, pre, stepC;
    * kd_succ, alldL_of, allcL_of, lay_alld, lay_allc, alld_pre, step_any.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp460
import found.Pnp329
import found.Pnp337
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp451
import found.Pnp456
import found.Pnp457
import found.Pnp459

namespace Found.Pnp461

open Found.Pnp329 (Cons)
open Found.Pnp337 (not_not')
open Found.Pnp383 (LC evC col)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp451 (InReg)
open Found.Pnp456 (AllD AllDL)
open Found.Pnp457 (regC)
open Found.Pnp459 (Wd lay_region)
open Found.Pnp460 (negC AllC AllCL ev_neg lay_neg wd_neg alld_neg)

def kd : Nat -> Bool -> Bool
  | 0, b => b
  | t + 1, b => kd t (!b)

theorem kd_succ (t : Nat) (b : Bool) : kd (t + 1) b = kd t (!b) := rfl

theorem alldL_of : forall l : List LC, (forall x, x ∈ l -> AllD x) -> AllDL l
  | [], _ => True.intro
  | x :: l, h => And.intro (h x (List.Mem.head l)) (alldL_of l (fun y hy => h y (List.Mem.tail x hy)))

theorem allcL_of : forall l : List LC, (forall x, x ∈ l -> AllC x) -> AllCL l
  | [], _ => True.intro
  | x :: l, h => And.intro (h x (List.Mem.head l)) (allcL_of l (fun y hy => h y (List.Mem.tail x hy)))

theorem lay_alld : forall (t : Nat) (b : Bool) (f : LC), Lay t b f -> kd t b = true -> AllD f
  | 0, true, f, h, _ => by
    obtain ⟨D, e⟩ := h
    subst e
    exact True.intro
  | 0, false, _, _, hk => by cases hk
  | t + 1, true, f, h, hk => by
    obtain ⟨g, l, e, hl⟩ := h
    subst e
    exact alldL_of (g :: l) (fun x hx => lay_alld t false x (hl x hx) hk)
  | t + 1, false, f, h, hk => by
    obtain ⟨g, l, e, hl⟩ := h
    subst e
    exact alldL_of (g :: l) (fun x hx => lay_alld t true x (hl x hx) hk)

theorem lay_allc : forall (t : Nat) (b : Bool) (f : LC), Lay t b f -> kd t b = false -> AllC f
  | 0, false, f, h, _ => by
    obtain ⟨C, e⟩ := h
    subst e
    exact True.intro
  | 0, true, _, _, hk => by cases hk
  | t + 1, true, f, h, hk => by
    obtain ⟨g, l, e, hl⟩ := h
    subst e
    exact allcL_of (g :: l) (fun x hx => lay_allc t false x (hl x hx) hk)
  | t + 1, false, f, h, hk => by
    obtain ⟨g, l, e, hl⟩ := h
    subst e
    exact allcL_of (g :: l) (fun x hx => lay_allc t true x (hl x hx) hk)

/-- The circuit given to the switching algorithm: its leaves are DNFs. -/
def pre (t : Nat) (b : Bool) (f : LC) : LC :=
  match kd t b with
  | true => f
  | false => negC f

/-- The step circuit on the region pm. -/
def stepC (k t : Nat) (b : Bool) (f : LC) (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool) : LC :=
  match kd (t + 1) b with
  | true => col (regC k f rho pm)
  | false => negC (col (regC k (negC f) rho pm))

theorem alld_pre (t : Nat) (b : Bool) (f : LC) (h : Lay t b f) : AllD (pre t b f) := by
  unfold pre
  cases e : kd t b with
  | true => exact lay_alld t b f h e
  | false => exact alld_neg f (lay_allc t b f h e)

/-- One level of the depth reduction on the region of an assignment. -/
theorem step_any (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f) (a : Nat -> Bool)
    (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool) (hc : Cons a rho)
    (hr : InReg k a (lvD (pre (t + 1) b f)) rho pm) :
    Lay t b (stepC k t b f rho pm) /\ Wd k (stepC k t b f rho pm) /\ evC a (stepC k t b f rho pm) = evC a f := by
  have hd := alld_pre (t + 1) b f hl
  unfold pre at hd hr
  unfold stepC
  cases e : kd (t + 1) b with
  | true =>
    rw [e] at hd hr
    exact lay_region k t b f hl hd a rho pm hc hr
  | false =>
    rw [e] at hd hr
    have hn := lay_neg (t + 1) b f hl
    obtain ⟨h1, h2, h3⟩ := lay_region k t (!b) (negC f) hn hd a rho pm hc hr
    refine ⟨?_, wd_neg k (col (regC k (negC f) rho pm)) h2, ?_⟩
    · have h4 := lay_neg t (!b) _ h1
      rw [not_not'] at h4
      exact h4
    · show evC a (negC (col (regC k (negC f) rho pm))) = evC a f
      rw [ev_neg, h3, ev_neg, not_not']

end Found.Pnp461

#print axioms Found.Pnp461.kd_succ
#print axioms Found.Pnp461.lay_alld
#print axioms Found.Pnp461.alldL_of
#print axioms Found.Pnp461.lay_allc
#print axioms Found.Pnp461.allcL_of
#print axioms Found.Pnp461.alld_pre
#print axioms Found.Pnp461.step_any
