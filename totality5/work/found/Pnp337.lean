/-
  T330 piece 337. found/Pnp337 -- counting satisfying assignments of a DNF faster than
  exhaustive enumeration (route W, algorithmic side: #SAT for both depth-2 circuit forms).

  A DNF is a list of terms (conjunctions of literals). Negating every literal of a term gives a
  clause that is true exactly when the term is false (negT, clause_negT), so the CNF negD D is the
  negation of the DNF D (cnf_negD). The completions of a partial assignment split into those that
  satisfy P and those that satisfy not P (cmp_compl: their numbers add up to 2^free). Hence the
  number of satisfying assignments of D is 2^n minus the count of the CNF negD D, and the search of
  Pnp336 computes it with the same leaf bound (dnf_count): on q(k+2)+r variables and terms of at
  most k+1 literals on distinct variables, below 2^n by any constant factor C once q >= C d,
  d = 2^(k+2) - 1.
    * Term, DNF, evalTerm, evalDNF, PD, negL, negT, negD;
    * lit_negL, clause_negT, cnf_negD, not_not', cmp_compl, mem_map', dist_negT, vb_negT,
      len_negT, neg_ok, dnf_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp336

namespace Found.Pnp337

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp327 (upd free isNone)
open Found.Pnp328 (Dist VB free_none)
open Found.Pnp9 (pow2)
open Found.Pnp335 (cmp b2n PF)
open Found.Pnp336 (countC)

/-- A term: a conjunction of literals. -/
abbrev Term := List Lit
/-- A DNF: a disjunction of terms. -/
abbrev DNF := List Term

def evalTerm (a : Nat -> Bool) : Term -> Bool
  | [] => true
  | l :: t => evalLit a l && evalTerm a t

def evalDNF (a : Nat -> Bool) : DNF -> Bool
  | [] => false
  | t :: D => evalTerm a t || evalDNF a D

def PD (D : DNF) : (Nat -> Bool) -> Bool := fun a => evalDNF a D

def negL (l : Lit) : Lit := (!l.1, l.2)
def negT (t : Term) : Clause := t.map negL
def negD (D : DNF) : CNF := D.map negT

theorem not_not' : forall b : Bool, (!(!b)) = b
  | true => rfl
  | false => rfl

theorem lit_negL (a : Nat -> Bool) (l : Lit) : evalLit a (negL l) = !evalLit a l := by
  cases l with
  | mk s v =>
    cases s with
    | true => rfl
    | false => exact (not_not' (a v)).symm

theorem or_not : forall x y : Bool, ((!x) || (!y)) = !(x && y)
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem and_not : forall x y : Bool, ((!x) && (!y)) = !(x || y)
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem clause_negT (a : Nat -> Bool) : forall t : Term, evalClause a (negT t) = !evalTerm a t
  | [] => rfl
  | l :: t => by
    show (evalLit a (negL l) || evalClause a (negT t)) = !(evalLit a l && evalTerm a t)
    rw [lit_negL, clause_negT a t, or_not]

theorem cnf_negD (a : Nat -> Bool) : forall D : DNF, evalCNF a (negD D) = !evalDNF a D
  | [] => rfl
  | t :: D => by
    show (evalClause a (negT t) && evalCNF a (negD D)) = !(evalTerm a t || evalDNF a D)
    rw [clause_negT, cnf_negD a D, and_not]

/-- The completions satisfying P and those satisfying Q = not P add up to 2^free. -/
theorem cmp_compl (P Q : (Nat -> Bool) -> Bool) (hQ : forall a, Q a = !P a) :
    forall (n : Nat) (rho : Nat -> Option Bool), cmp P n rho + cmp Q n rho = pow2 (free rho n)
  | 0, rho => by
    show b2n (P (Found.Pnp329.ext rho)) + b2n (Q (Found.Pnp329.ext rho)) = 1
    rw [hQ]
    cases P (Found.Pnp329.ext rho) with
    | true => rfl
    | false => rfl
  | n + 1, rho => by
    cases h : rho n with
    | some b =>
      rw [Found.Pnp335.cmp_some P n rho b h, Found.Pnp335.cmp_some Q n rho b h]
      show cmp P n rho + cmp Q n rho = pow2 (free rho n + isNone (rho n))
      rw [h]
      exact cmp_compl P Q hQ n rho
    | none =>
      rw [Found.Pnp335.cmp_none P n rho h, Found.Pnp335.cmp_none Q n rho h, Found.Pnp335.add4,
        cmp_compl P Q hQ n (upd rho n true), cmp_compl P Q hQ n (upd rho n false),
        Found.Pnp335.free_upd_ge, Found.Pnp335.free_upd_ge]
      show pow2 (free rho n) + pow2 (free rho n) = pow2 (free rho n + isNone (rho n))
      rw [h]
      rfl

theorem mem_map' {A B : Type} (f : A -> B) : forall (xs : List A) (y : B), y ∈ xs.map f ->
    Exists fun x => x ∈ xs /\ y = f x
  | [], _, h => by cases h
  | x :: xs, y, h => by
    have h' : y ∈ f x :: xs.map f := h
    cases h' with
    | head => exact Exists.intro x (And.intro (List.Mem.head _) rfl)
    | tail _ h2 =>
      have ⟨x', hx', e⟩ := mem_map' f xs y h2
      exact Exists.intro x' (And.intro (List.Mem.tail _ hx') e)

theorem dist_negT : forall t : Term, Dist t -> Dist (negT t)
  | [], _ => trivial
  | l :: t, h => by
    have h1 : forall m, m ∈ t -> Nat.beq m.2 l.2 = false := h.1
    refine And.intro ?_ (dist_negT t h.2)
    intro m hm
    have ⟨m0, hm0, e⟩ := mem_map' negL t m hm
    rw [e]
    exact h1 m0 hm0

theorem vb_negT (n : Nat) (t : Term) (h : VB n t) : VB n (negT t) := fun l hl => by
  have ⟨l0, hl0, e⟩ := mem_map' negL t l hl
  rw [e]
  exact h l0 hl0

theorem len_negT : forall t : Term, (negT t).length = t.length
  | [] => rfl
  | _ :: t => congrArg (fun x => x + 1) (len_negT t)

theorem neg_ok (n k : Nat) (D : DNF) (hD : forall t, t ∈ D -> Dist t /\ VB n t /\ t.length <= k + 1) :
    forall C, C ∈ negD D -> Dist C /\ VB n C /\ C.length <= k + 1 := fun C hC => by
  have ⟨t, ht, e⟩ := mem_map' negT D C hC
  rw [e]
  have h := hD t ht
  refine And.intro (dist_negT t h.1) (And.intro (vb_negT n t h.2.1) ?_)
  rw [len_negT]
  exact h.2.2

/-- #SAT for DNF: the search on the negated CNF returns c with c + #sat(D) = 2^n, with a number of
    leaves below 2^n by any constant factor C once q >= C d. -/
theorem dnf_count (k q r d C : Nat) (hd : 1 + d = pow2 (k + 2)) (hq : C * d <= q) (D : DNF)
    (hD : forall t, t ∈ D -> Dist t /\ VB (q * (k + 2) + r) t /\ t.length <= k + 1) :
    (countC (negD D) (q * (k + 2) + r) (q * (k + 2) + r + 1) (fun _ => none)).1
        + cmp (PD D) (q * (k + 2) + r) (fun _ => none) = pow2 (q * (k + 2) + r) /\
      C * (countC (negD D) (q * (k + 2) + r) (q * (k + 2) + r + 1) (fun _ => none)).2
        <= pow2 (k + 2) ^ q * pow2 r := by
  have hs := Found.Pnp336.sharp_sat k q r d C hd hq (negD D) (neg_ok _ k D hD)
  refine And.intro ?_ hs.2
  rw [hs.1]
  have hc := cmp_compl (PF (negD D)) (PD D)
    (fun a => by
      show evalDNF a D = !(evalCNF a (negD D))
      rw [cnf_negD, not_not'])
    (q * (k + 2) + r) (fun _ => none)
  rw [free_none] at hc
  exact hc

end Found.Pnp337

#print axioms Found.Pnp337.evalTerm
#print axioms Found.Pnp337.evalDNF
#print axioms Found.Pnp337.negD
#print axioms Found.Pnp337.not_not'
#print axioms Found.Pnp337.lit_negL
#print axioms Found.Pnp337.or_not
#print axioms Found.Pnp337.and_not
#print axioms Found.Pnp337.clause_negT
#print axioms Found.Pnp337.cnf_negD
#print axioms Found.Pnp337.cmp_compl
#print axioms Found.Pnp337.mem_map'
#print axioms Found.Pnp337.dist_negT
#print axioms Found.Pnp337.vb_negT
#print axioms Found.Pnp337.len_negT
#print axioms Found.Pnp337.neg_ok
#print axioms Found.Pnp337.dnf_count
