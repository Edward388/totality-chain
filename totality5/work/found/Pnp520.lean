/-
  T330 piece 520. found/Pnp520 -- counting a single leaf under a region CNF (route W, algorithmic
  side: Impagliazzo, Matthews and Paturi 2012, Section 3; after the last level each region is a
  CNF R of region constraints and one bottom formula, which the branching search of Pnp336
  counts).

  For a CNF leaf C the count is that of the CNF R ++ C. For a DNF leaf D the completions of R split
  into those that satisfy D and those that satisfy not D (cmp_split), and R ++ negD D is the CNF of
  the second part, so the count is count R - count (R ++ negD D). With Pnp335.count_correct
      cntL n R L = #{completions of the empty assignment satisfying R and L}        (cntL_cnf, cntL_dnf)
  for L a CNF or a DNF whose clauses and terms have distinct variables below n.
    * cmp_ext, cmp_split, and_assoc', evalCNF_app, succ_sub', add_sub', cntL, mem_app', ok_app,
      ok_neg, cntL_cnf, cntL_dnf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp519
import found.Pnp337

namespace Found.Pnp520

open Found.RootComp (Lit Clause CNF evalClause evalCNF)
open Found.Pnp327 (upd)
open Found.Pnp328 (Dist VB)
open Found.Pnp329 (ext)
open Found.Pnp335 (cmp b2n cmp_some cmp_none count count_correct PF add4)
open Found.Pnp337 (Term DNF evalDNF PD negT negD cnf_negD mem_map' dist_negT vb_negT)
open Found.Pnp383 (LC evC)

/-- Pointwise equal predicates have the same completion counts. -/
theorem cmp_ext (P Q : (Nat -> Bool) -> Bool) (h : forall a, P a = Q a) :
    forall (n : Nat) (rho : Nat -> Option Bool), cmp P n rho = cmp Q n rho
  | 0, rho => congrArg b2n (h (ext rho))
  | n + 1, rho => by
    cases e : rho n with
    | some b => rw [cmp_some P n rho b e, cmp_some Q n rho b e]; exact cmp_ext P Q h n rho
    | none => rw [cmp_none P n rho e, cmp_none Q n rho e, cmp_ext P Q h n, cmp_ext P Q h n]

/-- The completions of Q split by X. -/
theorem cmp_split (Q X : (Nat -> Bool) -> Bool) :
    forall (n : Nat) (rho : Nat -> Option Bool),
      cmp (fun a => Q a && X a) n rho + cmp (fun a => Q a && !X a) n rho = cmp Q n rho
  | 0, rho => by
    show b2n (Q (ext rho) && X (ext rho)) + b2n (Q (ext rho) && !X (ext rho)) = b2n (Q (ext rho))
    cases Q (ext rho) with
    | false => rfl
    | true => cases X (ext rho) with
      | true => rfl
      | false => rfl
  | n + 1, rho => by
    cases e : rho n with
    | some b =>
      rw [cmp_some (fun a => Q a && X a) n rho b e, cmp_some (fun a => Q a && !X a) n rho b e,
        cmp_some Q n rho b e]
      exact cmp_split Q X n rho
    | none =>
      rw [cmp_none (fun a => Q a && X a) n rho e, cmp_none (fun a => Q a && !X a) n rho e,
        cmp_none Q n rho e, add4,
        cmp_split Q X n (upd rho n true), cmp_split Q X n (upd rho n false)]

theorem and_assoc' : forall x y z : Bool, (x && (y && z)) = ((x && y) && z)
  | true, _, _ => rfl
  | false, _, _ => rfl

theorem evalCNF_app (a : Nat -> Bool) : forall R C : CNF, evalCNF a (R ++ C) = (evalCNF a R && evalCNF a C)
  | [], _ => rfl
  | c :: R, C => by
    show (evalClause a c && evalCNF a (R ++ C)) = ((evalClause a c && evalCNF a R) && evalCNF a C)
    rw [evalCNF_app a R C, and_assoc' (evalClause a c)]

theorem succ_sub' (n : Nat) : forall m : Nat, (n + 1) - (m + 1) = n - m
  | 0 => rfl
  | m + 1 => congrArg Nat.pred (succ_sub' n m)

theorem add_sub' (a : Nat) : forall b : Nat, (a + b) - b = a
  | 0 => rfl
  | b + 1 => (succ_sub' (a + b) b).trans (add_sub' a b)

/-- The count of one leaf under the region CNF R. -/
def cntL (n : Nat) (R : CNF) : LC -> Nat
  | .cnf C => count (R ++ C) n (n + 1) (fun _ => none)
  | .dnf D => count R n (n + 1) (fun _ => none) - count (R ++ negD D) n (n + 1) (fun _ => none)
  | .orL _ => 0
  | .andL _ => 0

theorem mem_app' {α : Type} (x : α) : forall A B : List α, x ∈ A ++ B -> x ∈ A \/ x ∈ B
  | [], _, h => Or.inr h
  | _ :: A, B, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 => exact (mem_app' x A B h2).elim (fun h3 => Or.inl (List.Mem.tail _ h3)) Or.inr

theorem ok_app (n : Nat) (R C : CNF) (hR : forall c, c ∈ R -> Dist c /\ VB n c)
    (hC : forall c, c ∈ C -> Dist c /\ VB n c) : forall c, c ∈ R ++ C -> Dist c /\ VB n c :=
  fun c hc => (mem_app' c R C hc).elim (hR c) (hC c)

theorem ok_neg (n : Nat) (D : DNF) (hD : forall t, t ∈ D -> Dist t /\ VB n t) :
    forall c, c ∈ negD D -> Dist c /\ VB n c := fun c hc => by
  have ⟨t, ht, e⟩ := mem_map' negT D c hc
  rw [e]
  exact And.intro (dist_negT t (hD t ht).1) (vb_negT n t (hD t ht).2)

/-- The leaf count is the number of assignments satisfying R and the leaf. -/
theorem cntL_cnf (n : Nat) (R C : CNF) (hR : forall c, c ∈ R -> Dist c /\ VB n c)
    (hC : forall c, c ∈ C -> Dist c /\ VB n c) :
    cntL n R (.cnf C) = cmp (fun a => evalCNF a R && evC a (.cnf C)) n (fun _ => none) := by
  show count (R ++ C) n (n + 1) (fun _ => none) = _
  rw [count_correct (R ++ C) n (ok_app n R C hR hC)]
  exact cmp_ext _ _ (fun a => evalCNF_app a R C) n _

theorem cntL_dnf (n : Nat) (R : CNF) (D : DNF) (hR : forall c, c ∈ R -> Dist c /\ VB n c)
    (hD : forall t, t ∈ D -> Dist t /\ VB n t) :
    cntL n R (.dnf D) = cmp (fun a => evalCNF a R && evC a (.dnf D)) n (fun _ => none) := by
  show count R n (n + 1) (fun _ => none) - count (R ++ negD D) n (n + 1) (fun _ => none) = _
  rw [count_correct R n hR, count_correct (R ++ negD D) n (ok_app n R (negD D) hR (ok_neg n D hD))]
  have hs := cmp_split (PF R) (PD D) n (fun _ => none)
  have e2 : cmp (PF (R ++ negD D)) n (fun _ => none) = cmp (fun a => PF R a && !PD D a) n (fun _ => none) :=
    cmp_ext _ _ (fun a => by
      show evalCNF a (R ++ negD D) = (evalCNF a R && !evalDNF a D)
      rw [evalCNF_app, cnf_negD]) n _
  rw [e2, <- hs, add_sub']
  rfl

end Found.Pnp520

#print axioms Found.Pnp520.cmp_ext
#print axioms Found.Pnp520.cmp_split
#print axioms Found.Pnp520.evalCNF_app
#print axioms Found.Pnp520.add_sub'
#print axioms Found.Pnp520.succ_sub'
#print axioms Found.Pnp520.and_assoc'
#print axioms Found.Pnp520.mem_app'
#print axioms Found.Pnp520.ok_app
#print axioms Found.Pnp520.ok_neg
#print axioms Found.Pnp520.cntL_cnf
#print axioms Found.Pnp520.cntL_dnf
