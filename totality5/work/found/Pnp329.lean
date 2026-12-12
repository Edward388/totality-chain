/-
  T330 piece 329. found/Pnp329 -- the branching search for CNF satisfiability is correct
  (route W, algorithmic side).

  Soundness: if the search accepts from rho, some branch reached an assignment under which every
  clause has a true literal; reading unassigned variables as false gives a satisfying assignment
  (ext, lit_ext, cl_ext, cnf_ext, sound). Completeness: let a satisfy F and agree with rho (Cons).
  The first open clause C has a literal true under a; it is not assigned by rho (a agrees with rho
  and C is not yet satisfied), so it is among the open literals (wit). Walking the open literals,
  every literal before it is false under a, so the branch that sets it false agrees with a, and
  the branch at the true literal agrees with a and has fewer free variables (walk). With fuel
  above the number of free variables the search accepts (complete). Hence, when every clause has
  distinct variables below n, F is satisfiable iff the search from the empty assignment with fuel
  n + 1 accepts (solve_iff).
    * Cons, ext; or_l, or_r, or_cases, or_inl, or_inr, and_l, and_r, and_tt, beq_eq, cons_upd,
      lit_of, lit_to, lit_false, uns_none, uns_some, wit, cnf_cl, fo_some, fo_none, lit_ext,
      cl_ext, cnf_ext, solveW_some, sound, walk, complete, solve_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp328

namespace Found.Pnp329

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF Sat)
open Found.Pnp62 (beqB beqB_eq beqB_refl)
open Found.Pnp327 (upd free litTrue clSat uns firstOpen solveW solve upd_other free_upd)
open Found.Pnp328 (Dist VB OpenOK free_none uns_dist firstOpen_mem)

theorem or_l : forall x y : Bool, (x || y) = false -> x = false
  | false, _, _ => rfl
  | true, _, h => nomatch h

theorem or_r : forall x y : Bool, (x || y) = false -> y = false
  | _, false, _ => rfl
  | false, true, h => nomatch h
  | true, true, h => nomatch h

theorem or_cases : forall x y : Bool, (x || y) = true -> x = true \/ y = true
  | true, _, _ => Or.inl rfl
  | false, _, h => Or.inr h

theorem or_inl : forall x y : Bool, x = true -> (x || y) = true
  | true, _, _ => rfl
  | false, _, h => nomatch h

theorem or_inr : forall x y : Bool, y = true -> (x || y) = true
  | true, _, _ => rfl
  | false, _, h => h

theorem and_l : forall x y : Bool, (x && y) = true -> x = true
  | true, _, _ => rfl
  | false, _, h => nomatch h

theorem and_r : forall x y : Bool, (x && y) = true -> y = true
  | true, _, h => h
  | false, _, h => nomatch h

theorem and_tt : forall x y : Bool, x = true -> y = true -> (x && y) = true
  | true, true, _, _ => rfl
  | false, _, h, _ => nomatch h
  | true, false, _, h => nomatch h

theorem beq_eq : forall a b : Nat, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

/-- The total assignment a agrees with the partial assignment rho. -/
def Cons (a : Nat -> Bool) (rho : Nat -> Option Bool) : Prop := forall w b, rho w = some b -> a w = b

theorem cons_upd (a : Nat -> Bool) (rho : Nat -> Option Bool) (v : Nat) (b : Bool) (hc : Cons a rho) (hv : a v = b) :
    Cons a (upd rho v b) := fun w c h => by
  cases e : Nat.beq w v with
  | true =>
    have t : upd rho v b w = some b := by
      show (match Nat.beq w v with | true => some b | false => rho w) = some b
      rw [e]
    rw [t] at h
    cases h
    rw [beq_eq w v e]
    exact hv
  | false =>
    rw [upd_other rho v w b e] at h
    exact hc w c h

theorem lit_of : forall (a : Nat -> Bool) (l : Lit), a l.2 = l.1 -> evalLit a l = true
  | _, (true, _), h => h
  | a, (false, v), h => by
    have h' : a v = false := h
    show (!(a v)) = true
    rw [h']
    rfl

theorem lit_to : forall (a : Nat -> Bool) (l : Lit), evalLit a l = true -> a l.2 = l.1
  | _, (true, _), h => h
  | a, (false, v), h => by
    show a v = false
    cases e : a v with
    | false => rfl
    | true =>
      have h' : (!(a v)) = true := h
      rw [e] at h'
      nomatch h'

theorem lit_false : forall (a : Nat -> Bool) (l : Lit), evalLit a l = false -> a l.2 = !l.1
  | _, (true, _), h => h
  | a, (false, v), h => by
    show a v = true
    cases e : a v with
    | true => rfl
    | false =>
      have h' : (!(a v)) = false := h
      rw [e] at h'
      nomatch h'

theorem uns_none (rho : Nat -> Option Bool) (l : Lit) (c : Clause) (e : rho l.2 = none) :
    uns rho (l :: c) = l :: uns rho c := by
  show (match rho l.2 with | none => l :: uns rho c | some _ => uns rho c) = l :: uns rho c
  rw [e]

theorem uns_some (rho : Nat -> Option Bool) (l : Lit) (c : Clause) (b : Bool) (e : rho l.2 = some b) :
    uns rho (l :: c) = uns rho c := by
  show (match rho l.2 with | none => l :: uns rho c | some _ => uns rho c) = uns rho c
  rw [e]

/-- A clause true under a but not yet satisfied under rho has an open literal true under a. -/
theorem wit (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) : forall C : Clause,
    evalClause a C = true -> clSat rho C = false -> Exists fun l => l ∈ uns rho C /\ evalLit a l = true
  | [], h, _ => nomatch h
  | l :: c, h, hs => by
    have hs' : (litTrue rho l || clSat rho c) = false := hs
    have hs1 := or_l _ _ hs'
    have hs2 := or_r _ _ hs'
    have h' : (evalLit a l || evalClause a c) = true := h
    cases or_cases _ _ h' with
    | inl hl =>
      cases e : rho l.2 with
      | none =>
        refine Exists.intro l (And.intro ?_ hl)
        rw [uns_none rho l c e]
        exact List.Mem.head _
      | some b =>
        have ab := hc l.2 b e
        have al := lit_to a l hl
        have t : litTrue rho l = beqB b l.1 := by
          show (match rho l.2 with | some b => beqB b l.1 | none => false) = beqB b l.1
          rw [e]
        rw [t, <- ab, al, beqB_refl] at hs1
        nomatch hs1
    | inr hr =>
      have ⟨m, hm, ev⟩ := wit a rho hc c hr hs2
      refine Exists.intro m (And.intro ?_ ev)
      cases e : rho l.2 with
      | none =>
        rw [uns_none rho l c e]
        exact List.Mem.tail _ hm
      | some b =>
        rw [uns_some rho l c b e]
        exact hm

theorem cnf_cl (a : Nat -> Bool) : forall F : CNF, evalCNF a F = true -> forall C, C ∈ F -> evalClause a C = true
  | [], _, _, hm => nomatch hm
  | D :: F, h, C, hm => by
    have h' : (evalClause a D && evalCNF a F) = true := h
    cases hm with
    | head => exact and_l _ _ h'
    | tail _ hm' => exact cnf_cl a F (and_r _ _ h') C hm'

theorem fo_some (rho : Nat -> Option Bool) (C : Clause) : forall F : CNF, firstOpen rho F = some C -> clSat rho C = false
  | [], h => nomatch h
  | D :: F, h => by
    cases e : clSat rho D with
    | true =>
      have t : firstOpen rho (D :: F) = firstOpen rho F := by
        show (match clSat rho D with | true => firstOpen rho F | false => some D) = firstOpen rho F
        rw [e]
      rw [t] at h
      exact fo_some rho C F h
    | false =>
      have t : firstOpen rho (D :: F) = some D := by
        show (match clSat rho D with | true => firstOpen rho F | false => some D) = some D
        rw [e]
      rw [t] at h
      cases h
      exact e

theorem fo_none (rho : Nat -> Option Bool) : forall F : CNF, firstOpen rho F = none -> forall C, C ∈ F -> clSat rho C = true
  | [], _, _, hm => nomatch hm
  | D :: F, h, C, hm => by
    cases e : clSat rho D with
    | true =>
      have t : firstOpen rho (D :: F) = firstOpen rho F := by
        show (match clSat rho D with | true => firstOpen rho F | false => some D) = firstOpen rho F
        rw [e]
      rw [t] at h
      cases hm with
      | head => exact e
      | tail _ hm' => exact fo_none rho F h C hm'
    | false =>
      have t : firstOpen rho (D :: F) = some D := by
        show (match clSat rho D with | true => firstOpen rho F | false => some D) = some D
        rw [e]
      rw [t] at h
      nomatch h

/-- Read unassigned variables as false. -/
def ext (rho : Nat -> Option Bool) : Nat -> Bool := fun w => match rho w with
  | some b => b
  | none => false

theorem lit_ext (rho : Nat -> Option Bool) (l : Lit) (h : litTrue rho l = true) : evalLit (ext rho) l = true := by
  cases e : rho l.2 with
  | none =>
    have t : litTrue rho l = false := by
      show (match rho l.2 with | some b => beqB b l.1 | none => false) = false
      rw [e]
    rw [t] at h
    nomatch h
  | some b =>
    have t : litTrue rho l = beqB b l.1 := by
      show (match rho l.2 with | some b => beqB b l.1 | none => false) = beqB b l.1
      rw [e]
    rw [t] at h
    apply lit_of
    have x : ext rho l.2 = b := by
      show (match rho l.2 with | some b => b | none => false) = b
      rw [e]
    rw [x]
    exact beqB_eq b l.1 h

theorem cl_ext (rho : Nat -> Option Bool) : forall C : Clause, clSat rho C = true -> evalClause (ext rho) C = true
  | [], h => nomatch h
  | l :: c, h => by
    have h' : (litTrue rho l || clSat rho c) = true := h
    show (evalLit (ext rho) l || evalClause (ext rho) c) = true
    cases or_cases _ _ h' with
    | inl hl => exact or_inl _ _ (lit_ext rho l hl)
    | inr hr => exact or_inr _ _ (cl_ext rho c hr)

theorem cnf_ext (rho : Nat -> Option Bool) : forall F : CNF, (forall C, C ∈ F -> clSat rho C = true) -> evalCNF (ext rho) F = true
  | [], _ => rfl
  | D :: F, h => by
    show (evalClause (ext rho) D && evalCNF (ext rho) F) = true
    exact and_tt _ _ (cl_ext rho D (h D (List.Mem.head _))) (cnf_ext rho F (fun C hc => h C (List.Mem.tail _ hc)))

theorem solveW_some (s : (Nat -> Option Bool) -> Bool) : forall (ls : Clause) (rho : Nat -> Option Bool),
    solveW s rho ls = true -> Exists fun r => s r = true
  | [], _, h => nomatch h
  | l :: ls, rho, h => by
    have h' : (s (upd rho l.2 l.1) || solveW s (upd rho l.2 (!l.1)) ls) = true := h
    cases or_cases _ _ h' with
    | inl hl => exact Exists.intro _ hl
    | inr hr => exact solveW_some s ls (upd rho l.2 (!l.1)) hr

/-- Soundness. -/
theorem sound (F : CNF) : forall (t : Nat) (rho : Nat -> Option Bool), solve F t rho = true -> Sat F
  | 0, _, h => nomatch h
  | t + 1, rho, h => by
    cases e : firstOpen rho F with
    | none => exact Exists.intro (ext rho) (cnf_ext rho F (fo_none rho F e))
    | some C =>
      have t1 : solve F (t + 1) rho = solveW (solve F t) rho (uns rho C) := by
        show (match firstOpen rho F with | none => true | some C => solveW (solve F t) rho (uns rho C)) = _
        rw [e]
      rw [t1] at h
      have ⟨r, hr⟩ := solveW_some (solve F t) (uns rho C) rho h
      exact sound F t r hr

theorem free_lt (rho : Nat -> Option Bool) (n v : Nat) (b : Bool) (h1 : rho v = none) (h2 : v < n) :
    free (upd rho v b) n < free rho n := by
  rw [<- free_upd rho v b h1 n h2]
  exact Nat.lt_succ_self _

/-- Walking the open literals of a clause with a literal true under a. -/
theorem walk (a : Nat -> Bool) (n F0 : Nat) (s : (Nat -> Option Bool) -> Bool)
    (hs : forall r, Cons a r -> free r n < F0 -> s r = true) :
    forall (ls : Clause) (rho : Nat -> Option Bool), Cons a rho -> free rho n <= F0 -> OpenOK rho n ls -> Dist ls ->
      (Exists fun l => l ∈ ls /\ evalLit a l = true) -> solveW s rho ls = true
  | [], _, _, _, _, _, ⟨_, hm, _⟩ => nomatch hm
  | l :: ls, rho, hc, hf, ho, hd, ⟨m, hm, hv⟩ => by
    have ⟨h1, h2⟩ := ho l (List.Mem.head _)
    show (s (upd rho l.2 l.1) || solveW s (upd rho l.2 (!l.1)) ls) = true
    cases ev : evalLit a l with
    | true =>
      apply or_inl
      exact hs _ (cons_upd a rho l.2 l.1 hc (lit_to a l ev)) (Nat.lt_of_lt_of_le (free_lt rho n l.2 l.1 h1 h2) hf)
    | false =>
      apply or_inr
      have hm' : m ∈ ls := by
        cases hm with
        | head =>
          rw [ev] at hv
          nomatch hv
        | tail _ h => exact h
      have ho' : OpenOK (upd rho l.2 (!l.1)) n ls := fun m hm => by
        rw [upd_other rho l.2 m.2 (!l.1) (hd.1 m hm)]
        exact ho m (List.Mem.tail _ hm)
      exact walk a n F0 s hs ls (upd rho l.2 (!l.1)) (cons_upd a rho l.2 (!l.1) hc (lit_false a l ev))
        (Nat.le_trans (Nat.le_of_lt (free_lt rho n l.2 (!l.1) h1 h2)) hf) ho' hd.2 ⟨m, hm', hv⟩

/-- Completeness: with fuel above the number of free variables the search accepts. -/
theorem complete (F : CNF) (n : Nat) (hF : forall C, C ∈ F -> Dist C /\ VB n C) (a : Nat -> Bool)
    (ha : evalCNF a F = true) : forall (t : Nat) (rho : Nat -> Option Bool), Cons a rho -> free rho n < t ->
      solve F t rho = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | t + 1, rho, hc, hf => by
    cases e : firstOpen rho F with
    | none =>
      show (match firstOpen rho F with | none => true | some C => solveW (solve F t) rho (uns rho C)) = true
      rw [e]
    | some C =>
      have t1 : solve F (t + 1) rho = solveW (solve F t) rho (uns rho C) := by
        show (match firstOpen rho F with | none => true | some C => solveW (solve F t) rho (uns rho C)) = _
        rw [e]
      rw [t1]
      have hC := firstOpen_mem rho C F e
      have ⟨l, hl, hv⟩ := wit a rho hc C (cnf_cl a F ha C hC) (fo_some rho C F e)
      have ⟨hd, hvb⟩ := hF C hC
      have ho : OpenOK rho n (uns rho C) := fun m hm =>
        have u := Found.Pnp328.uns_mem rho m C hm
        And.intro u.2 (hvb m u.1)
      exact walk a n (free rho n) (solve F t)
        (fun r hr hlt => complete F n hF a ha t r hr (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hf)))
        (uns rho C) rho hc (Nat.le_refl _) ho (uns_dist rho C hd) ⟨l, hl, hv⟩

/-- F is satisfiable iff the search from the empty assignment with fuel n + 1 accepts. -/
theorem solve_iff (F : CNF) (n : Nat) (hF : forall C, C ∈ F -> Dist C /\ VB n C) :
    Sat F <-> solve F (n + 1) (fun _ => none) = true :=
  ⟨fun ⟨a, ha⟩ => complete F n hF a ha (n + 1) (fun _ => none) (fun _ _ h => nomatch h)
      (by rw [free_none]; exact Nat.lt_succ_self n),
   fun h => sound F (n + 1) _ h⟩

end Found.Pnp329

#print axioms Found.Pnp329.or_l
#print axioms Found.Pnp329.or_r
#print axioms Found.Pnp329.or_cases
#print axioms Found.Pnp329.or_inl
#print axioms Found.Pnp329.or_inr
#print axioms Found.Pnp329.and_l
#print axioms Found.Pnp329.and_r
#print axioms Found.Pnp329.and_tt
#print axioms Found.Pnp329.beq_eq
#print axioms Found.Pnp329.cons_upd
#print axioms Found.Pnp329.lit_of
#print axioms Found.Pnp329.lit_to
#print axioms Found.Pnp329.lit_false
#print axioms Found.Pnp329.uns_none
#print axioms Found.Pnp329.uns_some
#print axioms Found.Pnp329.wit
#print axioms Found.Pnp329.cnf_cl
#print axioms Found.Pnp329.fo_some
#print axioms Found.Pnp329.fo_none
#print axioms Found.Pnp329.lit_ext
#print axioms Found.Pnp329.cl_ext
#print axioms Found.Pnp329.cnf_ext
#print axioms Found.Pnp329.solveW_some
#print axioms Found.Pnp329.sound
#print axioms Found.Pnp329.free_lt
#print axioms Found.Pnp329.walk
#print axioms Found.Pnp329.complete
#print axioms Found.Pnp329.solve_iff
