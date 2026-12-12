/-
  T330 piece 5. found/Pnp5 -- Tseitin translation: formula satisfiability reduces to CNF
  satisfiability (the circuit-to-CNF step of Cook-Levin; structure side, a tool).

  Variables are inputs (inl i) or subformulas (inr G): the gate variable of G is G itself,
  so equal subformulas share one variable and no freshness argument is needed. Every node
  gives at most three clauses of at most three literals, so the CNF is linear in the
  formula. Proved:
    * soundness: an assignment satisfying F extends (gate G := its value) to one
      satisfying the CNF;
    * completeness: any assignment satisfying the gate clauses gives each gate variable
      the value of its subformula on the inputs;
    * F is satisfiable iff its Tseitin CNF is.
  It relativizes (a tool only; PNP_MAP.md). Written with ASCII forms only.
  CIC dependence: none.
-/
import found.Pnp1

namespace Found.Pnp5

open Found.Pnp1

abbrev V := Sum Nat Fm
abbrev Lit := Bool × V
abbrev Clause := List Lit
abbrev CNF := List Clause

def evalLit (b : V -> Bool) (l : Lit) : Bool :=
  match l.1 with
  | true => b l.2
  | false => !(b l.2)

def evalC (b : V -> Bool) : Clause -> Bool
  | [] => false
  | l :: c => evalLit b l || evalC b c

def evalF (b : V -> Bool) : CNF -> Bool
  | [] => true
  | c :: f => evalC b c && evalF b f

/-- The clauses of one node: the gate variable equals the operation on the children. -/
def loc : Fm -> CNF
  | .var i => [[(false, .inr (.var i)), (true, .inl i)], [(true, .inr (.var i)), (false, .inl i)]]
  | .cst true => [[(true, .inr (.cst true))]]
  | .cst false => [[(false, .inr (.cst false))]]
  | .neg f => [[(false, .inr (.neg f)), (false, .inr f)], [(true, .inr (.neg f)), (true, .inr f)]]
  | .and f h => [[(false, .inr (.and f h)), (true, .inr f)], [(false, .inr (.and f h)), (true, .inr h)],
                 [(true, .inr (.and f h)), (false, .inr f), (false, .inr h)]]
  | .or f h => [[(true, .inr (.or f h)), (false, .inr f)], [(true, .inr (.or f h)), (false, .inr h)],
                [(false, .inr (.or f h)), (true, .inr f), (true, .inr h)]]

/-- The Tseitin clauses of all nodes. -/
def tse : Fm -> CNF
  | .var i => loc (.var i)
  | .cst c => loc (.cst c)
  | .neg f => loc (.neg f) ++ tse f
  | .and f h => loc (.and f h) ++ (tse f ++ tse h)
  | .or f h => loc (.or f h) ++ (tse f ++ tse h)

/-- The Tseitin CNF of F: the output gate is true, and all gate clauses hold. -/
def full (F : Fm) : CNF := [[(true, .inr F)]] ++ tse F

/-! ## Bool facts -/

theorem and_assoc' (x y z : Bool) : ((x && y) && z) = (x && (y && z)) := by
  cases x <;> rfl

theorem and_l {x y : Bool} (h : (x && y) = true) : x = true := by
  cases x with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem and_r {x y : Bool} (h : (x && y) = true) : y = true := by
  cases x with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem and_tt {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx; subst hy; rfl

theorem evalF_append (b : V -> Bool) (B : CNF) : forall A : CNF,
    evalF b (A ++ B) = (evalF b A && evalF b B) := by
  intro A
  induction A with
  | nil => rfl
  | cons c A ih =>
    show (evalC b c && evalF b (A ++ B)) = ((evalC b c && evalF b A) && evalF b B)
    rw [ih, and_assoc']

/-! ## Local clauses as Bool functions -/

def locEq (g x : Bool) : Bool := (!g || (x || false)) && ((g || (!x || false)) && true)
def locT (g : Bool) : Bool := (g || false) && true
def locF (g : Bool) : Bool := (!g || false) && true
def locNeg (g x : Bool) : Bool := (!g || (!x || false)) && ((g || (x || false)) && true)
def locAnd (g x y : Bool) : Bool :=
  (!g || (x || false)) && ((!g || (y || false)) && ((g || (!x || (!y || false))) && true))
def locOr (g x y : Bool) : Bool :=
  (g || (!x || false)) && ((g || (!y || false)) && ((!g || (x || (y || false))) && true))

theorem locEq_ok (x : Bool) : locEq x x = true := by cases x <;> rfl
theorem locNeg_ok (x : Bool) : locNeg (!x) x = true := by cases x <;> rfl
theorem locAnd_ok (x y : Bool) : locAnd (x && y) x y = true := by cases x <;> cases y <;> rfl
theorem locOr_ok (x y : Bool) : locOr (x || y) x y = true := by cases x <;> cases y <;> rfl

theorem locEq_inv (g x : Bool) (h : locEq g x = true) : g = x := by
  cases g <;> cases x <;> first | rfl | exact Bool.noConfusion h
theorem locT_inv (g : Bool) (h : locT g = true) : g = true := by
  cases g <;> first | rfl | exact Bool.noConfusion h
theorem locF_inv (g : Bool) (h : locF g = true) : g = false := by
  cases g <;> first | rfl | exact Bool.noConfusion h
theorem locNeg_inv (g x : Bool) (h : locNeg g x = true) : g = !x := by
  cases g <;> cases x <;> first | rfl | exact Bool.noConfusion h
theorem locAnd_inv (g x y : Bool) (h : locAnd g x y = true) : g = (x && y) := by
  cases g <;> cases x <;> cases y <;> first | rfl | exact Bool.noConfusion h
theorem locOr_inv (g x y : Bool) (h : locOr g x y = true) : g = (x || y) := by
  cases g <;> cases x <;> cases y <;> first | rfl | exact Bool.noConfusion h

/-! ## Soundness -/

/-- The extended assignment: inputs from a, each gate its value. -/
def ext (a : Nat -> Bool) : V -> Bool
  | .inl i => a i
  | .inr G => ev a G

theorem sound (a : Nat -> Bool) : forall G : Fm, evalF (ext a) (tse G) = true := by
  intro G
  induction G with
  | var i => exact locEq_ok (a i)
  | cst c => cases c with
    | true => rfl
    | false => rfl
  | neg f ih =>
    show evalF (ext a) (loc (.neg f) ++ tse f) = true
    rw [evalF_append]
    exact and_tt (locNeg_ok (ev a f)) ih
  | and f h ihf ihh =>
    show evalF (ext a) (loc (.and f h) ++ (tse f ++ tse h)) = true
    rw [evalF_append, evalF_append]
    exact and_tt (locAnd_ok (ev a f) (ev a h)) (and_tt ihf ihh)
  | or f h ihf ihh =>
    show evalF (ext a) (loc (.or f h) ++ (tse f ++ tse h)) = true
    rw [evalF_append, evalF_append]
    exact and_tt (locOr_ok (ev a f) (ev a h)) (and_tt ihf ihh)

/-! ## Completeness -/

theorem complete (b : V -> Bool) : forall G : Fm, evalF b (tse G) = true ->
    b (.inr G) = ev (fun i => b (.inl i)) G := by
  intro G
  induction G with
  | var i => intro h; exact locEq_inv _ _ h
  | cst c => cases c with
    | true => intro h; exact locT_inv _ h
    | false => intro h; exact locF_inv _ h
  | neg f ih =>
    intro h
    have h' : (evalF b (loc (.neg f)) && evalF b (tse f)) = true :=
      (evalF_append b (tse f) (loc (.neg f))).symm.trans h
    have e : b (.inr (.neg f)) = !(b (.inr f)) := locNeg_inv _ _ (and_l h')
    rw [ih (and_r h')] at e
    exact e
  | and f g ihf ihg =>
    intro h
    have h1 : (evalF b (loc (.and f g)) && evalF b (tse f ++ tse g)) = true :=
      (evalF_append b (tse f ++ tse g) (loc (.and f g))).symm.trans h
    have h2 : (evalF b (tse f) && evalF b (tse g)) = true :=
      (evalF_append b (tse g) (tse f)).symm.trans (and_r h1)
    have e : b (.inr (.and f g)) = (b (.inr f) && b (.inr g)) := locAnd_inv _ _ _ (and_l h1)
    rw [ihf (and_l h2), ihg (and_r h2)] at e
    exact e
  | or f g ihf ihg =>
    intro h
    have h1 : (evalF b (loc (.or f g)) && evalF b (tse f ++ tse g)) = true :=
      (evalF_append b (tse f ++ tse g) (loc (.or f g))).symm.trans h
    have h2 : (evalF b (tse f) && evalF b (tse g)) = true :=
      (evalF_append b (tse g) (tse f)).symm.trans (and_r h1)
    have e : b (.inr (.or f g)) = (b (.inr f) || b (.inr g)) := locOr_inv _ _ _ (and_l h1)
    rw [ihf (and_l h2), ihg (and_r h2)] at e
    exact e

/-! ## The reduction -/

theorem tseitin (F : Fm) :
    ((Exists fun a : Nat -> Bool => ev a F = true) ->
      Exists fun b : V -> Bool => evalF b (full F) = true) /\
    ((Exists fun b : V -> Bool => evalF b (full F) = true) ->
      Exists fun a : Nat -> Bool => ev a F = true) := by
  apply And.intro
  · intro h
    exact Exists.elim h fun a ha => Exists.intro (ext a) (by
      show ((ext a (.inr F) || false) && evalF (ext a) (tse F)) = true
      exact and_tt ((or_false' (ev a F)).trans ha) (sound a F))
  · intro h
    exact Exists.elim h fun b hb => by
      have hb' : ((b (.inr F) || false) && evalF b (tse F)) = true := hb
      have h2 : b (.inr F) = true := (or_false' (b (.inr F))).symm.trans (and_l hb')
      exact Exists.intro (fun i => b (.inl i)) ((complete b F (and_r hb')).symm.trans h2)

end Found.Pnp5

#print axioms Found.Pnp5.and_assoc'
#print axioms Found.Pnp5.and_l
#print axioms Found.Pnp5.and_r
#print axioms Found.Pnp5.and_tt
#print axioms Found.Pnp5.evalF_append
#print axioms Found.Pnp5.locEq_ok
#print axioms Found.Pnp5.locNeg_ok
#print axioms Found.Pnp5.locAnd_ok
#print axioms Found.Pnp5.locOr_ok
#print axioms Found.Pnp5.locEq_inv
#print axioms Found.Pnp5.locT_inv
#print axioms Found.Pnp5.locF_inv
#print axioms Found.Pnp5.locNeg_inv
#print axioms Found.Pnp5.locAnd_inv
#print axioms Found.Pnp5.locOr_inv
#print axioms Found.Pnp5.sound
#print axioms Found.Pnp5.complete
#print axioms Found.Pnp5.tseitin
