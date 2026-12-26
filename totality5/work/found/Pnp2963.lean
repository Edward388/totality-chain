/-
  T330 piece 2963. found/Pnp2963 -- cell 3, step C3-7 (s3, VL1): a small first-order language for the front program.
  Values are binary trees V (nil, cons). An expression E is the argument x, nil, cons, head, tail, a test on nil (ifn)
  or a call of the i-th function of a program (a list of function bodies, each with one argument). The big-step
  semantics ev P n x e evaluates e with argument x and call depth budget n (structural recursion on n; one body
  evaluation evx is structural on e and takes the evaluator of the next budget as a parameter), and returns the value
  together with the number of steps of the stack machine of Pnp2964 that this evaluation takes. More budget never changes a result (ev_mono, from evx_mono).
    * V, E, hdV, tlV, nthE, addC, evx, ev, addC_some, evx_mono, ev_mono, ev_mono_add.
  CIC dependence: none.
-/
namespace Found.Pnp2963
set_option autoImplicit false

inductive V where
  | nil : V
  | cons : V -> V -> V

inductive E where
  | x : E
  | nl : E
  | cn : E -> E -> E
  | hd : E -> E
  | tl : E -> E
  | ifn : E -> E -> E -> E
  | call : Nat -> E -> E

def hdV : V -> V
  | .nil => .nil
  | .cons a _ => a

def tlV : V -> V
  | .nil => .nil
  | .cons _ b => b

def nthE : List E -> Nat -> E
  | [], _ => .nl
  | e :: _, 0 => e
  | _ :: l, i + 1 => nthE l i

/-- add c calls to a result. -/
def addC (c : Nat) : Option (V × Nat) -> Option (V × Nat)
  | none => none
  | some (w, d) => some (w, c + d)

/-- one body evaluation; calls go to rec. -/
def evx (P : List E) (rec : V -> E -> Option (V × Nat)) (x : V) : E -> Option (V × Nat)
  | .x => some (x, 1)
  | .nl => some (.nil, 1)
  | .cn a b => match evx P rec x a with
    | none => none
    | some (va, ca) => match evx P rec x b with
      | none => none
      | some (vb, cb) => some (.cons va vb, ca + cb + 2)
  | .hd e => match evx P rec x e with
    | none => none
    | some (v, c) => some (hdV v, c + 2)
  | .tl e => match evx P rec x e with
    | none => none
    | some (v, c) => some (tlV v, c + 2)
  | .ifn c t f => match evx P rec x c with
    | none => none
    | some (.nil, cc) => addC (cc + 2) (evx P rec x t)
    | some (.cons _ _, cc) => addC (cc + 2) (evx P rec x f)
  | .call i e => match evx P rec x e with
    | none => none
    | some (v, c) => addC (c + 2) (rec v (nthE P i))

/-- the big-step semantics with call budget n. -/
def ev (P : List E) : Nat -> V -> E -> Option (V × Nat)
  | 0 => fun _ _ => none
  | n + 1 => evx P (fun v e => ev P n v e)

theorem addC_some (c : Nat) (o : Option (V × Nat)) (w : V) (d : Nat) (h : addC c o = some (w, d)) :
    Exists fun d' => o = some (w, d') /\ d = c + d' := by
  cases o with
  | none => cases h
  | some p =>
    cases p with
    | mk w' d' =>
      cases h
      exact ⟨d', rfl, rfl⟩

section
variable (P : List E) (r r' : V -> E -> Option (V × Nat))

/-- **More budget for the calls never changes a body result.** -/
theorem evx_mono (hr : forall v e w d, r v e = some (w, d) -> r' v e = some (w, d)) (x : V) :
    forall (e : E) (w : V) (d : Nat), evx P r x e = some (w, d) -> evx P r' x e = some (w, d)
  | .x, _, _, h => h
  | .nl, _, _, h => h
  | .cn a b, w, d, h => by
    revert h
    show (match evx P r x a with
      | none => none
      | some (va, ca) => match evx P r x b with
        | none => none
        | some (vb, cb) => some (.cons va vb, ca + cb + 2)) = some (w, d) -> (match evx P r' x a with
      | none => none
      | some (va, ca) => match evx P r' x b with
        | none => none
        | some (vb, cb) => some (.cons va vb, ca + cb + 2)) = some (w, d)
    cases ha : evx P r x a with
    | none => intro h; cases h
    | some pa =>
      cases pa with
      | mk va ca =>
        rw [evx_mono hr x a va ca ha]
        cases hb : evx P r x b with
        | none => intro h; cases h
        | some pb =>
          cases pb with
          | mk vb cb =>
            rw [evx_mono hr x b vb cb hb]
            exact fun h => h
  | .hd e, w, d, h => by
    revert h
    show (match evx P r x e with
      | none => none
      | some (v, c) => some (hdV v, c + 2)) = some (w, d) -> (match evx P r' x e with
      | none => none
      | some (v, c) => some (hdV v, c + 2)) = some (w, d)
    cases he : evx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v c =>
        rw [evx_mono hr x e v c he]
        exact fun h => h
  | .tl e, w, d, h => by
    revert h
    show (match evx P r x e with
      | none => none
      | some (v, c) => some (tlV v, c + 2)) = some (w, d) -> (match evx P r' x e with
      | none => none
      | some (v, c) => some (tlV v, c + 2)) = some (w, d)
    cases he : evx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v c =>
        rw [evx_mono hr x e v c he]
        exact fun h => h
  | .ifn c t f, w, d, h => by
    revert h
    show (match evx P r x c with
      | none => none
      | some (.nil, cc) => addC (cc + 2) (evx P r x t)
      | some (.cons _ _, cc) => addC (cc + 2) (evx P r x f)) = some (w, d) -> (match evx P r' x c with
      | none => none
      | some (.nil, cc) => addC (cc + 2) (evx P r' x t)
      | some (.cons _ _, cc) => addC (cc + 2) (evx P r' x f)) = some (w, d)
    cases hc : evx P r x c with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk vc cc =>
        rw [evx_mono hr x c vc cc hc]
        cases vc with
        | nil =>
          intro h
          have ⟨d', ht, hd⟩ := addC_some (cc + 2) _ w d h
          show addC (cc + 2) (evx P r' x t) = some (w, d)
          rw [evx_mono hr x t w d' ht, hd]
          rfl
        | cons _ _ =>
          intro h
          have ⟨d', hf, hd⟩ := addC_some (cc + 2) _ w d h
          show addC (cc + 2) (evx P r' x f) = some (w, d)
          rw [evx_mono hr x f w d' hf, hd]
          rfl
  | .call i e, w, d, h => by
    revert h
    show (match evx P r x e with
      | none => none
      | some (v, c) => addC (c + 2) (r v (nthE P i))) = some (w, d) -> (match evx P r' x e with
      | none => none
      | some (v, c) => addC (c + 2) (r' v (nthE P i))) = some (w, d)
    cases he : evx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v c =>
        rw [evx_mono hr x e v c he]
        intro h
        have ⟨d', hb, hd⟩ := addC_some (c + 2) _ w d h
        show addC (c + 2) (r' v (nthE P i)) = some (w, d)
        rw [hr v (nthE P i) w d' hb, hd]
        rfl

end

/-- **More budget never changes a result.** -/
theorem ev_mono (P : List E) : forall (n : Nat) (x : V) (e : E) (w : V) (d : Nat),
    ev P n x e = some (w, d) -> ev P (n + 1) x e = some (w, d)
  | 0, _, _, _, _, h => by cases h
  | n + 1, x, e, w, d, h =>
    evx_mono P (fun v e => ev P n v e) (fun v e => ev P (n + 1) v e) (fun v e w d hv => ev_mono P n v e w d hv) x e w d h

theorem ev_mono_add (P : List E) (n : Nat) (x : V) (e : E) (w : V) (d : Nat) (h : ev P n x e = some (w, d)) :
    forall m : Nat, ev P (n + m) x e = some (w, d)
  | 0 => h
  | m + 1 => ev_mono P (n + m) x e w d (ev_mono_add P n x e w d h m)

end Found.Pnp2963

#print axioms Found.Pnp2963.addC_some
#print axioms Found.Pnp2963.evx_mono
#print axioms Found.Pnp2963.ev_mono
#print axioms Found.Pnp2963.ev_mono_add
