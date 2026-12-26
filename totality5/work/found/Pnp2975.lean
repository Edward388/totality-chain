/-
  T330 piece 2975. found/Pnp2975 -- cell 3, step C3-7 (s3, TL4a): a size-instrumented semantics of VL.
  evm is the big-step semantics of Pnp2963 that also returns the largest code length of all values seen (the argument
  of every evaluation included). It agrees with ev on the value and the step count (evm_ev), and the size it returns
  bounds the argument code (evm_arg). The maximum mx is written by structural recursion (the core max lemmas bring in
  propext).
    * mx, le_mxl, le_mxr, mx_le, evmx, evm, evmx_ev, evmx_arg, evm_ev, evm_arg.
  CIC dependence: none.
-/
import found.Pnp2965
import lib.Semi
namespace Found.Pnp2975
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2963
open Found.Pnp2964 (K St)
open Found.Pnp2965

def mx : Nat -> Nat -> Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => mx a b + 1

def evmx (P : List E) (rec : V -> E -> Option (V × Nat × Nat)) (x : V) : E -> Option (V × Nat × Nat)
  | .x => some (x, 1, (cV x).length)
  | .nl => some (.nil, 1, (cV x).length)
  | .cn a b => match evmx P rec x a with
    | none => none
    | some (va, ca, ma) => match evmx P rec x b with
      | none => none
      | some (vb, cb, mb) => some (.cons va vb, ca + cb + 2, mx (mx ma mb) (cV (.cons va vb)).length)
  | .hd e => match evmx P rec x e with
    | none => none
    | some (v, c, m) => some (hdV v, c + 2, m)
  | .tl e => match evmx P rec x e with
    | none => none
    | some (v, c, m) => some (tlV v, c + 2, m)
  | .ifn c t f => match evmx P rec x c with
    | none => none
    | some (.nil, cc, mc) => match evmx P rec x t with
      | none => none
      | some (w, d, m) => some (w, cc + 2 + d, mx mc m)
    | some (.cons _ _, cc, mc) => match evmx P rec x f with
      | none => none
      | some (w, d, m) => some (w, cc + 2 + d, mx mc m)
  | .call i e => match evmx P rec x e with
    | none => none
    | some (v, c, m) => match rec v (nthE P i) with
      | none => none
      | some (w, d, mb) => some (w, c + 2 + d, mx m mb)

def evm (P : List E) : Nat -> V -> E -> Option (V × Nat × Nat)
  | 0 => fun _ _ => none
  | n + 1 => evmx P (fun v e => evm P n v e)


theorem le_mxl : forall a b : Nat, a <= mx a b
  | 0, _ => Nat.zero_le _
  | _ + 1, 0 => Nat.le_refl _
  | a + 1, b + 1 => Nat.succ_le_succ (le_mxl a b)
theorem le_mxr : forall a b : Nat, b <= mx a b
  | 0, _ => Nat.le_refl _
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (le_mxr a b)
theorem mx_le : forall a b c : Nat, a <= c -> b <= c -> mx a b <= c
  | 0, _, _, _, hb => hb
  | _ + 1, 0, _, ha, _ => ha
  | _ + 1, _ + 1, 0, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | a + 1, b + 1, c + 1, ha, hb => Nat.succ_le_succ (mx_le a b c (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

section
variable (P : List E) (r : V -> E -> Option (V × Nat × Nat)) (r' : V -> E -> Option (V × Nat))

/-- **the instrumented semantics agrees with the plain one.** -/
theorem evmx_ev (hr : forall v e w d m, r v e = some (w, d, m) -> r' v e = some (w, d)) (x : V) :
    forall (e : E) (w : V) (d m : Nat), evmx P r x e = some (w, d, m) -> evx P r' x e = some (w, d)
  | .x, _, _, _, h => by cases h; rfl
  | .nl, _, _, _, h => by cases h; rfl
  | .cn a b, w, d, m, h => by
    revert h
    show (match evmx P r x a with
      | none => none
      | some (va, ca, ma) => match evmx P r x b with
        | none => none
        | some (vb, cb, mb) => some (V.cons va vb, ca + cb + 2, mx (mx ma mb) (cV (.cons va vb)).length)) = some (w, d, m) ->
      (match evx P r' x a with
      | none => none
      | some (va, ca) => match evx P r' x b with
        | none => none
        | some (vb, cb) => some (V.cons va vb, ca + cb + 2)) = some (w, d)
    cases ha : evmx P r x a with
    | none => intro h; cases h
    | some pa =>
      cases pa with
      | mk va p2 =>
        cases p2 with
        | mk ca ma =>
          rw [evmx_ev hr x a va ca ma ha]
          cases hb : evmx P r x b with
          | none => intro h; cases h
          | some pb =>
            cases pb with
            | mk vb q2 =>
              cases q2 with
              | mk cb mb =>
                rw [evmx_ev hr x b vb cb mb hb]
                intro h
                cases h
                rfl
  | .hd e, w, d, m, h => by
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => some (hdV v, c + 2, m)) = some (w, d, m) ->
      (match evx P r' x e with
      | none => none
      | some (v, c) => some (hdV v, c + 2)) = some (w, d)
    cases he : evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          rw [evmx_ev hr x e v c m0 he]
          intro h
          cases h
          rfl
  | .tl e, w, d, m, h => by
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => some (tlV v, c + 2, m)) = some (w, d, m) ->
      (match evx P r' x e with
      | none => none
      | some (v, c) => some (tlV v, c + 2)) = some (w, d)
    cases he : evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          rw [evmx_ev hr x e v c m0 he]
          intro h
          cases h
          rfl
  | .ifn c t f, w, d, m, h => by
    revert h
    show (match evmx P r x c with
      | none => none
      | some (.nil, cc, mc) => match evmx P r x t with
        | none => none
        | some (w, d, m) => some (w, cc + 2 + d, mx mc m)
      | some (.cons _ _, cc, mc) => match evmx P r x f with
        | none => none
        | some (w, d, m) => some (w, cc + 2 + d, mx mc m)) = some (w, d, m) ->
      (match evx P r' x c with
      | none => none
      | some (.nil, cc) => addC (cc + 2) (evx P r' x t)
      | some (.cons _ _, cc) => addC (cc + 2) (evx P r' x f)) = some (w, d)
    cases hc : evmx P r x c with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk vc p2 =>
        cases p2 with
        | mk cc mc =>
          rw [evmx_ev hr x c vc cc mc hc]
          cases vc with
          | nil =>
            cases ht : evmx P r x t with
            | none => intro h; cases h
            | some q =>
              cases q with
              | mk w' q2 =>
                cases q2 with
                | mk d' m' =>
                  intro h
                  cases h
                  show addC (cc + 2) (evx P r' x t) = _
                  rw [evmx_ev hr x t _ _ _ ht]
                  rfl
          | cons p1 p2 =>
            cases hf : evmx P r x f with
            | none => intro h; cases h
            | some q =>
              cases q with
              | mk w' q2 =>
                cases q2 with
                | mk d' m' =>
                  intro h
                  cases h
                  show addC (cc + 2) (evx P r' x f) = _
                  rw [evmx_ev hr x f _ _ _ hf]
                  rfl
  | .call i e, w, d, m, h => by
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => match r v (nthE P i) with
        | none => none
        | some (w, d, mb) => some (w, c + 2 + d, mx m mb)) = some (w, d, m) ->
      (match evx P r' x e with
      | none => none
      | some (v, c) => addC (c + 2) (r' v (nthE P i))) = some (w, d)
    cases he : evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          rw [evmx_ev hr x e v c m0 he]
          show (match r v (nthE P i) with
            | none => none
            | some (w, d, mb) => some (w, c + 2 + d, mx m0 mb)) = some (w, d, m) -> addC (c + 2) (r' v (nthE P i)) = some (w, d)
          cases hb : r v (nthE P i) with
          | none => intro h; cases h
          | some q =>
            cases q with
            | mk w' q2 =>
              cases q2 with
              | mk d' mb =>
                intro h
                cases h
                rw [hr v (nthE P i) _ _ _ hb]
                rfl

/-- **the size returned bounds the argument.** -/
theorem evmx_arg (x : V) : forall (e : E) (w : V) (d m : Nat), evmx P r x e = some (w, d, m) -> (cV x).length <= m
  | .x, _, _, _, h => by cases h; exact Nat.le_refl _
  | .nl, _, _, _, h => by cases h; exact Nat.le_refl _
  | .cn a b, w, d, m, h => by
    revert h
    show (match evmx P r x a with
      | none => none
      | some (va, ca, ma) => match evmx P r x b with
        | none => none
        | some (vb, cb, mb) => some (V.cons va vb, ca + cb + 2, mx (mx ma mb) (cV (.cons va vb)).length)) = some (w, d, m) -> _
    cases ha : evmx P r x a with
    | none => intro h; cases h
    | some pa =>
      cases pa with
      | mk va p2 =>
        cases p2 with
        | mk ca ma =>
          cases hb : evmx P r x b with
          | none => intro h; cases h
          | some pb =>
            cases pb with
            | mk vb q2 =>
              cases q2 with
              | mk cb mb =>
                intro h
                cases h
                exact Nat.le_trans (evmx_arg x a va ca ma ha) (Nat.le_trans (le_mxl ma mb) (le_mxl _ _))
  | .hd e, w, d, m, h => by
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => some (hdV v, c + 2, m)) = some (w, d, m) -> _
    cases he : evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          intro h
          cases h
          exact evmx_arg x e _ _ _ he
  | .tl e, w, d, m, h => by
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => some (tlV v, c + 2, m)) = some (w, d, m) -> _
    cases he : evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          intro h
          cases h
          exact evmx_arg x e _ _ _ he
  | .ifn c t f, w, d, m, h => by
    revert h
    show (match evmx P r x c with
      | none => none
      | some (.nil, cc, mc) => match evmx P r x t with
        | none => none
        | some (w, d, m) => some (w, cc + 2 + d, mx mc m)
      | some (.cons _ _, cc, mc) => match evmx P r x f with
        | none => none
        | some (w, d, m) => some (w, cc + 2 + d, mx mc m)) = some (w, d, m) -> _
    cases hc : evmx P r x c with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk vc p2 =>
        cases p2 with
        | mk cc mc =>
          cases vc with
          | nil =>
            cases ht : evmx P r x t with
            | none => intro h; cases h
            | some q =>
              cases q with
              | mk w' q2 =>
                cases q2 with
                | mk d' m' =>
                  intro h
                  cases h
                  exact Nat.le_trans (evmx_arg x c .nil cc mc hc) (le_mxl _ _)
          | cons p1 p2 =>
            cases hf : evmx P r x f with
            | none => intro h; cases h
            | some q =>
              cases q with
              | mk w' q2 =>
                cases q2 with
                | mk d' m' =>
                  intro h
                  cases h
                  exact Nat.le_trans (evmx_arg x c (.cons p1 p2) cc mc hc) (le_mxl _ _)
  | .call i e, w, d, m, h => by
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => match r v (nthE P i) with
        | none => none
        | some (w, d, mb) => some (w, c + 2 + d, mx m mb)) = some (w, d, m) -> _
    cases he : evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          show (match r v (nthE P i) with
            | none => none
            | some (w, d, mb) => some (w, c + 2 + d, mx m0 mb)) = some (w, d, m) -> _
          cases hb : r v (nthE P i) with
          | none => intro h; cases h
          | some q =>
            cases q with
            | mk w' q2 =>
              cases q2 with
              | mk d' mb =>
                intro h
                cases h
                exact Nat.le_trans (evmx_arg x e v c m0 he) (le_mxl _ _)

end

theorem evm_ev (P : List E) : forall (n : Nat) (x : V) (e : E) (w : V) (d m : Nat),
    evm P n x e = some (w, d, m) -> ev P n x e = some (w, d)
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, x, e, w, d, m, h =>
    evmx_ev P (fun v e => evm P n v e) (fun v e => ev P n v e) (fun v e w d m hv => evm_ev P n v e w d m hv) x e w d m h

theorem evm_arg (P : List E) (n : Nat) (x : V) (e : E) (w : V) (d m : Nat) (h : evm P n x e = some (w, d, m)) :
    (cV x).length <= m := by
  cases n with
  | zero => cases h
  | succ n => exact evmx_arg P (fun v e => evm P n v e) x e w d m h

end Found.Pnp2975

#print axioms Found.Pnp2975.le_mxl
#print axioms Found.Pnp2975.le_mxr
#print axioms Found.Pnp2975.mx_le
#print axioms Found.Pnp2975.evmx_ev
#print axioms Found.Pnp2975.evmx_arg
#print axioms Found.Pnp2975.evm_ev
#print axioms Found.Pnp2975.evm_arg
