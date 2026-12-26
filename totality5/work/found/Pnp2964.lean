/-
  T330 piece 2964. found/Pnp2964 -- cell 3, step C3-7 (s3, VL2): the stack machine of the language VL.
  A machine state is a control stack of frames K (evaluate e with argument x; build a cons; take a head or tail;
  branch on nil; call the i-th body) and a value stack. One step mstep does the first frame; every case is written out.
  If the big-step semantics of Pnp2963 gives value w in d steps, the machine started on ev e x over any stacks ks, vs
  reaches (ks, w :: vs) in exactly d steps (ad_evx for one body, ad_ev for the whole semantics).
    * K, St, mstep, run, run_add, ad_evx, ad_ev, ad_top.
  CIC dependence: none.
-/
import found.Pnp2963
import lib.Semi
namespace Found.Pnp2964
set_option autoImplicit false
open Found.Pnp2963

inductive K where
  | ev : E -> V -> K
  | mk : K
  | ah : K
  | at : K
  | br : E -> E -> V -> K
  | cl : Nat -> K

abbrev St := List K × List V

/-- one machine step. -/
def mstep (P : List E) : St -> St
  | ([], vs) => ([], vs)
  | (.ev .x x :: ks, vs) => (ks, x :: vs)
  | (.ev .nl _ :: ks, vs) => (ks, .nil :: vs)
  | (.ev (.cn a b) x :: ks, vs) => (.ev a x :: .ev b x :: .mk :: ks, vs)
  | (.ev (.hd e) x :: ks, vs) => (.ev e x :: .ah :: ks, vs)
  | (.ev (.tl e) x :: ks, vs) => (.ev e x :: .at :: ks, vs)
  | (.ev (.ifn c t f) x :: ks, vs) => (.ev c x :: .br t f x :: ks, vs)
  | (.ev (.call i e) x :: ks, vs) => (.ev e x :: .cl i :: ks, vs)
  | (.mk :: ks, []) => (.mk :: ks, [])
  | (.mk :: ks, [b]) => (.mk :: ks, [b])
  | (.mk :: ks, b :: a :: vs) => (ks, .cons a b :: vs)
  | (.ah :: ks, []) => (.ah :: ks, [])
  | (.ah :: ks, v :: vs) => (ks, hdV v :: vs)
  | (.at :: ks, []) => (.at :: ks, [])
  | (.at :: ks, v :: vs) => (ks, tlV v :: vs)
  | (.br t f x :: ks, []) => (.br t f x :: ks, [])
  | (.br t _ x :: ks, .nil :: vs) => (.ev t x :: ks, vs)
  | (.br _ f x :: ks, .cons _ _ :: vs) => (.ev f x :: ks, vs)
  | (.cl i :: ks, []) => (.cl i :: ks, [])
  | (.cl i :: ks, v :: vs) => (.ev (nthE P i) v :: ks, vs)

def run (P : List E) : Nat -> St -> St
  | 0, s => s
  | n + 1, s => run P n (mstep P s)

theorem run_add (P : List E) : forall (a b : Nat) (s : St), run P (a + b) s = run P b (run P a s)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by
    rw [Nat.succ_add]
    exact run_add P a b (mstep P s)

theorem e_cn (ca cb : Nat) : ca + cb + 2 = 1 + (ca + (cb + 1)) := by lib_nat
theorem e_2 (c : Nat) : c + 2 = 1 + (c + 1) := by lib_nat
theorem e_br (cc d' : Nat) : cc + 2 + d' = 1 + (cc + (1 + d')) := by lib_nat

section
variable (P : List E) (r : V -> E -> Option (V × Nat))

/-- **One body: the big-step result is reached by the machine in exactly d steps.** -/
theorem ad_evx (hr : forall v e w d, r v e = some (w, d) -> forall (ks : List K) (vs : List V),
      run P d (.ev e v :: ks, vs) = (ks, w :: vs)) (x : V) :
    forall (e : E) (w : V) (d : Nat), evx P r x e = some (w, d) -> forall (ks : List K) (vs : List V),
      run P d (.ev e x :: ks, vs) = (ks, w :: vs)
  | .x, w, d, h, ks, vs => by
    cases h
    rfl
  | .nl, w, d, h, ks, vs => by
    cases h
    rfl
  | .cn a b, w, d, h, ks, vs => by
    revert h
    show (match evx P r x a with
      | none => none
      | some (va, ca) => match evx P r x b with
        | none => none
        | some (vb, cb) => some (.cons va vb, ca + cb + 2)) = some (w, d) -> _
    cases ha : evx P r x a with
    | none => intro h; cases h
    | some pa =>
      cases pa with
      | mk va ca =>
        cases hb : evx P r x b with
        | none => intro h; cases h
        | some pb =>
          cases pb with
          | mk vb cb =>
            intro h
            cases h
            rw [e_cn, run_add, run_add]
            show run P (cb + 1) (run P ca (.ev a x :: .ev b x :: .mk :: ks, vs)) = _
            rw [ad_evx hr x a va ca ha, run_add, ad_evx hr x b vb cb hb]
            rfl
  | .hd e, w, d, h, ks, vs => by
    revert h
    show (match evx P r x e with
      | none => none
      | some (v, c) => some (hdV v, c + 2)) = some (w, d) -> _
    cases he : evx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v c =>
        intro h
        cases h
        rw [e_2, run_add, run_add]
        show run P 1 (run P c (.ev e x :: .ah :: ks, vs)) = _
        rw [ad_evx hr x e v c he]
        rfl
  | .tl e, w, d, h, ks, vs => by
    revert h
    show (match evx P r x e with
      | none => none
      | some (v, c) => some (tlV v, c + 2)) = some (w, d) -> _
    cases he : evx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v c =>
        intro h
        cases h
        rw [e_2, run_add, run_add]
        show run P 1 (run P c (.ev e x :: .at :: ks, vs)) = _
        rw [ad_evx hr x e v c he]
        rfl
  | .ifn c t f, w, d, h, ks, vs => by
    revert h
    show (match evx P r x c with
      | none => none
      | some (.nil, cc) => addC (cc + 2) (evx P r x t)
      | some (.cons _ _, cc) => addC (cc + 2) (evx P r x f)) = some (w, d) -> _
    cases hc : evx P r x c with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk vc cc =>
        cases vc with
        | nil =>
          intro h
          have ⟨d', ht, hd⟩ := addC_some (cc + 2) _ w d h
          rw [hd, e_br, run_add, run_add]
          show run P (1 + d') (run P cc (.ev c x :: .br t f x :: ks, vs)) = _
          rw [ad_evx hr x c .nil cc hc, run_add]
          exact ad_evx hr x t w d' ht ks vs
        | cons p1 p2 =>
          intro h
          have ⟨d', hf, hd⟩ := addC_some (cc + 2) _ w d h
          rw [hd, e_br, run_add, run_add]
          show run P (1 + d') (run P cc (.ev c x :: .br t f x :: ks, vs)) = _
          rw [ad_evx hr x c (.cons p1 p2) cc hc, run_add]
          exact ad_evx hr x f w d' hf ks vs
  | .call i e, w, d, h, ks, vs => by
    revert h
    show (match evx P r x e with
      | none => none
      | some (v, c) => addC (c + 2) (r v (nthE P i))) = some (w, d) -> _
    cases he : evx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v c =>
        intro h
        have ⟨d', hb, hd⟩ := addC_some (c + 2) _ w d h
        rw [hd, e_br, run_add, run_add]
        show run P (1 + d') (run P c (.ev e x :: .cl i :: ks, vs)) = _
        rw [ad_evx hr x e v c he, run_add]
        exact hr v (nthE P i) w d' hb ks vs

end

/-- **The whole semantics: the machine reaches the big-step value in exactly d steps.** -/
theorem ad_ev (P : List E) : forall (n : Nat) (x : V) (e : E) (w : V) (d : Nat), ev P n x e = some (w, d) ->
    forall (ks : List K) (vs : List V), run P d (.ev e x :: ks, vs) = (ks, w :: vs)
  | 0, _, _, _, _, h => by cases h
  | n + 1, x, e, w, d, h => ad_evx P (fun v e => ev P n v e) (fun v e w d hv => ad_ev P n v e w d hv) x e w d h

/-- from the start state, the result alone on the value stack. -/
theorem ad_top (P : List E) (n : Nat) (x : V) (e : E) (w : V) (d : Nat) (h : ev P n x e = some (w, d)) :
    run P d ([.ev e x], []) = ([], [w]) := ad_ev P n x e w d h [] []

end Found.Pnp2964

#print axioms Found.Pnp2964.run_add
#print axioms Found.Pnp2964.e_cn
#print axioms Found.Pnp2964.e_2
#print axioms Found.Pnp2964.e_br
#print axioms Found.Pnp2964.ad_evx
#print axioms Found.Pnp2964.ad_ev
#print axioms Found.Pnp2964.ad_top
