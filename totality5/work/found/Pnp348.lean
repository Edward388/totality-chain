/-
  T330 piece 348. found/Pnp348 -- falsified terms stay falsified under extension (route W,
  algorithmic side: eleventh piece toward satisfiability of bounded-depth circuits; in Razborov's
  decoding the terms before the block's term are falsified by rho, hence by rho extended by the
  code, so the first term not falsified is found again).

  An assignment extends another when it keeps every assigned value (Pnp335.Ext). A literal or a term
  falsified by rho is falsified by every extension (litF_ext, falsT_ext). Setting a free variable is
  an extension (ext_upd), extensions compose (ext_trans), and extending rho along an NF path is an
  extension (ext_updL).
    * litF_ext, falsT_ext, ext_trans, ext_upd, ext_updL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp347

namespace Found.Pnp348

open Found.Pnp327 (upd upd_same upd_other)
open Found.Pnp329 (beq_eq)
open Found.Pnp335 (Ext)
open Found.Pnp337 (Term)
open Found.Pnp339 (litF falsT)
open Found.Pnp343 (NF)
open Found.Pnp344 (updL)

theorem litF_ext (rho r : Nat -> Option Bool) (he : Ext rho r) (l : Bool × Nat)
    (h : litF rho l = true) : litF r l = true := by
  revert h
  show (match rho l.2 with
    | none => false
    | some b => Found.Pnp339.opp b l.1) = true ->
    (match r l.2 with
    | none => false
    | some b => Found.Pnp339.opp b l.1) = true
  cases e : rho l.2 with
  | none => intro h; cases h
  | some b => intro h; rw [he l.2 b e]; exact h

theorem falsT_ext (rho r : Nat -> Option Bool) (he : Ext rho r) :
    forall t : Term, falsT rho t = true -> falsT r t = true
  | [], h => h
  | l :: t, h => by
    revert h
    show (litF rho l || falsT rho t) = true -> (litF r l || falsT r t) = true
    cases e : litF rho l with
    | true => intro _; rw [litF_ext rho r he l e]; rfl
    | false =>
      intro h
      cases litF r l with
      | true => rfl
      | false => exact falsT_ext rho r he t h

theorem ext_trans (a b c : Nat -> Option Bool) (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  fun w x h => h2 w x (h1 w x h)

theorem ext_upd (rho : Nat -> Option Bool) (v : Nat) (b : Bool) (hv : rho v = none) :
    Ext rho (upd rho v b) := by
  intro w x h
  cases e : Nat.beq w v with
  | true => rw [beq_eq w v e, hv] at h; cases h
  | false => rw [upd_other rho v w b e]; exact h

/-- Extending rho along an NF path is an extension of rho. -/
theorem ext_updL : forall (p : List (Nat × Bool)) (rho : Nat -> Option Bool), NF rho p ->
    Ext rho (updL rho p)
  | [], _, _ => fun _ _ h => h
  | (v, b) :: p, rho, h =>
    ext_trans rho (upd rho v b) (updL (upd rho v b) p) (ext_upd rho v b h.1)
      (ext_updL p (upd rho v b) h.2)

end Found.Pnp348

#print axioms Found.Pnp348.litF_ext
#print axioms Found.Pnp348.falsT_ext
#print axioms Found.Pnp348.ext_trans
#print axioms Found.Pnp348.ext_upd
#print axioms Found.Pnp348.ext_updL
