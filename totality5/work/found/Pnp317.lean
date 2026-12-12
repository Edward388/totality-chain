/-
  T330 piece 317. found/Pnp317 -- the padded diagonal language through circuit satisfiability
  (route W, circuit side).

  For a decider D of L within T0 steps (Pnp280 DecT), L x = true exactly when the layered circuit
  of the padded track machine MZ D (Pnp314), with Tz T0 |x| layers, width Tz T0 |x| + 3, the input
  pins of x and output wires jsZ D, is satisfiable (lx_circ): Pnp294.lx_cnf gives the tableau CNF
  and Pnp316.circ_iff turns it into the circuit.
    * k_pos, js_in, lx_circ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp316

namespace Found.Pnp317

open Found.Pnp20 (Ins)
open Found.Pnp43
open Found.Pnp280 (DecT)
open Found.Pnp287 (AllIn)
open Found.Pnp294 (pinAll MZ d0 Tz jsZ DC lt_add2 lx_cnf)
open Found.Pnp44 (lay)
open Found.Pnp316 (CircSat circ_iff)

theorem k_pos (D : List Ins) : 0 < K (MZ D) := Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_add2 (MZ D).m (MZ D).k)

theorem js_in (D : List Ins) (T : Nat) : AllIn (T + 3) (K (MZ D)) (jsZ D) :=
  And.intro (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (And.intro (lt_add2 (MZ D).m (MZ D).k)
    (And.intro (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))) (And.intro (lt_add2 (MZ D).m (MZ D).k) True.intro)))

/-- A decided language is decided by satisfiability of a uniform layered circuit. -/
theorem lx_circ (D : List Ins) (T0 : Nat -> Nat) (L : List Bool -> Bool) (hD : DecT D T0 L) (x : List Bool) :
    L x = true <-> CircSat (rule (MZ D)) (K (MZ D)) (Tz T0 x.length + 3) (Tz T0 x.length) (jsZ D)
      (pinAll (lay (MZ D) (d0 D x)) (K (MZ D)) (Tz T0 x.length + 3)) :=
  (lx_cnf D T0 L hD x).trans
    (circ_iff (rule (MZ D)) (K (MZ D)) (Tz T0 x.length + 3) (Tz T0 x.length) (k_pos D) (jsZ D)
      (js_in D (Tz T0 x.length)) _)

end Found.Pnp317

#print axioms Found.Pnp317.k_pos
#print axioms Found.Pnp317.js_in
#print axioms Found.Pnp317.lx_circ
