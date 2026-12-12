/-
  T330 piece 321. found/Pnp321 -- the instance language of coded layered circuits (route W, circuit
  side).

  For a register program D the instance language CSI D reads a string z as a pair (u, x)
  (Owf219.unE) and asks whether the layered circuit with the constant code of the padded machine of
  D, |u| layers, width |u| + 3, the input pins of x and the output wires jsZ D is satisfiable. If D
  decides L within T0 steps then L x holds exactly when CSI D holds at the instance
  inst T0 x = enc (1^(Tz T0 |x|)) x (lx_inst): the instance has length 2 Tz + 2 + |x| and is
  built from x alone, the circuit itself being given by the constant code encR (rule (MZ D)) K.
    * CSI, inst; lx_inst.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp320

namespace Found.Pnp321

open Found.Pnp4 (enc)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr tr_len)
open Found.Pnp43
open Found.Pnp44 (lay)
open Found.Pnp280 (DecT)
open Found.Pnp294 (pinAll MZ d0 Tz jsZ)
open Found.Pnp319 (encR)
open Found.Pnp320 (CSat lx_code)
open Found.Owf219 (unE unE_enc)

/-- The instance language of the coded layered circuits of D. -/
def CSI (D : List Ins) (z : List Bool) : Prop :=
  CSat (encR (rule (MZ D)) (K (MZ D))) (K (MZ D)) ((unE z).1.length + 3) (unE z).1.length (jsZ D)
    (pinAll (lay (MZ D) (d0 D (unE z).2)) (K (MZ D)) ((unE z).1.length + 3))

/-- The instance of x: the depth in unary, then x. -/
def inst (T0 : Nat -> Nat) (x : List Bool) : List Bool := enc (tr (Tz T0 x.length)) x

theorem lx_inst (D : List Ins) (T0 : Nat -> Nat) (L : List Bool -> Bool) (hD : DecT D T0 L) (x : List Bool) :
    L x = true <-> CSI D (inst T0 x) := by
  show L x = true <-> CSat (encR (rule (MZ D)) (K (MZ D))) (K (MZ D)) ((unE (enc (tr (Tz T0 x.length)) x)).1.length + 3)
    (unE (enc (tr (Tz T0 x.length)) x)).1.length (jsZ D)
    (pinAll (lay (MZ D) (d0 D (unE (enc (tr (Tz T0 x.length)) x)).2)) (K (MZ D))
      ((unE (enc (tr (Tz T0 x.length)) x)).1.length + 3))
  rw [unE_enc, tr_len]
  exact lx_code D T0 L hD x

end Found.Pnp321

#print axioms Found.Pnp321.lx_inst
