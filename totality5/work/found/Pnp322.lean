/-
  T330 piece 322. found/Pnp322 -- the instance language of coded layered circuits with the depth in
  binary (route W, circuit side): instances of exponential-time languages stay short.

  CSIB D z reads z as a pair (u, x) and uses the depth val u (u read as a binary number, Owf295).
  If D decides L within T0 steps and the depth Tz T0 n is below 2^(B n), then L x holds exactly
  when CSIB D holds at instB B T0 x = enc (binB (B |x|) (Tz T0 |x|)) x (lx_instB); this instance
  has length 2 B |x| + |x| + 2 (len_instB), so for B linear in n the instance is linear in |x| even
  when the depth is exponential.
    * CSIB, instB; len_dbl, len_enc, len_instB, lx_instB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp321

namespace Found.Pnp322

open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp43
open Found.Pnp44 (lay)
open Found.Pnp280 (DecT)
open Found.Pnp294 (pinAll MZ d0 Tz jsZ)
open Found.Pnp319 (encR)
open Found.Pnp320 (CSat lx_code)
open Found.Owf219 (unE unE_enc)
open Found.Owf295 (val)
open Found.Owf308 (binB binB_len binB_val)

/-- The instance language with the depth in binary. -/
def CSIB (D : List Ins) (z : List Bool) : Prop :=
  CSat (encR (rule (MZ D)) (K (MZ D))) (K (MZ D)) (val (unE z).1 + 3) (val (unE z).1) (jsZ D)
    (pinAll (lay (MZ D) (d0 D (unE z).2)) (K (MZ D)) (val (unE z).1 + 3))

/-- The instance of x: the depth as a B |x|-bit number, then x. -/
def instB (B T0 : Nat -> Nat) (x : List Bool) : List Bool := enc (binB (B x.length) (Tz T0 x.length)) x

theorem len_dbl : forall u : List Bool, (Found.Pnp4.dbl u).length = u.length + u.length
  | [] => rfl
  | _ :: u => by
    show (Found.Pnp4.dbl u).length + 1 + 1 = u.length + 1 + (u.length + 1)
    rw [len_dbl u, Nat.add_succ (u.length + 1) u.length, Nat.succ_add u.length u.length]

theorem len_enc (u x : List Bool) : (enc u x).length = u.length + u.length + (x.length + 2) := by
  show (Found.Pnp4.dbl u ++ (true :: true :: x)).length = _
  rw [Found.Pnp314.len_app, len_dbl]
  rfl

theorem len_instB (B T0 : Nat -> Nat) (x : List Bool) :
    (instB B T0 x).length = B x.length + B x.length + (x.length + 2) := by
  show (enc (binB (B x.length) (Tz T0 x.length)) x).length = _
  rw [len_enc, binB_len]

theorem lx_instB (D : List Ins) (B T0 : Nat -> Nat) (L : List Bool -> Bool) (hD : DecT D T0 L)
    (hB : forall n, Tz T0 n + 1 <= pow2 (B n)) (x : List Bool) : L x = true <-> CSIB D (instB B T0 x) := by
  show L x = true <-> CSat (encR (rule (MZ D)) (K (MZ D))) (K (MZ D))
    (val (unE (enc (binB (B x.length) (Tz T0 x.length)) x)).1 + 3) (val (unE (enc (binB (B x.length) (Tz T0 x.length)) x)).1)
    (jsZ D) (pinAll (lay (MZ D) (d0 D (unE (enc (binB (B x.length) (Tz T0 x.length)) x)).2)) (K (MZ D))
      (val (unE (enc (binB (B x.length) (Tz T0 x.length)) x)).1 + 3))
  rw [unE_enc, binB_val (B x.length) (Tz T0 x.length) (hB x.length)]
  exact lx_code D T0 L hD x

end Found.Pnp322

#print axioms Found.Pnp322.len_dbl
#print axioms Found.Pnp322.len_enc
#print axioms Found.Pnp322.len_instB
#print axioms Found.Pnp322.lx_instB
