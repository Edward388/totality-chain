/-
  T330 piece 318. found/Pnp318 -- a decided language has uniform circuits of size quadratic in the
  tableau depth (route W, circuit side; the tableau form of "time T gives circuits of size O(T^2)").

  For a decider D within T0 steps, the layered circuit of lx_circ (Pnp317) for inputs of length n
  has Tz T0 n layers of width Tz T0 n + 3, so its size is at most Tz (Tz + 4) cD with a constant
  cD = K 3 2^(3K) of the machine MZ D alone (lx_size); together with lx_circ: L is decided on
  every length by one circuit of that size (lx_circ_size).
    * cD; lx_size, lx_circ_size.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp317

namespace Found.Pnp318

open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp43
open Found.Pnp280 (DecT)
open Found.Pnp294 (pinAll MZ d0 Tz jsZ)
open Found.Pnp44 (lay)
open Found.Pnp315 (sizeC sizeC_le)
open Found.Pnp316 (CircSat)
open Found.Pnp317 (lx_circ)

/-- The size constant of the machine of D. -/
def cD (D : List Ins) : Nat := K (MZ D) * (3 * pow2 (K (MZ D) + (K (MZ D) + K (MZ D))))

theorem lx_size (D : List Ins) (T0 : Nat -> Nat) (n : Nat) :
    sizeC (rule (MZ D)) (K (MZ D)) (Tz T0 n + 3) (Tz T0 n) <= Tz T0 n * ((Tz T0 n + 4) * cD D) :=
  sizeC_le (rule (MZ D)) (K (MZ D)) (Tz T0 n + 3) (Tz T0 n)

theorem lx_circ_size (D : List Ins) (T0 : Nat -> Nat) (L : List Bool -> Bool) (hD : DecT D T0 L) (n : Nat) :
    sizeC (rule (MZ D)) (K (MZ D)) (Tz T0 n + 3) (Tz T0 n) <= Tz T0 n * ((Tz T0 n + 4) * cD D) /\
    forall x : List Bool, x.length = n ->
      (L x = true <-> CircSat (rule (MZ D)) (K (MZ D)) (Tz T0 n + 3) (Tz T0 n) (jsZ D)
        (pinAll (lay (MZ D) (d0 D x)) (K (MZ D)) (Tz T0 n + 3))) := by
  refine And.intro (lx_size D T0 n) (fun x hx => ?_)
  rw [<- hx]
  exact lx_circ D T0 L hD x

end Found.Pnp318

#print axioms Found.Pnp318.lx_size
#print axioms Found.Pnp318.lx_circ_size
