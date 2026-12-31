/-
  T330 piece 3542. found/Pnp3542 -- chain 3, step c5d-14d: closed-form final bounds of the dnS loop.
  DNfun2 only looks at the length of its layer list, so with the dummy list rep J of length J, dnS from (1, N0) after
  J steps is DNfun2 (rep J) B 1 N0 (Pnp3541). Window 4's cube bound dn_cubeN then gives, under B1 B and the per-layer
  bound BX X (rep J) B, that the final degree D and the depth of the final norm N are both at most
  C^(3^J) with C = 4 X (2 depth N0 + 4); since N < 2^(depth N), the final N is below 2^(C^(3^J)).
    * rep, rep_len, dnS_cube, dnS_N_lt.
  CIC dependence: none.
-/
import found.Pnp3541
import lib.acc.AccConvCube
namespace Found.Pnp3542
set_option autoImplicit false
open Found.Pnp3514 (dnS)

/-- a dummy layer list of length J (DNfun2 only uses the length). -/
def rep : Nat -> List LibAccDepthSeed.Lay
  | 0 => []
  | J + 1 => ([], 0, []) :: rep J

theorem rep_len : forall J, (rep J).length = J
  | 0 => rfl
  | J + 1 => congrArg Nat.succ (rep_len J)

/-- **closed-form final degree and depth of the loop from (1, N0).** -/
theorem dnS_cube (X : Nat) (hX : 1 <= X) (B : List (Nat × Nat)) (N0 J : Nat)
    (hB : LibAccDNBound.B1 B) (hT : LibAccB3Cube.BX X (rep J) B) :
    (dnS B 1 N0 J).2.1 <= (4 * X * (2 * LibAccAmpDepth.depth N0 + 4)) ^ (3 ^ J) /\
    LibAccAmpDepth.depth (dnS B 1 N0 J).2.2 <= (4 * X * (2 * LibAccAmpDepth.depth N0 + 4)) ^ (3 ^ J) := by
  have e : (dnS B 1 N0 (rep J).length).2 = LibAccFold2.DNfun2 (rep J) B 1 N0 := Found.Pnp3541.dnS_dnfun (rep J) B 1 N0
  rw [rep_len J] at e
  have h := LibAccConvCube.dn_cubeN X hX (rep J) B N0 hB hT
  rw [rep_len J] at h
  rw [e]
  exact h

/-- the final norm itself is below 2 to that power. -/
theorem dnS_N_lt (X : Nat) (hX : 1 <= X) (B : List (Nat × Nat)) (N0 J : Nat)
    (hB : LibAccDNBound.B1 B) (hT : LibAccB3Cube.BX X (rep J) B) :
    (dnS B 1 N0 J).2.2 < 2 ^ ((4 * X * (2 * LibAccAmpDepth.depth N0 + 4)) ^ (3 ^ J)) :=
  Nat.lt_of_lt_of_le (LibAccAmpDepth.depth_spec _)
    (Nat.pow_le_pow_right (Nat.le_succ 1) (dnS_cube X hX B N0 J hB hT).2)

end Found.Pnp3542

#print axioms Found.Pnp3542.rep_len
#print axioms Found.Pnp3542.dnS_cube
#print axioms Found.Pnp3542.dnS_N_lt
