/-
  T326. found/RootEM -- electromagnetism, a branch of T321: the U(1) connection.

    * U(1) on the integers: the shift x -> x + a with its inverse x -> x - a (a pair of the
      chain with its two triangle equalities).
    * dF = 0: the U(1) case of the non-abelian Bianchi identity of T321 (found/RootBundle),
      and in flux form F_bottom = F_front + F_right + F_back + F_left + F_top on a cube.
    * d*F = J: the current is the divergence of the field; summed over a region it is the
      flux through its ends (Gauss), FundAll's telescoping sum.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.RootBundle
import lib.IntRing

namespace Found.RootEM

open OneMove LibInt Found.RootBundle

/-- U(1) acting on the integers by shifts: the pair (x -> x + a, x -> x - a). -/
def shift (a : Int) : Pair (Int -> Int) (Int -> Int) := Pair.mk (fun x => x + a) (fun x => x + -a)

theorem shift_inv (a : Int) : Inv (shift a) :=
  And.intro (fun x => by show x + a + -a = x; lib_int) (fun x => by show x + -a + a = x; lib_int)

/-- dF = 0 as the U(1) case of the Bianchi identity of T321. -/
theorem dF_zero (a b c d e f g h i j k l x : Int) : p2 (shift i) (p2 (shift g) (p1 (shift k) (p2 (shift k) (p1 (shift g) (p1 (shift i) (p2 (shift e) (p2 (shift k) (p2 (shift d) (p1 (shift l) (p2 (shift l) (p1 (shift d) (p1 (shift k) (p2 (shift b) (p2 (shift l) (p1 (shift h) (p1 (shift j) (p2 (shift j) (p2 (shift h) (p1 (shift l) (p1 (shift f) (p2 (shift j) (p1 (shift c) (p1 (shift i) (p2 (shift i) (p2 (shift c) (p1 (shift j) (p1 (shift a) (p2 (shift a) (p2 (shift f) (p1 (shift b) (p1 (shift e) (x)))))))))))))))))))))))))))))))) = x :=
  bianchi (shift a) (shift b) (shift c) (shift d) (shift e) (shift f) (shift g) (shift h) (shift i) (shift j) (shift k) (shift l) (shift_inv a) (shift_inv b) (shift_inv c) (shift_inv d) (shift_inv e) (shift_inv f) (shift_inv g) (shift_inv h) (shift_inv i) (shift_inv j) (shift_inv k) (shift_inv l) x

/-- The same in flux form: the bottom flux is the sum of the other five (outward orientation:
the total signed flux through the closed surface is zero). -/
theorem flux_form (a b c d e f g h i j k l : Int) :
    a + f + -b + -e = (a + j + -c + -i) + (f + l + -h + -j) + (-b + k + d + -l) + (-e + i + g + -k) + (c + h + -d + -g) := by
  lib_int

/-! ## d*F = J and Gauss -/

/-- Running sum on the integers (FundAll's Sigma). -/
def isum (f : Nat -> Int) : Nat -> Int
  | 0 => 0
  | n + 1 => isum f n + f n

/-- The current as the divergence of the field E along a line: J(x) = E(x+1) - E(x). -/
def current (E : Nat -> Int) (x : Nat) : Int := E (x + 1) + -E x

/-- Gauss: the charge in 0 .. N-1 is the flux through the ends. -/
theorem gauss (E : Nat -> Int) : forall N, isum (current E) N = E N + -E 0
  | 0 => by show (0 : Int) = E 0 + -E 0; lib_int
  | N + 1 => by
      show isum (current E) N + (E (N + 1) + -E N) = E (N + 1) + -E 0
      rw [gauss E N]
      lib_int

end Found.RootEM

#print axioms Found.RootEM.shift_inv
#print axioms Found.RootEM.dF_zero
#print axioms Found.RootEM.flux_form
#print axioms Found.RootEM.gauss
