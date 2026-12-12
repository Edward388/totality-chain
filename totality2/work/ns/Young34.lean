/-
  ns/Young34.lean — T37 cycle 176: the 3D stretching step in Riccati form, by a sum-of-squares Young inequality.

  Lean 4 core plus lib/Gronwall (le), lib/RingTac.
    young34     3A⁴ + B⁴ − 4A³B = (A − B)²(2A² + (A + B)²) ≥ 0            (Young with exponents 4/3, 4)
    step34      Z' ≤ Z + h(κ q s³ − ν s⁴), q⁴ = Z³  ⇒  4ν³ Z' ≤ 4ν³ Z + h κ⁴ Z³
  With the measured stretching bound S ≤ κ Z^{3/4} P^{3/4} (κ ≈ 0.025, cycle 141; q = Z^{3/4}, s = P^{1/4})
  this is z' ≤ z + h (κ⁴/4ν³) z³: the Riccati step whose discrete blow-up time is the 3D local existence time.
-/
import lib.Gronwall

namespace Young34
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (P : Pos K)

def sq (x : R) : R := K.mul x x
def p4 (x : R) : R := sq K (sq K x)

theorem young34 (A B : R) :
    P.nn (sub K (K.add (K.add (p4 K A) (K.add (p4 K A) (p4 K A))) (p4 K B))
      (K.add (K.add (K.mul (K.mul A (sq K A)) B) (K.mul (K.mul A (sq K A)) B))
             (K.add (K.mul (K.mul A (sq K A)) B) (K.mul (K.mul A (sq K A)) B)))) := by
  rw [show sub K (K.add (K.add (p4 K A) (K.add (p4 K A) (p4 K A))) (p4 K B))
      (K.add (K.add (K.mul (K.mul A (sq K A)) B) (K.mul (K.mul A (sq K A)) B))
             (K.add (K.mul (K.mul A (sq K A)) B) (K.mul (K.mul A (sq K A)) B)))
      = K.mul (sq K (sub K A B)) (K.add (K.add (sq K A) (sq K A)) (sq K (K.add A B))) by unfold p4 sq; lib_ring]
  exact P.nn_mul _ _ (P.nn_sq _) (P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _))

def four (x : R) : R := K.add (K.add x x) (K.add x x)

theorem four_nn (ν : R) (hν : P.nn ν) : P.nn (four K (K.mul ν (sq K ν))) := by
  have h3 : P.nn (K.mul ν (sq K ν)) := P.nn_mul _ _ hν (P.nn_sq ν)
  exact P.nn_add _ _ (P.nn_add _ _ h3 h3) (P.nn_add _ _ h3 h3)

/-- **3D stretching step in Riccati form.** -/
theorem step34 (Z Z' h κ q s ν : R) (hh : P.nn h) (hν : P.nn ν) (hq : sq K (sq K q) = K.mul Z (sq K Z))
    (step : le K P Z' (K.add Z (K.mul h (sub K (K.mul (K.mul κ q) (K.mul s (sq K s))) (K.mul ν (p4 K s)))))) :
    le K P (K.mul (four K (K.mul ν (sq K ν))) Z')
      (K.add (K.mul (four K (K.mul ν (sq K ν))) Z) (K.mul h (K.mul (p4 K κ) (K.mul Z (sq K Z))))) := by
  have y := young34 K P (K.mul ν s) (K.mul κ q)
  unfold le at step ⊢
  -- target − 4ν³Z' = 4ν³·(step defect) + h·[Young defect] + h·(νs)⁴
  rw [show K.mul (p4 K κ) (K.mul Z (sq K Z)) = p4 K (K.mul κ q) by rw [← hq]; unfold p4 sq; lib_ring]
  rw [show sub K (K.add (K.mul (four K (K.mul ν (sq K ν))) Z) (K.mul h (p4 K (K.mul κ q))))
        (K.mul (four K (K.mul ν (sq K ν))) Z')
      = K.add (K.add (K.mul (four K (K.mul ν (sq K ν)))
            (sub K (K.add Z (K.mul h (sub K (K.mul (K.mul κ q) (K.mul s (sq K s))) (K.mul ν (p4 K s))))) Z'))
          (K.mul h (sub K (K.add (K.add (p4 K (K.mul ν s)) (K.add (p4 K (K.mul ν s)) (p4 K (K.mul ν s)))) (p4 K (K.mul κ q)))
            (K.add (K.add (K.mul (K.mul (K.mul ν s) (sq K (K.mul ν s))) (K.mul κ q)) (K.mul (K.mul (K.mul ν s) (sq K (K.mul ν s))) (K.mul κ q)))
                   (K.add (K.mul (K.mul (K.mul ν s) (sq K (K.mul ν s))) (K.mul κ q)) (K.mul (K.mul (K.mul ν s) (sq K (K.mul ν s))) (K.mul κ q)))))))
        (K.mul h (p4 K (K.mul ν s))) by unfold four p4 sq; lib_ring]
  exact P.nn_add _ _ (P.nn_add _ _ (P.nn_mul _ _ (four_nn K P ν hν) step) (P.nn_mul _ _ hh y)) (P.nn_mul _ _ hh (P.nn_sq _))

end Young34

#print axioms Young34.young34
#print axioms Young34.four_nn
#print axioms Young34.step34
