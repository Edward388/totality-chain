/-
  ns/DyNBound.lean — T37 cycle 756 (goal G469): the dyadic nonlinearity is controlled by mode bounds, over any ring
  with a positive cone (ℚ included): if s_i² ≤ B_i for i = n, n+1, n+2 then
    dyN(c, s)_n² ≤ 2 c_n² B_n² + 2 c_{n+1}² B_{n+1} B_{n+2}.
  With MidRecover and GoodModes this bounds a_{t+1} at a good time by the midpoint mode bounds.

  Lean 4 core plus ns/MidRecover (sq_add_le, le_two_mul), NSChain (dyN), lib/RingTac (lib_ring).
    mul_le_mul'  0 ≤ x ≤ X, 0 ≤ y ≤ Y ⇒ x y ≤ X Y
    dyN_sq       the bound above
-/
import ns.MidRecover

namespace DyNBound
open DetChain NSChain LibRing DyadicLarge MidRecover

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem mul_le_mul' (x X y Y : R) (hx : P.nn x) (hY : P.nn Y) (h1 : Le K P x X) (h2 : Le K P y Y) :
    Le K P (K.mul x y) (K.mul X Y) := by
  have a1 : Le K P (K.mul x y) (K.mul x Y) := le_two_mul K P x y Y hx h2
  have a2 : Le K P (K.mul x Y) (K.mul X Y) := by
    cases h1 with
    | intro d hd => exact ⟨K.mul d Y, P.nn_mul _ _ hd.1 hY, by rw [← hd.2]; lib_ring⟩
  exact le_trans' K P _ _ _ a1 a2

theorem dyN_sq (c s : Nat → R) (n : Nat) (B0 B1 B2 : R) (hB2 : P.nn B2)
    (h0 : Le K P (K.mul (s n) (s n)) B0) (h1 : Le K P (K.mul (s (n + 1)) (s (n + 1))) B1)
    (h2 : Le K P (K.mul (s (n + 2)) (s (n + 2))) B2) (hB0 : P.nn B0) :
    Le K P (K.mul (dyN K c s n) (dyN K c s n))
      (K.add (two K (K.mul (K.mul (c n) (c n)) (K.mul B0 B0)))
        (two K (K.mul (K.mul (c (n + 1)) (c (n + 1))) (K.mul B1 B2)))) := by
  unfold dyN
  have l := sq_add_le K P (K.mul (c n) (K.mul (s n) (s n))) (K.neg (K.mul (c (n + 1)) (K.mul (s (n + 1)) (s (n + 2)))))
  apply le_trans' K P _ _ _ l
  unfold two
  -- (c s²)² = c² (s²)(s²) ≤ c² B0 B0 ;  (−c' s1 s2)² = c'² (s1²)(s2²) ≤ c'² B1 B2
  have p0 := mul_le_mul' K P _ _ _ _ (P.nn_sq (s n)) hB0 h0 h0
  have p1 := mul_le_mul' K P _ _ _ _ (P.nn_sq (s (n + 1))) hB2 h1 h2
  have q0 := le_two_mul K P (K.mul (c n) (c n)) _ _ (P.nn_sq _) p0
  have q1 := le_two_mul K P (K.mul (c (n + 1)) (c (n + 1))) _ _ (P.nn_sq _) p1
  have e0 : K.mul (K.mul (c n) (K.mul (s n) (s n))) (K.mul (c n) (K.mul (s n) (s n)))
      = K.mul (K.mul (c n) (c n)) (K.mul (K.mul (s n) (s n)) (K.mul (s n) (s n))) := by lib_ring
  have e1 : K.mul (K.neg (K.mul (c (n + 1)) (K.mul (s (n + 1)) (s (n + 2)))))
      (K.neg (K.mul (c (n + 1)) (K.mul (s (n + 1)) (s (n + 2)))))
      = K.mul (K.mul (c (n + 1)) (c (n + 1))) (K.mul (K.mul (s (n + 1)) (s (n + 1))) (K.mul (s (n + 2)) (s (n + 2)))) := by
    lib_ring
  rw [e0, e1]
  exact le_add' K P _ _ _ _ (le_add' K P _ _ _ _ q0 q0) (le_add' K P _ _ _ _ q1 q1)

end Gen

end DyNBound

#print axioms DyNBound.mul_le_mul'
#print axioms DyNBound.dyN_sq
