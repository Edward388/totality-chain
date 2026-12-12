/-
  ns/AgmonAbsorb.lean — T37 (goal G859c2b2, piece d1): absorbing the two Agmon force terms into the H³ dissipation,
  over an ordered field (scalar lemmas). With x = Kc + 2 chosen by CutChoose (9x⁴Z ≤ 16B above the first cut) and
  the interpolation A² ≤ ZB:
    t1_quart   9³·(x³Z²)⁴ ≤ 16³·Z⁵B³
    t2_quart   9·(xZA)⁴ ≤ 16·Z⁵B³
    absorb     m·T⁴ ≤ c·Z⁵B³ and c·Z⁵ ≤ m·4e³D  ⇒  T ≤ e·B + D          (RootYoung.root4)
    absorb2    T² ≤ Z³B and Z³ ≤ 4eD  ⇒  T ≤ e·B + D                     (RootYoung.root2; the first cut, x = 2)
    za_sq      A² ≤ ZB  ⇒  (ZA)² ≤ Z³B
  so every force term is ≤ εB + C(ε)·Z^k: the H² step closes with an additive constant (G859c2c).

  Lean 4 core plus ns/RootYoung, ns/EnstGlobal, ns/ForceSob, ns/WeightedCS.
-/
import ns.RootYoung
import ns.EnstLocal
import ns.WeightedCS

namespace AgmonAbsorb
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge RootYoung

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def q4 (x : R) : R := K.mul (K.mul x x) (K.mul x x)
def c3 (x : R) : R := K.mul (K.mul x x) x
def q5 (x : R) : R := K.mul x (q4 K x)

theorem cube_mono (X Y : R) (hX : O.nn X) (hY : O.nn Y) (h : Le K O.toCone X Y) :
    Le K O.toCone (c3 K X) (c3 K Y) := by
  have s := WeightedCS.le_mul_both' K O.toCone X Y X Y hX hY h h
  exact WeightedCS.le_mul_both' K O.toCone (K.mul X X) (K.mul Y Y) X Y (O.nn_sq X) hY s h

/-- 9³·(x³Z²)⁴ ≤ 16³·Z⁵B³ -/
theorem t1_quart (x Z B : R) (hZ : O.nn Z) (hB : O.nn B)
    (h : Le K O.toCone (K.mul (castN K 9) (K.mul (q4 K x) Z)) (K.mul (castN K 16) B)) :
    Le K O.toCone (K.mul (c3 K (castN K 9)) (q4 K (K.mul (c3 K x) (K.mul Z Z))))
      (K.mul (c3 K (castN K 16)) (K.mul (q5 K Z) (c3 K B))) := by
  have hX : O.nn (K.mul (castN K 9) (K.mul (q4 K x) Z)) :=
    O.nn_mul _ _ (RatModel.nn_cast K O.toCone 9) (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) hZ)
  have hY : O.nn (K.mul (castN K 16) B) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 16) hB
  have s := cube_mono K O _ _ hX hY h
  have hZ5 : O.nn (q5 K Z) := O.nn_mul _ _ hZ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _))
  have s5 := ForceSob.le_mul_right' K O.toCone s hZ5
  have e1 : K.mul (c3 K (castN K 9)) (q4 K (K.mul (c3 K x) (K.mul Z Z)))
      = K.mul (c3 K (K.mul (castN K 9) (K.mul (q4 K x) Z))) (q5 K Z) := by
    unfold q5 q4 c3; lib_ring
  have e2 : K.mul (c3 K (castN K 16)) (K.mul (q5 K Z) (c3 K B)) = K.mul (c3 K (K.mul (castN K 16) B)) (q5 K Z) := by
    unfold q5 q4 c3; lib_ring
  rw [e1, e2]; exact s5

/-- 9·(xZA)⁴ ≤ 16·Z⁵B³ -/
theorem t2_quart (x Z A B : R) (hZ : O.nn Z) (hB : O.nn B)
    (h : Le K O.toCone (K.mul (castN K 9) (K.mul (q4 K x) Z)) (K.mul (castN K 16) B))
    (hA : Le K O.toCone (K.mul A A) (K.mul Z B)) :
    Le K O.toCone (K.mul (castN K 9) (q4 K (K.mul x (K.mul Z A))))
      (K.mul (castN K 16) (K.mul (q5 K Z) (c3 K B))) := by
  have hX : O.nn (K.mul (castN K 9) (K.mul (q4 K x) Z)) :=
    O.nn_mul _ _ (RatModel.nn_cast K O.toCone 9) (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) hZ)
  have hZB : O.nn (K.mul Z B) := O.nn_mul _ _ hZ hB
  have s2 := EnstLocal.sq_mono K O _ _ (O.nn_sq A) hZB hA
  have s := WeightedCS.le_mul_both' K O.toCone _ _ _ _ hX (O.nn_sq _) h s2
  have hZ3 : O.nn (c3 K Z) := O.nn_mul _ _ (O.nn_sq _) hZ
  have s3 := ForceSob.le_mul_right' K O.toCone s hZ3
  have e1 : K.mul (castN K 9) (q4 K (K.mul x (K.mul Z A)))
      = K.mul (K.mul (K.mul (castN K 9) (K.mul (q4 K x) Z)) (K.mul (K.mul A A) (K.mul A A))) (c3 K Z) := by
    unfold c3 q4; lib_ring
  have e2 : K.mul (castN K 16) (K.mul (q5 K Z) (c3 K B))
      = K.mul (K.mul (K.mul (castN K 16) B) (K.mul (K.mul Z B) (K.mul Z B))) (c3 K Z) := by
    unfold q5 q4 c3; lib_ring
  rw [e1, e2]; exact s3

/-- **m·T⁴ ≤ c·Z⁵B³, c·Z⁵ ≤ m·4e³D ⇒ T ≤ eB + D** -/
theorem absorb (T Z B c m e D : R) (hm : O.nn m) (hm0 : m ≠ K.zero) (hB : O.nn B) (he : O.nn e) (hD : O.nn D)
    (hT : Le K O.toCone (K.mul m (q4 K T)) (K.mul c (K.mul (q5 K Z) (c3 K B))))
    (hcD : Le K O.toCone (K.mul c (q5 K Z)) (K.mul m (K.mul (four K) (K.mul (c3 K e) D)))) :
    Le K O.toCone T (K.add (K.mul e B) D) := by
  have hB3 : O.nn (c3 K B) := O.nn_mul _ _ (O.nn_sq _) hB
  have s := ForceSob.le_mul_right' K O.toCone hcD hB3
  have e1 : K.mul c (K.mul (q5 K Z) (c3 K B)) = K.mul (K.mul c (q5 K Z)) (c3 K B) := by lib_ring
  have e2 : K.mul (K.mul m (K.mul (four K) (K.mul (c3 K e) D))) (c3 K B)
      = K.mul m (K.mul (four K) (K.mul (K.mul (K.mul (K.mul e B) (K.mul e B)) (K.mul e B)) D)) := by
    unfold c3; lib_ring
  rw [e1] at hT
  rw [e2] at s
  have t := le_trans' K O.toCone _ _ _ hT s
  have t' := EnstGlobal.le_of_mul_le K O m _ _ hm hm0 t
  exact root4 K O (K.mul e B) D T (O.nn_mul _ _ he hB) hD t'

/-- (ZA)² ≤ Z³B from A² ≤ ZB -/
theorem za_sq (Z A B : R) (hA : Le K O.toCone (K.mul A A) (K.mul Z B)) :
    Le K O.toCone (K.mul (K.mul Z A) (K.mul Z A)) (K.mul (c3 K Z) B) := by
  have s := le_mul_nn K O.toCone (K.mul Z Z) _ _ (O.nn_sq Z) hA
  have e1 : K.mul (K.mul Z A) (K.mul Z A) = K.mul (K.mul Z Z) (K.mul A A) := by lib_ring
  have e2 : K.mul (c3 K Z) B = K.mul (K.mul Z Z) (K.mul Z B) := by unfold c3; lib_ring
  rw [e1, e2]; exact s

/-- **T² ≤ Z³B, Z³ ≤ 4eD ⇒ T ≤ eB + D** -/
theorem absorb2 (T Z B e D : R) (hB : O.nn B) (he : O.nn e) (hD : O.nn D)
    (hT : Le K O.toCone (K.mul T T) (K.mul (c3 K Z) B))
    (hZD : Le K O.toCone (c3 K Z) (K.mul (four K) (K.mul e D))) :
    Le K O.toCone T (K.add (K.mul e B) D) := by
  have s := ForceSob.le_mul_right' K O.toCone hZD hB
  have e2 : K.mul (K.mul (four K) (K.mul e D)) B = K.mul (four K) (K.mul (K.mul e B) D) := by lib_ring
  rw [e2] at s
  exact root2 K O (K.mul e B) D T (O.nn_mul _ _ he hB) hD (le_trans' K O.toCone _ _ _ hT s)

end Gen

end AgmonAbsorb

#print axioms AgmonAbsorb.cube_mono
#print axioms AgmonAbsorb.t1_quart
#print axioms AgmonAbsorb.t2_quart
#print axioms AgmonAbsorb.absorb
#print axioms AgmonAbsorb.za_sq
#print axioms AgmonAbsorb.absorb2
