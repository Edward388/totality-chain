/-
  ns/ZGron.lean — T37 map step 2½D-H1 (piece -4c): the ratio form of the discrete Gronwall inequality, over an
  ordered ring, and the move of the vertical mass of s = a' + a to the left of the one-step H¹ inequality:
      c X' + E ≤ c X + g (X' + X),  E ≥ 0   ⇒   (c − g) X' ≤ (c + g) X                     (shift)
      a_t Z_{t+1} ≤ b_t Z_t,  a_t, b_t ≥ 0   ⇒   Π_{t<T} a_t · Z_T ≤ Π_{t<T} b_t · Z_0       (ratio_gronwall)
  With c = 2ν and g = 2h·R_t (ns/ZH1Step, ns/ZPar) this bounds θ = u_z in H¹ by its initial value and the product
  Π (ν + hR_t)/(ν − hR_t), where R_t involves only the planar flow.
    shift, ratio_gronwall
  Lean 4 core plus ns/EnstGronwall. Proofs by hand.
-/
import ns.EnstGronwall

namespace ZGron
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **Move g·X' to the left.** -/
theorem shift (c g X X' E : R) (hE : O.nn E)
    (H : Le K O.toCone (K.add (K.mul c X') E) (K.add (K.mul c X) (K.mul g (K.add X' X)))) :
    Le K O.toCone (K.mul (K.add c (K.neg g)) X') (K.mul (K.add c g) X) :=
  match H with
  | ⟨d, hd, e⟩ => ⟨K.add E d, O.nn_add _ _ hE hd, by
      have e' : K.add (K.mul (K.add c (K.neg g)) X') (K.add E d)
          = K.add (K.add (K.add (K.mul c X') E) d) (K.neg (K.mul g X')) := by lib_ring
      rw [e', e]
      lib_ring⟩

/-- **Ratio Gronwall.** -/
theorem ratio_gronwall (a b Z : Nat → R) (ha : ∀ t, O.nn (a t)) (hb : ∀ t, O.nn (b t))
    (step : ∀ t, Le K O.toCone (K.mul (a t) (Z (t + 1))) (K.mul (b t) (Z t))) :
    ∀ T, Le K O.toCone (K.mul (prodN K a T) (Z T)) (K.mul (prodN K b T) (Z 0))
  | 0 => le_refl' K O.toCone _
  | T + 1 => by
    have ih := ratio_gronwall a b Z ha hb step T
    have m1 := le_mul_nn K O.toCone (prodN K a T) _ _ (prod_nn K O a ha T) (step T)
    have m2 := le_mul_nn K O.toCone (b T) _ _ (hb T) ih
    have e1 : K.mul (prodN K a (T + 1)) (Z (T + 1)) = K.mul (prodN K a T) (K.mul (a T) (Z (T + 1))) := by
      show K.mul (K.mul (a T) (prodN K a T)) (Z (T + 1)) = _
      lib_ring
    have e2 : K.mul (prodN K a T) (K.mul (b T) (Z T)) = K.mul (b T) (K.mul (prodN K a T) (Z T)) := by lib_ring
    have e3 : K.mul (b T) (K.mul (prodN K b T) (Z 0)) = K.mul (prodN K b (T + 1)) (Z 0) := by
      show _ = K.mul (K.mul (b T) (prodN K b T)) (Z 0)
      lib_ring
    rw [e1]
    rw [e2] at m1
    rw [e3] at m2
    exact le_trans' K O.toCone _ _ _ m1 m2

end Gen
end ZGron

#print axioms ZGron.shift
#print axioms ZGron.ratio_gronwall
