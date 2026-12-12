/-
  ns/EnstLocal.lean — T37 cycle 995 (goal G648, piece c): the large-data local-in-time enstrophy bound, abstract form,
  over an ordered ring without zero divisors. Sequences Z_t, A_t ≥ 0, constants ν > 0, h, c₁, c₂ ≥ 0, a level Zb ≥ 0:
    step     νZ_{t+1} + hν²A_{t+1} ≤ νZ_t + h(c₁ Z_t Z_t + c₂ A_t Z_t)     (EnstStep + ForceTwoScale)
    choice   c₂ Zb ≤ ν²                                                   (cutoff R, T chosen from Zb)
    budget   Q_0 + n·h·c₁·Zb² ≤ ν Zb,          Q_t = νZ_t + hν²A_t
  ⇒ for every t ≤ n:  Q_t ≤ Q_0 + t·h·c₁·Zb²  and  Z_t ≤ Zb.
  No smallness of the data: with Zb = 2Q_0/ν the number of steps n·h ~ ν²/(c₁ Q_0) is a time depending only on Q_0
  (and on R through c₁), not on the truncation.

  Lean 4 core plus ns/EnstGlobal (Q, le_of_mul_le), ns/RatModel (cast_mono), ns/ForceSob (le_mul_right').
-/
import ns.EnstGlobal
import ns.RatModel
import ns.ForceSob

namespace EnstLocal
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sq_mono (x y : R) (hx : O.nn x) (hy : O.nn y) (h : Le K O.toCone x y) :
    Le K O.toCone (K.mul x x) (K.mul y y) := by
  have a := le_mul_nn K O.toCone x _ _ hx h
  have b := le_mul_nn K O.toCone y _ _ hy h
  rw [K.mul_comm y x] at b
  exact le_trans' K O.toCone _ _ _ a b

theorem local_bound (ν h c1 c2 Zb : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h)
    (hc1 : O.nn c1) (hc2 : O.nn c2) (hZb : O.nn Zb) (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul c1 (K.mul (Z t) (Z t))) (K.mul c2 (K.mul (A t) (Z t)))))))
    (choice : Le K O.toCone (K.mul c2 Zb) (K.mul ν ν)) (n : Nat)
    (budget : Le K O.toCone (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h (K.mul c1 (K.mul Zb Zb))))) (K.mul ν Zb)) :
    ∀ t, t ≤ n → Le K O.toCone (Q K ν h Z A t) (K.add (Q K ν h Z A 0) (K.mul (castN K t) (K.mul h (K.mul c1 (K.mul Zb Zb)))))
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add (Q K ν h Z A 0) K.zero = K.add (Q K ν h Z A 0) (K.mul K.zero _); lib_ring⟩
  | t + 1, ht => by
    have ih := local_bound ν h c1 c2 Zb Z A hν hν0 hh hc1 hc2 hZb hZ hA step choice n budget t (Nat.le_of_succ_le ht)
    have hD : O.nn (K.mul h (K.mul c1 (K.mul Zb Zb))) := O.nn_mul _ _ hh (O.nn_mul _ _ hc1 (O.nn_sq Zb))
    -- Q_t ≤ Q_0 + nD ≤ νZb, so Z_t ≤ Zb
    have tn : Le K O.toCone (K.mul (castN K t) (K.mul h (K.mul c1 (K.mul Zb Zb))))
        (K.mul (castN K n) (K.mul h (K.mul c1 (K.mul Zb Zb)))) :=
      ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone t n (Nat.le_of_succ_le ht)) hD
    have q1 := le_trans' K O.toCone _ _ _ ih (le_trans' K O.toCone _ _ _
      (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) tn) budget)
    have hz : Le K O.toCone (K.mul ν (Z t)) (Q K ν h Z A t) :=
      ⟨K.mul (K.mul h (K.mul ν ν)) (A t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t), rfl⟩
    have zt : Le K O.toCone (Z t) Zb := le_of_mul_le K O ν _ _ hν hν0 (le_trans' K O.toCone _ _ _ hz q1)
    -- c₁Z_t² ≤ c₁Zb²,  c₂A_tZ_t ≤ ν²A_t
    have s1 := le_mul_nn K O.toCone c1 _ _ hc1 (sq_mono K O _ _ (hZ t) hZb zt)
    have c2z := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone c2 _ _ hc2 zt) choice
    have s2 := le_mul_nn K O.toCone (A t) _ _ (hA t) c2z
    have e2 : K.mul (A t) (K.mul c2 (Z t)) = K.mul c2 (K.mul (A t) (Z t)) := by lib_ring
    rw [e2] at s2
    have s3 := le_mul_nn K O.toCone h _ _ hh (le_add' K O.toCone _ _ _ _ s1 s2)
    have s4 := le_trans' K O.toCone _ _ _ (step t) (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z t))) s3)
    -- νZ_t + h(c₁Zb² + A_tν²) = Q_t + D ≤ Q_0 + tD + D
    have e4 : K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul c1 (K.mul Zb Zb)) (K.mul (A t) (K.mul ν ν))))
        = K.add (Q K ν h Z A t) (K.mul h (K.mul c1 (K.mul Zb Zb))) := by
      show _ = K.add (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t))) _
      lib_ring
    rw [e4] at s4
    have s5 := le_trans' K O.toCone _ _ _ s4 (le_add' K O.toCone _ _ _ _ ih (le_refl' K O.toCone (K.mul h (K.mul c1 (K.mul Zb Zb)))))
    refine le_trans' K O.toCone _ _ _ s5 ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.add (Q K ν h Z A 0) (K.mul (castN K t) (K.mul h (K.mul c1 (K.mul Zb Zb)))))
      (K.mul h (K.mul c1 (K.mul Zb Zb)))) K.zero
      = K.add (Q K ν h Z A 0) (K.mul (K.add K.one (castN K t)) (K.mul h (K.mul c1 (K.mul Zb Zb))))
    lib_ring

end Gen

end EnstLocal

#print axioms EnstLocal.sq_mono
#print axioms EnstLocal.local_bound
