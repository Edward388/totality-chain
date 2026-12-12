/-
  ns/RiccatiH.lean — T37 cycle 795 (goal G506): a discrete Riccati horizon over any ordered ring (ℚ included):
    0 ≤ e_t,  e_{t+1} ≤ e_t + K·e_t²,  K ≥ 0,  4·T·K·e_0 ≤ 1   ⇒   e_t ≤ e_0 + 4tK e_0² ≤ 2 e_0   for t ≤ T.
  For the semi-implicit scheme (SemiBound: E' ≤ E + h²C E² after bounding N² by the energy) this gives
  E_t ≤ 2E_0 on horizons t·h ≤ 1/(4hC E_0) — growing like 1/h as h → 0.

  Lean 4 core plus ns/DyNBound (mul_le_mul'), ns/RatModel (castN lemmas), ns/DyadicLarge, lib/RingTac.
    sq_le         0 ≤ x ≤ y ⇒ x² ≤ y²
    ric_step      the invariant e_t ≤ e_0 + 4tK e_0²
    ric_horizon   e_t ≤ 2e_0 for t ≤ T
-/
import ns.DyNBound
import ns.RatModel

namespace RiccatiH
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge DyNBound RatModel

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

theorem sq_le (x y : R) (hx : O.nn x) (h : Le K O.toCone x y) : Le K O.toCone (K.mul x x) (K.mul y y) := by
  have hy : O.nn y := by cases h with | intro d hd => rw [← hd.2]; exact O.nn_add _ _ hx hd.1
  exact mul_le_mul' K O.toCone x y x y hx hy h h

theorem ric_step (e : Nat → R) (Kc : R) (T : Nat) (hK : O.nn Kc) (he : ∀ t, O.nn (e t))
    (rec : ∀ t, Le K O.toCone (e (t + 1)) (K.add (e t) (K.mul Kc (K.mul (e t) (e t)))))
    (small : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul Kc (e 0))) K.one) :
    ∀ t, t ≤ T → Le K O.toCone (e t) (K.add (e 0) (K.mul (castN K (4 * t)) (K.mul Kc (K.mul (e 0) (e 0))))) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨_, O.nn_mul _ _ (nn_cast K O.toCone 0) (O.nn_mul _ _ hK (O.nn_sq _)), rfl⟩
  | succ t ih =>
    intro ht
    have ih' := ih (Nat.le_of_succ_le ht)
    -- e_t ≤ 2 e_0
    have q : Le K O.toCone (K.mul (castN K (4 * t)) (K.mul Kc (K.mul (e 0) (e 0)))) (e 0) := by
      have c1 : Le K O.toCone (castN K (4 * t)) (castN K (4 * T)) := cast_mono K O.toCone _ _ (Nat.mul_le_mul_left 4 (Nat.le_of_succ_le ht))
      have c2 := le_mul_rg' (castN K (4 * t)) (castN K (4 * T)) (K.mul Kc (e 0)) (O.nn_mul _ _ hK (he 0)) c1
      have c3 := le_trans' K O.toCone _ _ _ c2 small
      have c4 := le_mul_rg' _ _ (e 0) (he 0) c3
      rw [show K.mul (K.mul (castN K (4 * t)) (K.mul Kc (e 0))) (e 0)
          = K.mul (castN K (4 * t)) (K.mul Kc (K.mul (e 0) (e 0))) by lib_ring,
        show K.mul K.one (e 0) = e 0 by lib_ring] at c4
      exact c4
    have two : Le K O.toCone (e t) (K.add (e 0) (e 0)) :=
      le_trans' K O.toCone _ _ _ ih' (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) q)
    have sq := sq_le K O _ _ (he t) two
    have r := rec t
    have s1 := le_add' K O.toCone _ _ _ _ ih' (le_mul_nn K O.toCone Kc _ _ hK sq)
    apply le_trans' K O.toCone _ _ _ r
    apply le_trans' K O.toCone _ _ _ s1
    refine ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.add (e 0) (K.mul (castN K (4 * t)) (K.mul Kc (K.mul (e 0) (e 0)))))
        (K.mul Kc (K.mul (K.add (e 0) (e 0)) (K.add (e 0) (e 0))))) K.zero
      = K.add (e 0) (K.mul (castN K (4 * t + 4)) (K.mul Kc (K.mul (e 0) (e 0))))
    rw [cast_add K (4 * t) 4]
    show _ = K.add (e 0) (K.mul (K.add (castN K (4 * t)) (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))
      (K.mul Kc (K.mul (e 0) (e 0))))
    lib_ring
where
  le_mul_rg' (x y c : R) (hc : O.nn c) (h : Le K O.toCone x y) : Le K O.toCone (K.mul x c) (K.mul y c) := by
    cases h with
    | intro d hd => exact ⟨K.mul d c, O.nn_mul _ _ hd.1 hc, by rw [← hd.2]; lib_ring⟩

theorem ric_horizon (e : Nat → R) (Kc : R) (T : Nat) (hK : O.nn Kc) (he : ∀ t, O.nn (e t))
    (rec : ∀ t, Le K O.toCone (e (t + 1)) (K.add (e t) (K.mul Kc (K.mul (e t) (e t)))))
    (small : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul Kc (e 0))) K.one) :
    ∀ t, t ≤ T → Le K O.toCone (e t) (K.add (e 0) (e 0)) := by
  intro t ht
  have st := ric_step K O e Kc T hK he rec small t ht
  have c1 : Le K O.toCone (castN K (4 * t)) (castN K (4 * T)) := cast_mono K O.toCone _ _ (Nat.mul_le_mul_left 4 ht)
  have c2 := ric_step.le_mul_rg' K O (castN K (4 * t)) (castN K (4 * T)) (K.mul Kc (e 0)) (O.nn_mul _ _ hK (he 0)) c1
  have c3 := le_trans' K O.toCone _ _ _ c2 small
  have c4 := ric_step.le_mul_rg' K O _ _ (e 0) (he 0) c3
  rw [show K.mul (K.mul (castN K (4 * t)) (K.mul Kc (e 0))) (e 0)
      = K.mul (castN K (4 * t)) (K.mul Kc (K.mul (e 0) (e 0))) by lib_ring,
    show K.mul K.one (e 0) = e 0 by lib_ring] at c4
  exact le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) c4)

end Gen

end RiccatiH

#print axioms RiccatiH.sq_le
#print axioms RiccatiH.ric_step
#print axioms RiccatiH.ric_horizon
