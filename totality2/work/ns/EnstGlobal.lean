/-
  ns/EnstGlobal.lean — T37 cycle 977 (goal G638, piece d): the small-data invariant of the enstrophy step, over an
  ordered ring without zero divisors (ℚ included). Sequences Z_t, A_t ≥ 0, constants ν > 0, h ≥ 0, c ≥ 0 with
    νZ_{t+1} + hν²A_{t+1} ≤ νZ_t + h·c·A_t·Z_t           (EnstStep.enst_step with Σ|N|² ≤ c·A·Z, c = 135ι²)
  and Q_t = νZ_t + hν²A_t. If c·Q_0 ≤ ν³ then for every t
    q_le     Q_t ≤ Q_0,      z_small   c·Z_t ≤ ν²,
  i.e. the enstrophy of the Galerkin scheme stays below Q_0/ν for all time, with constants independent of the
  truncation (global small-data bound in 3D).

  Lean 4 core plus ns/DyadicSmallGlobal (OrdR), ns/DyadicLarge (le_mul_nn), lib/RingTac.
-/
import ns.DyadicSmallGlobal
import ns.DyadicLarge
import lib.RingTac

namespace EnstGlobal
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- cancel a positive factor: ν x ≤ ν y, ν ≥ 0, ν ≠ 0 ⇒ x ≤ y -/
theorem le_of_mul_le (ν x y : R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (h : Le K O.toCone (K.mul ν x) (K.mul ν y)) :
    Le K O.toCone x y := by
  cases O.total x y with
  | inl hxy => exact hxy
  | inr hyx =>
    have h2 := le_mul_nn K O.toCone ν y x hν hyx
    have e := O.antisym _ _ h h2
    have z : K.mul ν (K.add x (K.neg y)) = K.zero := by
      have : K.mul ν (K.add x (K.neg y)) = K.add (K.mul ν x) (K.neg (K.mul ν y)) := by lib_ring
      rw [this, e]; lib_ring
    cases O.noZD _ _ z with
    | inl h0 => exact absurd h0 hν0
    | inr h0 =>
      have : x = y := by
        calc x = K.add (K.add x (K.neg y)) y := by lib_ring
          _ = y := by rw [h0]; lib_ring
      rw [this]; exact le_refl' K O.toCone y

def Q (ν h : R) (Z A : Nat → R) (t : Nat) : R := K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t))

theorem q_le (ν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (small : Le K O.toCone (K.mul c (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν))) :
    ∀ t, Le K O.toCone (Q K ν h Z A t) (Q K ν h Z A 0)
  | 0 => le_refl' K O.toCone _
  | t + 1 => by
    have ih := q_le ν h c Z A hν hν0 hh hc hZ hA step small t
    -- νZ_t ≤ Q_t ≤ Q_0, so ν(cZ_t) ≤ cQ_0 ≤ ν·ν², hence cZ_t ≤ ν²
    have hq : Le K O.toCone (K.mul ν (Z t)) (Q K ν h Z A t) :=
      ⟨K.mul (K.mul h (K.mul ν ν)) (A t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t), rfl⟩
    have h1 := le_trans' K O.toCone _ _ _ hq ih
    have h2 := le_mul_nn K O.toCone c _ _ hc h1
    have h3 := le_trans' K O.toCone _ _ _ h2 small
    have e3 : K.mul c (K.mul ν (Z t)) = K.mul ν (K.mul c (Z t)) := by lib_ring
    rw [e3] at h3
    have hcz := le_of_mul_le K O ν _ _ hν hν0 h3
    -- h c A Z ≤ h ν² A
    have h4 := le_mul_nn K O.toCone (K.mul h (A t)) _ _ (O.nn_mul _ _ hh (hA t)) hcz
    have e4 : K.mul (K.mul h (A t)) (K.mul c (Z t)) = K.mul (K.mul h c) (K.mul (A t) (Z t)) := by lib_ring
    have e5 : K.mul (K.mul h (A t)) (K.mul ν ν) = K.mul (K.mul h (K.mul ν ν)) (A t) := by lib_ring
    rw [e4, e5] at h4
    have h5 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z t))) h4
    exact le_trans' K O.toCone _ _ _ (step t) (le_trans' K O.toCone _ _ _ h5 ih)

theorem z_small (ν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (small : Le K O.toCone (K.mul c (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν))) (t : Nat) :
    Le K O.toCone (K.mul c (Z t)) (K.mul ν ν) := by
  have ih := q_le K O ν h c Z A hν hν0 hh hc hZ hA step small t
  have hq : Le K O.toCone (K.mul ν (Z t)) (Q K ν h Z A t) :=
    ⟨K.mul (K.mul h (K.mul ν ν)) (A t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t), rfl⟩
  have h3 := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone c _ _ hc (le_trans' K O.toCone _ _ _ hq ih)) small
  have e3 : K.mul c (K.mul ν (Z t)) = K.mul ν (K.mul c (Z t)) := by lib_ring
  rw [e3] at h3
  exact le_of_mul_le K O ν _ _ hν hν0 h3

end Gen

end EnstGlobal

#print axioms EnstGlobal.le_of_mul_le
#print axioms EnstGlobal.q_le
#print axioms EnstGlobal.z_small
