/-
  ns/RiccatiDouble.lean — T37 (goal G859c2-s6g, piece (3) of the budget_l4h1 plan): discrete doubling time, over an
  ordered ring. If every step from a state ≤ 2λ grows by at most D ≥ 0 (for the enstrophy recursion
  Z_{t+1} ≤ Z_t + hC·Z_t³ take D = hC·(2λ)³, see cube_mono), Z_0 ≤ λ and m·D ≤ λ, then
    double_lin   Z_t ≤ λ + t·D  for t ≤ m
    double       Z_t ≤ λ + λ    for t ≤ m,
  i.e. a run starting below λ stays below 2λ for m ≈ λ/D = 1/(8hCλ²) steps.
  Lean 4 core plus ns/BudgetSup.
-/
import ns.BudgetSup

namespace RiccatiDouble
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem cast_mono (D : R) (hD : O.nn D) : ∀ t m : Nat, t ≤ m →
    Le K O.toCone (K.mul (castN K t) D) (K.mul (castN K m) D)
  | t, m, h => by
    induction h with
    | refl => exact le_refl' K O.toCone _
    | @step k _ ih =>
      refine le_trans' K O.toCone _ _ _ ih ⟨D, hD, ?_⟩
      show _ = K.mul (K.add K.one (castN K k)) D
      lib_ring

theorem double_lin (lam D : R) (Z : Nat → R) (m : Nat) (hD : O.nn D)
    (hstep : ∀ t, Le K O.toCone (Z t) (K.add lam lam) → Le K O.toCone (Z (t + 1)) (K.add (Z t) D))
    (h0 : Le K O.toCone (Z 0) lam) (hm : Le K O.toCone (K.mul (castN K m) D) lam) :
    ∀ t, t ≤ m → Le K O.toCone (Z t) (K.add lam (K.mul (castN K t) D))
  | 0, _ => le_trans' K O.toCone _ _ _ h0 ⟨K.zero, O.nn_zero, by show K.add lam K.zero = K.add lam (K.mul K.zero D); lib_ring⟩
  | t + 1, ht => by
    have ih := double_lin lam D Z m hD hstep h0 hm t (Nat.le_of_succ_le ht)
    have b : Le K O.toCone (Z t) (K.add lam lam) :=
      le_trans' K O.toCone _ _ _ ih (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone lam)
        (le_trans' K O.toCone _ _ _ (cast_mono K O D hD t m (Nat.le_of_succ_le ht)) hm))
    refine le_trans' K O.toCone _ _ _ (hstep t b) ?_
    refine le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ ih (le_refl' K O.toCone D)) ⟨K.zero, O.nn_zero, ?_⟩
    show _ = K.add lam (K.mul (K.add K.one (castN K t)) D)
    generalize castN K t = c
    lib_ring

/-- **Doubling time**: Z_0 ≤ λ, m·D ≤ λ ⇒ Z_t ≤ 2λ for t ≤ m. -/
theorem double (lam D : R) (Z : Nat → R) (m : Nat) (hD : O.nn D)
    (hstep : ∀ t, Le K O.toCone (Z t) (K.add lam lam) → Le K O.toCone (Z (t + 1)) (K.add (Z t) D))
    (h0 : Le K O.toCone (Z 0) lam) (hm : Le K O.toCone (K.mul (castN K m) D) lam) (t : Nat) (ht : t ≤ m) :
    Le K O.toCone (Z t) (K.add lam lam) :=
  le_trans' K O.toCone _ _ _ (double_lin K O lam D Z m hD hstep h0 hm t ht)
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone lam)
      (le_trans' K O.toCone _ _ _ (cast_mono K O D hD t m ht) hm))

/-- z ≤ w, z ≥ 0 ⇒ c·z³ ≤ c·w³ for c ≥ 0 (to supply D = hC·(2λ)³). -/
theorem cube_mono (c z w : R) (hc : O.nn c) (hz : O.nn z) (h : Le K O.toCone z w) :
    Le K O.toCone (K.mul c (K.mul z (K.mul z z))) (K.mul c (K.mul w (K.mul w w))) := by
  have three : O.nn (K.add (K.add K.one K.one) K.one) :=
    O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
  obtain ⟨d, hd, E⟩ := h
  refine ⟨K.mul c (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul z z) d))
      (K.mul (K.add (K.add K.one K.one) K.one) (K.mul z (K.mul d d)))) (K.mul d (K.mul d d))),
    O.nn_mul _ _ hc (O.nn_add _ _ (O.nn_add _ _ (O.nn_mul _ _ three (O.nn_mul _ _ (O.nn_sq z) hd))
      (O.nn_mul _ _ three (O.nn_mul _ _ hz (O.nn_sq d)))) (O.nn_mul _ _ hd (O.nn_sq d))), ?_⟩
  rw [← E]
  lib_ring

end Gen
end RiccatiDouble

#print axioms RiccatiDouble.cast_mono
#print axioms RiccatiDouble.double_lin
#print axioms RiccatiDouble.double
#print axioms RiccatiDouble.cube_mono
