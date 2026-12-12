/-
  ns/ZRate.lean — T37 map step 2½D-H1 (piece -4h): summing the rate. Over an ordered ring:
    cancel_pos  ν ≥ 0, ν ≠ 0, ν·x ≥ 0 ⇒ x ≥ 0
    sum_eq      the two step sums of ZWeier and PlanarBudget agree
    rate_sum    ν·Σ_{t<T} h c (Z_t + j A_t) = c·ν·Σ h Z_t + c j·Σ hν A_t      (exact)
    zsum_le     Z_t ≤ Zb ⇒ Σ_{t<T} h Z_t ≤ T·h·Zb
    le_cancel   ν > 0, ν·S ≤ ν·B ⇒ S ≤ B
  With Σ hν A_t ≤ Z₀ (PlanarBudget) these give ν·Σ h c (Z_t + j A_t) ≤ c ν T h Zb + c j Z₀, and cancel_pos turns
  a bound ν·(ν − S) ≥ 0 into the budget hypothesis of ZWeier.z_h1_budget (next piece).
  Lean 4 core plus ns/ZWeier, ns/PlanarBudget. Proofs by hand.
-/
import ns.ZWeier
import ns.PlanarBudget

namespace ZRate
open DetChain NSChain LibRing DyadicSmallGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem cancel_pos (ν x : R) (hne : ν ≠ K.zero) (hν : O.nn ν) (h : O.nn (K.mul ν x)) : O.nn x := by
  cases O.total K.zero x with
  | inl hl =>
    cases hl with
    | intro d hd =>
      have e : x = d := hd.2.symm.trans (K.zero_add d)
      rw [e]; exact hd.1
  | inr hr =>
    cases hr with
    | intro d hd =>
      have s : K.add (K.mul ν x) (K.mul ν d) = K.zero := by
        rw [← K.distrib, hd.2]
        show K.mul ν K.zero = K.zero
        lib_ring
      have z := nn_sum_zero K O _ _ h (O.nn_mul _ _ hν hd.1) s
      cases O.noZD _ _ z with
      | inl h0 => exact (hne h0).elim
      | inr h0 => rw [h0]; exact O.nn_zero

theorem sum_eq (f : Nat → R) : ∀ n, ZWeier.sumN K f n = PlanarBudget.sumN K f n
  | 0 => rfl
  | n + 1 => congrArg (K.add (f n)) (sum_eq f n)

/-- **The rate sum, exactly.** -/
theorem rate_sum (h ν c j : R) (Z A : Nat → R) : ∀ T,
    K.mul ν (ZWeier.sumN K (fun t => K.mul (K.mul h c) (K.add (Z t) (K.mul j (A t)))) T)
      = K.add (K.mul c (K.mul ν (ZWeier.sumN K (fun t => K.mul h (Z t)) T)))
          (K.mul (K.mul c j) (ZWeier.sumN K (fun t => K.mul (K.mul h ν) (A t)) T))
  | 0 => by
    show K.mul ν K.zero = K.add (K.mul c (K.mul ν K.zero)) (K.mul (K.mul c j) K.zero)
    lib_ring
  | T + 1 => by
    show K.mul ν (K.add (K.mul (K.mul h c) (K.add (Z T) (K.mul j (A T))))
        (ZWeier.sumN K (fun t => K.mul (K.mul h c) (K.add (Z t) (K.mul j (A t)))) T))
      = K.add (K.mul c (K.mul ν (K.add (K.mul h (Z T)) (ZWeier.sumN K (fun t => K.mul h (Z t)) T))))
          (K.mul (K.mul c j) (K.add (K.mul (K.mul h ν) (A T)) (ZWeier.sumN K (fun t => K.mul (K.mul h ν) (A t)) T)))
    have ih := rate_sum h ν c j Z A T
    revert ih
    generalize ZWeier.sumN K (fun t => K.mul (K.mul h c) (K.add (Z t) (K.mul j (A t)))) T = S
    generalize ZWeier.sumN K (fun t => K.mul h (Z t)) T = SZ
    generalize ZWeier.sumN K (fun t => K.mul (K.mul h ν) (A t)) T = SA
    generalize Z T = z
    generalize A T = a
    intro ih
    have e : K.mul ν (K.add (K.mul (K.mul h c) (K.add z (K.mul j a))) S)
        = K.add (K.mul (K.mul h c) (K.mul ν (K.add z (K.mul j a)))) (K.mul ν S) := by lib_ring
    rw [e, ih]
    lib_ring

/-- Σ_{t<T} h Z_t ≤ T·h·Zb when every Z_t ≤ Zb (h ≥ 0). -/
theorem zsum_le (h Zb : R) (Z : Nat → R) (hh : O.nn h) (hZ : ∀ t, Le K O.toCone (Z t) Zb) : ∀ T,
    Le K O.toCone (ZWeier.sumN K (fun t => K.mul h (Z t)) T) (K.mul (castN K T) (K.mul h Zb))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul K.zero (K.mul h Zb); lib_ring⟩
  | T + 1 => by
    have ih := zsum_le h Zb Z hh hZ T
    have s := ZWeier.le_mul_left' K O h (hZ T) hh
    cases ih with
    | intro d1 h1 =>
      cases s with
      | intro d2 h2 =>
        refine ⟨K.add d2 d1, O.nn_add _ _ h2.1 h1.1, ?_⟩
        show K.add (K.add (K.mul h (Z T)) (ZWeier.sumN K (fun t => K.mul h (Z t)) T)) (K.add d2 d1)
          = K.mul (castN K (T + 1)) (K.mul h Zb)
        have ec : castN K (T + 1) = K.add K.one (castN K T) := rfl
        rw [ec]
        revert h1 h2
        generalize ZWeier.sumN K (fun t => K.mul h (Z t)) T = S
        generalize K.mul h (Z T) = hz
        intro h1 h2
        have e : K.add (K.add hz S) (K.add d2 d1) = K.add (K.add hz d2) (K.add S d1) := by lib_ring
        rw [e, h1.2, h2.2]
        lib_ring

/-- ν > 0 and ν·S ≤ ν·B ⇒ S ≤ B (as nn (B − S)). -/
theorem le_cancel (ν S B : R) (hne : ν ≠ K.zero) (hν : O.nn ν) (h : Le K O.toCone (K.mul ν S) (K.mul ν B)) :
    O.nn (K.add B (K.neg S)) := by
  apply cancel_pos K O ν _ hne hν
  cases h with
  | intro d hd =>
    have ed : d = K.add (K.mul ν B) (K.neg (K.mul ν S)) := by
      rw [← hd.2]
      lib_ring
    have e : K.mul ν (K.add B (K.neg S)) = d := by
      rw [ed]
      lib_ring
    rw [e]; exact hd.1

end Gen
end ZRate

#print axioms ZRate.cancel_pos
#print axioms ZRate.sum_eq
#print axioms ZRate.rate_sum
#print axioms ZRate.zsum_le
#print axioms ZRate.le_cancel
