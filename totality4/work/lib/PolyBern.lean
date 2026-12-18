/-
  lib/PolyBern.lean — T46 shared library: Bernstein-basis positivity certificates on [0, 1] (and on affine images).
  The certificate is a list of scaled Bernstein coefficients b_k ≥ 0 with p = Σ_k b_k x^k (1 − x)^(n−k), the identity
  being checked coefficientwise over Q.
    bas, bas_nn        x^k (1 − x)^(n−k) as a coefficient list, nonnegative on [0, 1]
    sumB, sumB_nn      Σ_k b_k bas n (k0 + k); b ≥ 0  ⇒  nonnegative on [0, 1]
    eqL, eqL_ev        Boolean coefficientwise equality over Q  ⇒  equal evaluations
    bchkB, bern_sound  b ≥ 0 and sumB b n = p (checked)  ⇒  p ≥ 0 on [0, 1]
    bern_affine        the same for p(l + w t), t ∈ [0, 1], through compL of lib/PolyArith
    ex_bern            1 − 2x + 2x^2 ≥ 0 on [0, 1] with b = (1, 0, 1) (checked by rfl; the one-cell shift test fails)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyPert

namespace LibPolyBern
open DetChain YMChain LibORingBnd LibORingGeo LibRing LibPolyShift LibPolyArith

section
variable {R : Type} (K : DetChain.CRing R)

/-- x^k (1 − x)^(n−k). -/
def bas (n k : Nat) : List R := mulL K (powL K [K.zero, K.one] k) (powL K [K.one, K.neg K.one] (n - k))

/-- Σ_j b_j bas n (k + j). -/
def sumB (n : Nat) : List R → Nat → List R
  | [], _ => []
  | c :: cs, k => addL K (smulL K c (bas K n k)) (sumB n cs (k + 1))
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem bas_nn (h01 : O.le K.zero K.one) {x : R} (h0 : O.le K.zero x) (h1 : O.le x K.one) (n k : Nat) :
    O.le K.zero (ev K (bas K n k) x) := by
  show O.le K.zero (ev K (mulL K (powL K [K.zero, K.one] k) (powL K [K.one, K.neg K.one] (n - k))) x)
  rw [ev_mulL, ev_powL, ev_powL]
  have ex : ev K [K.zero, K.one] x = x := by show K.add K.zero (K.mul x (K.add K.one (K.mul x K.zero))) = x; lib_ring
  have ey : ev K [K.one, K.neg K.one] x = K.add K.one (K.neg x) := by
    show K.add K.one (K.mul x (K.add (K.neg K.one) (K.mul x K.zero))) = _; lib_ring
  rw [ex, ey]
  have hy : O.le K.zero (K.add K.one (K.neg x)) := le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h1 (O.le_refl (K.neg x)))
  exact O.mul_nonneg _ _ (pow_nn K O x h0 h01 k) (pow_nn K O _ hy h01 (n - k))

theorem sumB_nn (h01 : O.le K.zero K.one) {x : R} (h0 : O.le K.zero x) (h1 : O.le x K.one) (n : Nat) :
    ∀ b k, AllNN K O b → O.le K.zero (ev K (sumB K n b k) x)
  | [], _, _ => O.le_refl _
  | c :: cs, k, ⟨hc, hcs⟩ => by
    show O.le K.zero (ev K (addL K (smulL K c (bas K n k)) (sumB K n cs (k + 1))) x)
    rw [ev_addL, ev_smulL]
    exact le_congr K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (O.mul_nonneg _ _ hc (bas_nn K O h01 h0 h1 n k)) (sumB_nn h01 h0 h1 n cs (k + 1) hcs))
end

open LibRat LibRatORing LibLDLCheck LibPolyCells LibPolyArith

/-- coefficientwise equality (both differences nonnegative). -/
def eqL : List Q → List Q → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: p, b :: q => nnQ (ratR.add a (ratR.neg b)) && nnQ (ratR.add b (ratR.neg a)) && eqL p q

theorem eqL_ev (x : Q) : ∀ p q, eqL p q = true → ev ratR p x = ev ratR q x
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: p, b :: q, h => by
    have hab : a = b := ratO.le_antisymm _ _ (le_of_sub_nn ratR ratO (nnQ_sound _ (andr _ _ (andl _ _ h))))
      (le_of_sub_nn ratR ratO (nnQ_sound _ (andl _ _ (andl _ _ h))))
    show ratR.add a (ratR.mul x (ev ratR p x)) = ratR.add b (ratR.mul x (ev ratR q x))
    rw [hab, eqL_ev x p q (andr _ _ h)]

/-- the Bernstein certificate. -/
def bchkB (p b : List Q) (n : Nat) : Bool := allnn b && eqL (sumB ratR n b 0) p

/-- **Bernstein certificate on [0, 1].** -/
theorem bern_sound (p b : List Q) (n : Nat) (h : bchkB p b n = true) :
    ∀ x, ratO.le ratR.zero x → ratO.le x ratR.one → ratO.le ratR.zero (ev ratR p x) := fun x h0 h1 => by
  rw [← eqL_ev x _ _ (andr _ _ h)]
  exact sumB_nn ratR ratO LibQBnd.q01 h0 h1 n b 0 (allnn_sound b (andl _ _ h))

/-- **Affine version: p(l + w t) ≥ 0 for t ∈ [0, 1].** -/
theorem bern_affine (p b : List Q) (l w : Q) (n : Nat) (h : bchkB (compL ratR [l, w] p) b n = true) :
    ∀ t, ratO.le ratR.zero t → ratO.le t ratR.one → ratO.le ratR.zero (ev ratR p (ev ratR [l, w] t)) := fun t h0 h1 => by
  rw [← ev_compL]; exact bern_sound _ b n h t h0 h1

/-- **Example: 1 − 2x + 2x^2 ≥ 0 on [0, 1].** -/
theorem ex_bern : ∀ x, ratO.le ratR.zero x → ratO.le x ratR.one →
    ratO.le ratR.zero (ev ratR [ratR.one, mkQ (-2) 0, mkQ 2 0] x) :=
  bern_sound _ [ratR.one, ratR.zero, ratR.one] 2 rfl

end LibPolyBern

#print axioms LibPolyBern.bas_nn
#print axioms LibPolyBern.sumB_nn
#print axioms LibPolyBern.eqL_ev
#print axioms LibPolyBern.bern_sound
#print axioms LibPolyBern.bern_affine
#print axioms LibPolyBern.ex_bern
