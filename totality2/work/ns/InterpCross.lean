/-
  ns/InterpCross.lean — T37 cycle 1722 (goal G850b): the piecewise-linear time interpolation of the scheme across
  steps. With u(k + θ) = a_k + θ(a_{k+1} − a_k), θ + e = 1 (θ, e ≥ 0), and for a later step
  u(k + j + θ') = b_0 + θ'(b_1 − b_0): if |a_1 − a_0|² ≤ G, |b_1 − b_0|² ≤ G and |b_0 − a_1|² ≤ M then
      |u(k + j + θ') − u(k + θ)|² ≤ 3(eG + M + θ'G).
  With M = (j − 1)G (GlobalHolder) the right side is 3|s' − s|G: the interpolants are uniformly Hölder-1/2 in
  continuous time. Over any cone; Lean 4 core, hand proofs, no axioms.
-/
import ns.InterpStep

namespace InterpCross
open DetChain NSChain LibRing InterpStep

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

def three : R := K.add K.one (K.add K.one K.one)

theorem nn_one : P.nn K.one := by
  have h := P.nn_sq K.one
  rw [K.one_mul] at h
  exact h

theorem nn_three : P.nn (three K) :=
  P.nn_add _ _ (nn_one K P) (P.nn_add _ _ (nn_one K P) (nn_one K P))

theorem le_add2' {x X y Y : R} (h1 : Le K P x X) (h2 : Le K P y Y) : Le K P (K.add x y) (K.add X Y) := by
  cases h1 with
  | intro d1 h1 =>
    cases h2 with
    | intro d2 h2 =>
      refine ⟨K.add d1 d2, P.nn_add _ _ h1.1 h2.1, ?_⟩
      rw [← h1.2, ← h2.2]
      lib_ring

theorem le_mul_l {x X : R} (c : R) (hc : P.nn c) (h : Le K P x X) : Le K P (K.mul c x) (K.mul c X) := by
  cases h with
  | intro d hd =>
    refine ⟨K.mul c d, P.nn_mul _ _ hc hd.1, ?_⟩
    rw [← hd.2]
    lib_ring

/-- (x + y + z)² ≤ 3(x² + y² + z²). -/
theorem three_sq (x y z : R) :
    Le K P (K.mul (K.add x (K.add y z)) (K.add x (K.add y z)))
      (K.mul (three K) (K.add (K.mul x x) (K.add (K.mul y y) (K.mul z z)))) := by
  refine ⟨K.add (K.mul (sub K x y) (sub K x y)) (K.add (K.mul (sub K y z) (sub K y z)) (K.mul (sub K x z) (sub K x z))),
    P.nn_add _ _ (P.nn_sq _) (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)), ?_⟩
  unfold three
  lib_ring

/-- **Across steps.** -/
theorem cross_step (a0 a1 b0 b1 θ e θ' e' G M : R)
    (hθ : P.nn θ) (he : P.nn e) (hθe : K.add θ e = K.one)
    (hθ' : P.nn θ') (he' : P.nn e') (hθe' : K.add θ' e' = K.one)
    (ha : Le K P (K.mul (sub K a1 a0) (sub K a1 a0)) G) (hb : Le K P (K.mul (sub K b1 b0) (sub K b1 b0)) G)
    (hm : Le K P (K.mul (sub K b0 a1) (sub K b0 a1)) M) :
    Le K P (K.mul (sub K (K.add b0 (K.mul θ' (sub K b1 b0))) (K.add a0 (K.mul θ (sub K a1 a0))))
                  (sub K (K.add b0 (K.mul θ' (sub K b1 b0))) (K.add a0 (K.mul θ (sub K a1 a0)))))
      (K.mul (three K) (K.add (K.mul e G) (K.add M (K.mul θ' G)))) := by
  have hθv : θ = sub K K.one e := by rw [← hθe]; lib_ring
  have e1 : sub K (K.add b0 (K.mul θ' (sub K b1 b0))) (K.add a0 (K.mul θ (sub K a1 a0)))
      = K.add (K.mul e (sub K a1 a0)) (K.add (sub K b0 a1) (K.mul θ' (sub K b1 b0))) := by
    rw [hθv]; lib_ring
  rw [e1]
  have he1 : Le K P e K.one := ⟨θ, hθ, by rw [← hθe]; lib_ring⟩
  have hθ1 : Le K P θ' K.one := ⟨e', he', hθe'⟩
  have hx := interp_step K P e (sub K a1 a0) G he he1 ha
  have hz := interp_step K P θ' (sub K b1 b0) G hθ' hθ1 hb
  have hs := le_add2' K P hx (le_add2' K P hm hz)
  exact le_trans' K P _ _ _ (three_sq K P _ _ _) (le_mul_l K P (three K) (nn_three K P) hs)

end Gen
end InterpCross

#print axioms InterpCross.nn_three
#print axioms InterpCross.le_add2'
#print axioms InterpCross.le_mul_l
#print axioms InterpCross.three_sq
#print axioms InterpCross.cross_step
