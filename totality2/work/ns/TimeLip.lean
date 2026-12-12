/-
  ns/TimeLip.lean — T37 cycle 1075 (goal G656, equicontinuity): one implicit-viscosity step moves the solution by at most
    time_lip   Σ_r |a'_r − a_r|² ≤ 2h²·(Σ_r |N_r|² + ν²·Σ_r w_r²|a_r|²)
  over any commutative ring with a nonnegative cone (h, ν, w ≥ 0): from (1 + x)(a' − a) = hN − x a with x = hνw ≥ 0,
  |a' − a| ≤ |hN − x a| ((1+x)² ≥ 1) and |hN − xa|² ≤ 2h²|N|² + 2x²|a|². With ForceUniform (Σ|N|² ≤ 135ι²·A·Z) and the
  local bounds this is a truncation-uniform time-Lipschitz (equicontinuity) estimate in L², an ingredient for the h → 0
  compactness.

  Lean 4 core plus ns/EnstDiff (sub3; EnstStep: StepC, Step), ns/ForceBound (lsum_le), lib/RingTac.
-/
import ns.EnstDiff

namespace TimeLip
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ForceBound EnstStep

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem comp_lip (h ν w a' a n : R) (hh : P.nn h) (hν : P.nn ν) (hw : P.nn w) (hs : StepC K h ν w a' a n) :
    Le K P (K.mul (K.add a' (K.neg a)) (K.add a' (K.neg a)))
      (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (K.mul n n)))
        (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.mul h ν) w) (K.mul (K.mul h ν) w)) (K.mul a a)))) := by
  have hx : P.nn (K.mul (K.mul h ν) w) := P.nn_mul _ _ (P.nn_mul _ _ hh hν) hw
  unfold StepC at hs
  generalize hxd : K.mul (K.mul h ν) w = x at hs hx
  -- y = a' − a satisfies (1 + x) y = hN − x a
  generalize hy : K.add a' (K.neg a) = y
  have hy2 : K.mul (K.add K.one x) y = K.add (K.mul h n) (K.neg (K.mul x a)) := by
    rw [← hy]
    calc _ = K.add (K.mul (K.add K.one x) a') (K.neg (K.mul (K.add K.one x) a)) := by lib_ring
      _ = _ := by rw [hs]; lib_ring
  generalize hz : K.add (K.mul h n) (K.neg (K.mul x a)) = z at hy2
  -- y² ≤ z² = y²(1+x)²;  z² ≤ 2h²n² + 2x²a²
  refine ⟨K.add (K.mul (K.mul y y) (K.add (K.add x x) (K.mul x x)))
      (K.mul (K.add (K.mul h n) (K.mul x a)) (K.add (K.mul h n) (K.mul x a))),
    P.nn_add _ _ (P.nn_mul _ _ (P.nn_sq _) (P.nn_add _ _ (P.nn_add _ _ hx hx) (P.nn_sq _))) (P.nn_sq _), ?_⟩
  have hzz : K.mul z z = K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.mul y y) := by
    rw [← hy2]; lib_ring
  have zdef : z = K.add (K.mul h n) (K.neg (K.mul x a)) := hz.symm
  calc K.add (K.mul y y) (K.add (K.mul (K.mul y y) (K.add (K.add x x) (K.mul x x)))
        (K.mul (K.add (K.mul h n) (K.mul x a)) (K.add (K.mul h n) (K.mul x a))))
      = K.add (K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.mul y y))
          (K.mul (K.add (K.mul h n) (K.mul x a)) (K.add (K.mul h n) (K.mul x a))) := by lib_ring
    _ = K.add (K.mul z z) (K.mul (K.add (K.mul h n) (K.mul x a)) (K.add (K.mul h n) (K.mul x a))) := by rw [hzz]
    _ = _ := by rw [zdef]; lib_ring

theorem mode_lip (h ν w : R) (hh : P.nn h) (hν : P.nn ν) (hw : P.nn w) (a' a N : V3 R) (hs : Step K h ν w a' a N) :
    Le K P (dot3 K (EnstDiff.sub3 K a' a) (EnstDiff.sub3 K a' a))
      (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (dot3 K N N)))
        (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.mul h ν) w) (K.mul (K.mul h ν) w)) (dot3 K a a)))) := by
  have cx := comp_lip K P h ν w a'.x a.x N.x hh hν hw hs.1
  have cy := comp_lip K P h ν w a'.y a.y N.y hh hν hw hs.2.1
  have cz := comp_lip K P h ν w a'.z a.z N.z hh hν hw hs.2.2
  have s := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ cx cy) cz
  refine le_trans' K P _ _ _ s ⟨K.zero, P.nn_zero, ?_⟩
  show K.add (K.add (K.add _ _) _) K.zero
    = K.add (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (K.add (K.add (K.mul N.x N.x) (K.mul N.y N.y)) (K.mul N.z N.z))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.mul h ν) w) (K.mul (K.mul h ν) w))
        (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z))))
  lib_ring

/-- Σ_r |a'_r − a_r|² ≤ 2h²Σ|N_r|² + 2h²ν²Σ w_r²|a_r|² -/
theorem time_lip (l : List I) (h ν : R) (hh : P.nn h) (hν : P.nn ν) (w : I → R) (hw : ∀ r, P.nn (w r))
    (a' a N : I → V3 R) (hs : ∀ r, Step K h ν (w r) (a' r) (a r) (N r)) :
    Le K P (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a' r) (a r)) (EnstDiff.sub3 K (a' r) (a r))) l)
      (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (lsum K (fun r => dot3 K (N r) (N r)) l))
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (K.mul ν ν)))
          (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (a r) (a r))) l))) := by
  have t := lsum_le K P _ _ (fun r => mode_lip K P h ν (w r) hh hν (hw r) (a' r) (a r) (N r) (hs r)) l
  refine le_trans' K P _ _ _ t ⟨K.zero, P.nn_zero, ?_⟩
  rw [add_zero', ← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
  exact lsum_ext K _ _ (fun r => by lib_ring) l

end Gen

end TimeLip

#print axioms TimeLip.comp_lip
#print axioms TimeLip.mode_lip
#print axioms TimeLip.time_lip
