/-
  ns/StepStab.lean — T37 cycle 920 (goal G614b, piece 1): one-step stability of the semi-implicit step for a
  difference, over any commutative ring with a nonnegative cone (ℚ included). If (1 + x)·ι = 1, x ≥ 0, h ≥ 0 and
    d' = ((1 − x)·d + h·G)·ι,
  then  d'² ≤ (1 + h)·d² + (h + h²)·G².
  Summed over modes and components this is the step of the continuous-dependence estimate for two solutions of the
  projected 3D scheme (G = difference of the projected forces, bounded by ForceBound via ForceBilin.Nl_diff).

  Lean 4 core plus NSChain (Cone, Le), ns/DyadicLarge (le_add', le_mul_nn), lib/RingTac.
    sq_le_one_of    ι²(1 + x)² = 1, x ≥ 0  ⇒  ι² ≤ 1 and ((1 − x)ι)² ≤ 1
    two_mul_le      2uv ≤ u² + v²
    step_diff       the statement
-/
import ns.DyadicLarge
import lib.RingTac

namespace StepStab
open DetChain NSChain LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem one_nn : P.nn K.one := by
  have h := P.nn_sq K.one
  rwa [K.one_mul] at h

theorem two_mul_le (u v : R) : Le K P (K.mul (K.add K.one K.one) (K.mul u v)) (K.add (K.mul u u) (K.mul v v)) :=
  ⟨K.mul (K.add u (K.neg v)) (K.add u (K.neg v)), P.nn_sq _, by lib_ring⟩

theorem iota_sq_le (x ι : R) (hx : P.nn x) (hι : K.mul (K.add K.one x) ι = K.one) : Le K P (K.mul ι ι) K.one := by
  -- ι² (1 + x)² = 1 and (1 + x)² = 1 + (2x + x²)
  refine ⟨K.mul (K.mul ι ι) (K.add (K.add x x) (K.mul x x)),
    P.nn_mul _ _ (P.nn_sq ι) (P.nn_add _ _ (P.nn_add _ _ hx hx) (P.nn_sq x)), ?_⟩
  have e : K.add (K.mul ι ι) (K.mul (K.mul ι ι) (K.add (K.add x x) (K.mul x x)))
      = K.mul (K.mul (K.add K.one x) ι) (K.mul (K.add K.one x) ι) := by lib_ring
  rw [e, hι, K.one_mul]

theorem c_sq_le (x ι : R) (hx : P.nn x) (hι : K.mul (K.add K.one x) ι = K.one) :
    Le K P (K.mul (K.mul (K.add K.one (K.neg x)) ι) (K.mul (K.add K.one (K.neg x)) ι)) K.one := by
  -- (1 − x)² ι² + 4x ι² = (1 + x)² ι² = 1
  refine ⟨K.mul (K.mul ι ι) (K.add (K.add x x) (K.add x x)),
    P.nn_mul _ _ (P.nn_sq ι) (P.nn_add _ _ (P.nn_add _ _ hx hx) (P.nn_add _ _ hx hx)), ?_⟩
  have e : K.add (K.mul (K.mul (K.add K.one (K.neg x)) ι) (K.mul (K.add K.one (K.neg x)) ι))
      (K.mul (K.mul ι ι) (K.add (K.add x x) (K.add x x)))
      = K.mul (K.mul (K.add K.one x) ι) (K.mul (K.add K.one x) ι) := by lib_ring
  rw [e, hι, K.one_mul]

theorem step_diff (x ι h d G : R) (hx : P.nn x) (hh : P.nn h) (hι : K.mul (K.add K.one x) ι = K.one) :
    Le K P (K.mul (K.mul (K.add (K.mul (K.add K.one (K.neg x)) d) (K.mul h G)) ι)
        (K.mul (K.add (K.mul (K.add K.one (K.neg x)) d) (K.mul h G)) ι))
      (K.add (K.mul (K.add K.one h) (K.mul d d)) (K.mul (K.add h (K.mul h h)) (K.mul G G))) := by
  have hc2 := c_sq_le K P x ι hx hι
  have he2 := iota_sq_le K P x ι hx hι
  have e1 : K.mul (K.mul (K.add (K.mul (K.add K.one (K.neg x)) d) (K.mul h G)) ι)
        (K.mul (K.add (K.mul (K.add K.one (K.neg x)) d) (K.mul h G)) ι)
      = K.add (K.add (K.mul (K.mul (K.mul (K.add K.one (K.neg x)) ι) d) (K.mul (K.mul (K.add K.one (K.neg x)) ι) d))
          (K.mul h (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.add K.one (K.neg x)) ι) d) (K.mul ι G)))))
        (K.mul (K.mul h h) (K.mul (K.mul ι G) (K.mul ι G))) := by lib_ring
  rw [e1]
  generalize K.mul (K.add K.one (K.neg x)) ι = c at hc2 ⊢
  have y := le_mul_nn K P h _ _ hh (two_mul_le K P (K.mul c d) (K.mul ι G))
  have S1 : P.nn (K.mul (K.add K.one h) (K.mul d d)) := P.nn_mul _ _ (P.nn_add _ _ (one_nn K P) hh) (P.nn_sq d)
  have S2 : P.nn (K.mul (K.add h (K.mul h h)) (K.mul G G)) := P.nn_mul _ _ (P.nn_add _ _ hh (P.nn_sq h)) (P.nn_sq G)
  have z1 := le_mul_nn K P _ _ _ S1 hc2
  have z2 := le_mul_nn K P _ _ _ S2 he2
  cases y with
  | intro w hw => cases z1 with
    | intro w1 hw1 => cases z2 with
      | intro w2 hw2 =>
        refine ⟨K.add w (K.add w1 w2), P.nn_add _ _ hw.1 (P.nn_add _ _ hw1.1 hw2.1), ?_⟩
        have t1 := hw.2; have t2 := hw1.2; have t3 := hw2.2
        generalize K.mul h (K.mul (K.add K.one K.one) (K.mul (K.mul c d) (K.mul ι G))) = B at t1 ⊢
        calc _ = K.add (K.add (K.add (K.mul (K.mul c d) (K.mul c d)) (K.mul (K.mul h h) (K.mul (K.mul ι G) (K.mul ι G))))
                (K.add B w)) (K.add w1 w2) := by lib_ring
          _ = K.add (K.add (K.add (K.mul (K.mul c d) (K.mul c d)) (K.mul (K.mul h h) (K.mul (K.mul ι G) (K.mul ι G))))
                (K.mul h (K.add (K.mul (K.mul c d) (K.mul c d)) (K.mul (K.mul ι G) (K.mul ι G))))) (K.add w1 w2) := by rw [t1]
          _ = K.add (K.add (K.mul (K.mul (K.add K.one h) (K.mul d d)) (K.mul c c)) w1)
                (K.add (K.mul (K.mul (K.add h (K.mul h h)) (K.mul G G)) (K.mul ι ι)) w2) := by lib_ring
          _ = _ := by rw [t2, t3, mul_one' K, mul_one' K]

end Gen

end StepStab

#print axioms StepStab.two_mul_le
#print axioms StepStab.iota_sq_le
#print axioms StepStab.c_sq_le
#print axioms StepStab.step_diff
