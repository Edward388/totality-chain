/-
  ns/AgmonCollapse.lean — T37 (goal G859c2b2, piece d2): collapsing the right side of ForceAgmonW.force_agmonW to two
  Agmon terms, over an ordered field (scalar lemma). With x = Kc + 2, C₁ = Kc + 1 ≤ x, x·i = 1 and the cut condition
  B ≤ 9x⁴Z (CutChoose), with the numerals 3, 9, 108 kept as parameters t₃, t₉, t₁₀₈ ≥ 0 (instantiated by castN):
    collapse   ι²(Z + i⁴B)(2·3(C₁²·108C₁ + x²·108x)·Z + 2(108C₁ + 108x)·A)
                 ≤ ι²·(k₁·x³Z² + k₂·xZA),   k₁ = (1+9)·2·3·(108+108),  k₂ = (1+9)·2·(108+108),
  the two terms that AgmonAbsorb bounds by εB + C(ε)Z⁵.

  Lean 4 core plus ns/AgmonAbsorb.
-/
import ns.AgmonAbsorb

namespace AgmonCollapse
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge RootYoung AgmonAbsorb

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem le_eq (x y : R) (h : x = y) : Le K O.toCone x y := by
  rw [h]; exact le_refl' K O.toCone y

def two : R := K.add K.one K.one

def k1 (t3 t9 t108 : R) : R := K.mul (K.add K.one (t9)) (K.mul (two K) (K.mul (t3) (K.add (t108) (t108))))
def k2 (t9 t108 : R) : R := K.mul (K.add K.one (t9)) (K.mul (two K) (K.add (t108) (t108)))

/-- **The collapse of the Agmon force bound.** -/
theorem collapse (t3 t9 t108 : R) (h3 : O.nn t3) (h9 : O.nn t9) (h108 : O.nn t108) (ι Z A B x C1 i : R) (hZ : O.nn Z) (hA : O.nn A) (hB : O.nn B) (hC1 : O.nn C1) (hx : O.nn x)
    (hC : Le K O.toCone C1 x) (hxi : K.mul x i = K.one)
    (hP : Le K O.toCone B (K.mul (t9) (K.mul (q4 K x) Z))) :
    Le K O.toCone
      (K.mul (K.mul ι ι)
        (K.mul (K.add Z (K.mul (K.mul (K.mul i i) (K.mul i i)) B))
          (K.add
            (K.mul (K.add K.one K.one) (K.mul
              (K.mul (t3) (K.add (K.mul (K.mul C1 C1) (K.mul (t108) C1)) (K.mul (K.mul x x) (K.mul (t108) x))))
              Z))
            (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (t108) C1) (K.mul (t108) x)) A)))))
      (K.mul (K.mul ι ι) (K.add (K.mul (k1 K t3 t9 t108) (K.mul (c3 K x) (K.mul Z Z))) (K.mul (k2 K t9 t108) (K.mul x (K.mul Z A))))) := by
  have n108 : O.nn (t108) := h108
  have n3 : O.nn (t3) := h3
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have ni4 : O.nn (K.mul (K.mul i i) (K.mul i i)) := O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)
  -- first factor: Z + i⁴B ≤ Z + 9Z
  have f1 := le_mul_nn K O.toCone _ _ _ ni4 hP
  have e9 : K.mul (K.mul (K.mul i i) (K.mul i i)) (K.mul (t9) (K.mul (q4 K x) Z))
      = K.mul (t9) (K.mul (q4 K (K.mul x i)) Z) := by unfold q4; lib_ring
  rw [e9, hxi] at f1
  have e1 : K.mul (t9) (K.mul (q4 K K.one) Z) = K.mul (t9) Z := by unfold q4; lib_ring
  rw [e1] at f1
  have F1 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone Z) f1
  -- second factor
  have c3le := cube_mono K O _ _ hC1 hx hC
  have g1 : Le K O.toCone (K.mul (K.mul C1 C1) (K.mul (t108) C1)) (K.mul (K.mul x x) (K.mul (t108) x)) := by
    have s := le_mul_nn K O.toCone _ _ _ n108 c3le
    have ea : K.mul (K.mul C1 C1) (K.mul (t108) C1) = K.mul (t108) (c3 K C1) := by unfold c3; lib_ring
    have eb : K.mul (K.mul x x) (K.mul (t108) x) = K.mul (t108) (c3 K x) := by unfold c3; lib_ring
    rw [ea, eb]; exact s
  have g2 := le_add' K O.toCone _ _ _ _ g1 (le_refl' K O.toCone (K.mul (K.mul x x) (K.mul (t108) x)))
  have g3 := le_mul_nn K O.toCone _ _ _ n2 (ForceSob.le_mul_right' K O.toCone (le_mul_nn K O.toCone _ _ _ n3 g2) hZ)
  have h1 := le_mul_nn K O.toCone _ _ _ n108 hC
  have h2 := le_add' K O.toCone _ _ _ _ h1 (le_refl' K O.toCone (K.mul (t108) x))
  have h3 := le_mul_nn K O.toCone _ _ _ n2 (ForceSob.le_mul_right' K O.toCone h2 hA)
  have F2 := le_add' K O.toCone _ _ _ _ g3 h3
  have nZ9 : O.nn (K.add Z (K.mul (t9) Z)) := O.nn_add _ _ hZ (O.nn_mul _ _ (h9) hZ)
  have nF1 : O.nn (K.add Z (K.mul (K.mul (K.mul i i) (K.mul i i)) B)) := O.nn_add _ _ hZ (O.nn_mul _ _ ni4 hB)
  have nx3 : O.nn (K.mul (K.mul x x) (K.mul (t108) x)) := O.nn_mul _ _ (O.nn_sq _) (O.nn_mul _ _ n108 hx)
  have nS2 : O.nn (K.add
      (K.mul (K.add K.one K.one) (K.mul (K.mul (t3) (K.add (K.mul (K.mul x x) (K.mul (t108) x))
        (K.mul (K.mul x x) (K.mul (t108) x)))) Z))
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (t108) x) (K.mul (t108) x)) A))) :=
    O.nn_add _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_mul _ _ n3 (O.nn_add _ _ nx3 nx3)) hZ))
      (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_add _ _ (O.nn_mul _ _ n108 hx) (O.nn_mul _ _ n108 hx)) hA))
  have P := WeightedCS.le_mul_both' K O.toCone _ _ _ _ nF1 nS2 F1 F2
  refine le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) P) (le_eq K O _ _ ?_)
  unfold k1 k2 two c3; lib_ring

end Gen

end AgmonCollapse

#print axioms AgmonCollapse.le_eq
#print axioms AgmonCollapse.collapse
