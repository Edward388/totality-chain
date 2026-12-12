/-
  ns/AlphaBar.lean — T37 goal G795-C3L-3d-3: the growth factor g of ns/WindowClose without the cutoff. The coefficient
      α_t = 2(2·(2ι²)·C₁(R_c)·Z_t(a) + 2·ι²·135·A_t(b))
  is monotone in Z_t(a) and A_t(b), so on the window, where Z_t(a) ≤ Z_a (the full run) and A_t(b) ≤ A_b (the H² level
  of the truncated run, cutoff-free), α_t ≤ ᾱ = α(Z_a, A_b), and g = 1 + ν⁻¹hᾱ satisfies ν + hα_t ≤ νg.
    alphaBar, alpha_le, g_of_alpha
  Lean 4 core plus ns/TruncDefect.
-/
import ns.TruncDefect

namespace AlphaBar
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- ᾱ = α with the levels Z_a, A_b in place of Z_t(a), A_t(b). -/
def alphaBar (ι : R) (Rc : Nat) (Za Ab : R) : R :=
  K.mul (two K) (K.add (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C1 K inv Rc) Za)))
    (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab))))

include mul_inv h10 in
/-- **α_t ≤ ᾱ on the levels.** -/
theorem alpha_le (ι : R) (Rc : Nat) (l : List I) (kz : I → Mode) (a b : Nat → I → V3 R) (t : Nat) (Za Ab : R)
    (hZ : Le K O.toCone (Zs K l kz a t) Za) (hA : Le K O.toCone (As K l kz b t) Ab) :
    Le K O.toCone (alphaT K inv ι Rc l kz a b t) (alphaBar K inv ι Rc Za Ab) := by
  have n2 : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have nC1 : O.nn (C1 K inv Rc) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nι : O.nn (K.mul ι ι) := O.nn_sq ι
  have m1 := le_mul_nn K O.toCone _ _ _ n2
    (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 nι) (le_mul_nn K O.toCone _ _ _ nC1 hZ))
  have m2 := le_mul_nn K O.toCone _ _ _ n2
    (le_mul_nn K O.toCone _ _ _ nι (le_mul_nn K O.toCone _ _ _ (RatModel.nn_cast K O.toCone 135) hA))
  exact le_mul_nn K O.toCone _ _ _ n2 (le_add' K O.toCone _ _ _ _ m1 m2)

/-- **ν + h·α ≤ ν·g with g = 1 + ν⁻¹·h·ᾱ.** -/
theorem g_of_alpha (ν νi h α αb : R) (hm : K.mul νi ν = K.one) (hh : O.nn h) (hα : Le K O.toCone α αb) :
    Le K O.toCone (K.add ν (K.mul h α)) (K.mul ν (K.add K.one (K.mul νi (K.mul h αb)))) := by
  have m := le_mul_nn K O.toCone _ _ _ hh hα
  cases m with
  | intro d hd =>
    refine ⟨d, hd.1, ?_⟩
    have e : K.mul ν (K.add K.one (K.mul νi (K.mul h αb))) = K.add ν (K.mul (K.mul νi ν) (K.mul h αb)) := by lib_ring
    rw [e, hm, ← hd.2]
    lib_ring

end Gen

end AlphaBar

#print axioms AlphaBar.alpha_le
#print axioms AlphaBar.g_of_alpha
