/-
  ns/LipG.lean — T37 cycle 1121 (goal G717, piece c4b): the two-step Lipschitz factor in the step-size recursion,
  over an ordered field (ν > 0 with inverse iν, k ≥ 0, 0 ≤ α_t ≤ α):
    lip_G     ν²·L ≤ (ν + kα₀)(ν + kα₁)·x,  x ≥ 0  ⇒  L ≤ G·x,   G = (ν + kα)²·iν²   (EnstLipschitz with T = 2)
    G_ge_one  1 ≤ G,  hence 1 ≤ (1 + k)·G   (the hypothesis of ErrRec.err_bound)

  Lean 4 core plus ns/EnstGlobal, ns/EnstLocal (sq_mono), ns/TruncRate (mm).
-/
import ns.EnstGlobal
import ns.EnstLocal
import ns.TruncRate

namespace LipG
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def GG (ν iν k α : R) : R := K.mul (K.mul (K.add ν (K.mul k α)) (K.add ν (K.mul k α))) (K.mul iν iν)

theorem lip_G (ν iν k α α0 α1 L x : R) (hν : O.nn ν) (hiν : K.mul ν iν = K.one) (hk : O.nn k)
    (ha0 : O.nn α0) (ha1 : O.nn α1) (h0 : Le K O.toCone α0 α) (h1 : Le K O.toCone α1 α) (hx : O.nn x)
    (hL : Le K O.toCone (K.mul (K.mul ν ν) L) (K.mul (K.mul (K.add ν (K.mul k α0)) (K.add ν (K.mul k α1))) x)) :
    Le K O.toCone L (K.mul (GG K ν iν k α) x) := by
  have e0 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone ν) (le_mul_nn K O.toCone k _ _ hk h0)
  have e1 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone ν) (le_mul_nn K O.toCone k _ _ hk h1)
  have p := TruncRate.mm K O _ _ _ _ (O.nn_add _ _ hν (O.nn_mul _ _ hk ha0))
    (TruncRate.nn_of_le K O _ _ (O.nn_add _ _ hν (O.nn_mul _ _ hk ha1)) e1) e0 e1
  have q := le_trans' K O.toCone _ _ _ hL (ForceSob.le_mul_right' K O.toCone p hx)
  have r := le_mul_nn K O.toCone (K.mul iν iν) _ _ (O.nn_sq iν) q
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ r ⟨K.zero, O.nn_zero, ?_⟩)
  · calc K.add L K.zero = K.mul (K.mul (K.mul ν iν) (K.mul ν iν)) L := by rw [hiν]; lib_ring
      _ = _ := by lib_ring
  · unfold GG; lib_ring

theorem G_ge_one (ν iν k α : R) (hν : O.nn ν) (hiν : K.mul ν iν = K.one) (hk : O.nn k) (hα : O.nn α) :
    Le K O.toCone K.one (GG K ν iν k α) ∧ Le K O.toCone K.one (K.mul (K.add K.one k) (GG K ν iν k α)) := by
  have e := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone ν) (⟨K.mul k α, O.nn_mul _ _ hk hα, by lib_ring⟩ :
    Le K O.toCone K.zero (K.mul k α))
  have s := EnstLocal.sq_mono K O _ _ hν (O.nn_add _ _ hν (O.nn_mul _ _ hk hα)) (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ e)
  have m := le_mul_nn K O.toCone (K.mul iν iν) _ _ (O.nn_sq iν) s
  have g1 : Le K O.toCone K.one (GG K ν iν k α) := by
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩)
    · calc K.add K.one K.zero = K.mul (K.mul ν iν) (K.mul ν iν) := by rw [hiν]; lib_ring
        _ = _ := by lib_ring
    · unfold GG; lib_ring
  refine ⟨g1, ?_⟩
  have gn : O.nn (GG K ν iν k α) := TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) g1
  have a := TruncRate.mm K O _ _ _ _ (RatModel.nn_one' K O.toCone) gn
    (⟨k, hk, by lib_ring⟩ : Le K O.toCone K.one (K.add K.one k)) g1
  exact le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ a

end Gen

end LipG

#print axioms LipG.lip_G
#print axioms LipG.G_ge_one
