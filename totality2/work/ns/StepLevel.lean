/-
  ns/StepLevel.lean — T37 cycle 1906 (goal G860e, piece b4a): one implicit-viscosity step of size s moves a
  coefficient component by O(s), so with s² ≤ S₀·hʲ the per-level bound sa of RiemannLevel holds:
    mul_le2    0 ≤ x ≤ X, 0 ≤ y ≤ Y  ⇒  xy ≤ XY
    sa_bound   StepC s ν w a' a n, n² ≤ Bn, a² ≤ Ba, 0 ≤ w ≤ W, s² ≤ S₀·p  ⇒
               (a' − a)² ≤ (S₀·(2Bn + 2(ν²W²)Ba))·p
  (TimeLip.comp_lip: (a' − a)² ≤ 2s²n² + 2(sνw)²a²).
  Lean 4 core plus ns/TimeLip, ns/RiemannLevel.
-/
import ns.TimeLip
import ns.RiemannLevel

namespace StepLevel
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstStep RiemannLevel

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem mul_le2 (x X y Y : R) (hx : O.nn x) (hY : O.nn Y) (h1 : Le K O.toCone x X) (h2 : Le K O.toCone y Y) :
    Le K O.toCone (K.mul x y) (K.mul X Y) := by
  have a := le_mul_nn K O.toCone x _ _ hx h2
  have b := le_mul_nn K O.toCone Y _ _ hY h1
  rw [show K.mul Y x = K.mul x Y by lib_ring, show K.mul Y X = K.mul X Y by lib_ring] at b
  exact le_trans' K O.toCone _ _ _ a b

theorem sa_bound (s ν w a' a n Bn Ba W S0 p : R) (hs : StepC K s ν w a' a n) (hsn : O.nn s) (hν : O.nn ν)
    (hw : O.nn w) (hBn : O.nn Bn) (hBa : O.nn Ba) (hWW : Le K O.toCone w W)
    (hn : Le K O.toCone (K.mul n n) Bn) (ha : Le K O.toCone (K.mul a a) Ba) (hss : Le K O.toCone (K.mul s s) (K.mul S0 p)) :
    Le K O.toCone (K.mul (sub K a' a) (sub K a' a))
      (K.mul (K.mul S0 (K.add (K.mul (K.add K.one K.one) Bn)
        (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul ν ν) (K.mul W W)) Ba)))) p) := by
  have c := TimeLip.comp_lip K O.toCone s ν w a' a n hsn hν hw hs
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hWn : O.nn W := by cases hWW with | intro d hd => rw [← hd.2]; exact O.nn_add _ _ hw hd.1
  have ww := mul_le2 K O w W w W hw hWn hWW hWW
  have b1 := mul_le2 K O (K.mul s s) (K.mul S0 p) (K.mul n n) Bn (O.nn_sq s) hBn hss hn
  have vw := mul_le2 K O (K.mul ν ν) (K.mul ν ν) (K.mul w w) (K.mul W W) (O.nn_sq ν) (O.nn_mul _ _ hWn hWn) (le_refl' K O.toCone _) ww
  have b2 := mul_le2 K O (K.mul (K.mul ν ν) (K.mul w w)) (K.mul (K.mul ν ν) (K.mul W W)) (K.mul a a) Ba
    (O.nn_mul _ _ (O.nn_sq ν) (O.nn_sq w)) hBa vw ha
  have b3 := mul_le2 K O (K.mul s s) (K.mul S0 p) (K.mul (K.mul (K.mul ν ν) (K.mul w w)) (K.mul a a))
    (K.mul (K.mul (K.mul ν ν) (K.mul W W)) Ba) (O.nn_sq s) (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq ν) (O.nn_mul _ _ hWn hWn)) hBa) hss b2
  have s1 := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ two b1) (le_mul_nn K O.toCone _ _ _ two b3)
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ c (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_trans' K O.toCone _ _ _ s1 ⟨K.zero, O.nn_zero, ?_⟩)))
  · unfold sub; lib_ring
  · lib_ring
  · lib_ring

end Gen
end StepLevel

#print axioms StepLevel.mul_le2
#print axioms StepLevel.sa_bound
