/-
  ns/ProjStep.lean — T37 cycle 878 (goal G592): the projected semi-implicit step on one 3D Fourier mode, over an
  ordered field (ℚ included). For a divergence-free a (k·a = 0), x ≥ 0, a forcing F and ι = (1 + x)⁻¹:
    a' = ((1 − x)·a + h·P F)·ι          (P the Leray projection; P a = a)
  satisfies k·a' = 0 and, componentwise, a'_c − a_c = −x(a'_c + a_c) + h(P F)_c (ForcedCN). So the 3D semi-implicit
  Galerkin scheme with projected forcing keeps every mode divergence-free and is of SemiGeneral's form with the
  neutral forcing P F (LerayProj2.proj_test).

  Lean 4 core plus ns/LerayProj2, ns/ForcedCN (forced_exist), lib/RingTac.
-/
import ns.LerayProj2
import ns.ForcedCN

namespace ProjStep
open DetChain NSChain DyadicSmallGlobal LibRing FourierGalerkin LerayProj LerayProj2 ForcedCN

section Gen
variable {R : Type} (K : CRing R)

def comb (ι x h : R) (a G : V3 R) : V3 R :=
  ⟨K.mul (K.add (K.mul (K.add K.one (K.neg x)) a.x) (K.mul h G.x)) ι,
   K.mul (K.add (K.mul (K.add K.one (K.neg x)) a.y) (K.mul h G.y)) ι,
   K.mul (K.add (K.mul (K.add K.one (K.neg x)) a.z) (K.mul h G.z)) ι⟩

theorem comb_div (ι κ x h : R) (k a F : V3 R) (ha : dot3 K k a = K.zero) (hκ : K.mul (dot3 K k k) κ = K.one) :
    dot3 K k (comb K ι x h a (proj K κ k F)) = K.zero := by
  have hp := div_free K κ k F hκ
  have t : dot3 K k (comb K ι x h a (proj K κ k F))
      = K.mul (K.add (K.mul (K.add K.one (K.neg x)) (dot3 K k a)) (K.mul h (dot3 K k (proj K κ k F)))) ι := by
    generalize proj K κ k F = G
    cases k with
    | mk kx ky kz => cases a with
      | mk ax ay az => cases G with
        | mk gx gy gz =>
          show K.add (K.add (K.mul kx (K.mul (K.add (K.mul (K.add K.one (K.neg x)) ax) (K.mul h gx)) ι))
              (K.mul ky (K.mul (K.add (K.mul (K.add K.one (K.neg x)) ay) (K.mul h gy)) ι)))
              (K.mul kz (K.mul (K.add (K.mul (K.add K.one (K.neg x)) az) (K.mul h gz)) ι))
            = K.mul (K.add (K.mul (K.add K.one (K.neg x)) (K.add (K.add (K.mul kx ax) (K.mul ky ay)) (K.mul kz az)))
              (K.mul h (K.add (K.add (K.mul kx gx) (K.mul ky gy)) (K.mul kz gz)))) ι
          lib_ring
  rw [t, ha, hp]; lib_ring

variable (O : OrdR K)
include O

theorem comb_step (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)
    (x h ac Gc : R) (hx : O.nn x) :
    K.add (K.mul (K.add (K.mul (K.add K.one (K.neg x)) ac) (K.mul h Gc)) (inv (K.add K.one x))) (K.neg ac)
      = K.add (K.neg (K.mul x (K.add (K.mul (K.add (K.mul (K.add K.one (K.neg x)) ac) (K.mul h Gc)) (inv (K.add K.one x))) ac)))
        (K.mul h Gc) :=
  forced_exist K O inv mul_inv h10 ac x (K.mul h Gc) hx

end Gen

end ProjStep

#print axioms ProjStep.comb_div
#print axioms ProjStep.comb_step
