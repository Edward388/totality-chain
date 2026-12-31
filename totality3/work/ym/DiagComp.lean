/-
  ym/DiagComp — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 41): the diagonal of the powers of a bounded kernel, and
  the cost of the points far from 1.
  Let 1 ≤ W ≤ K.  Only the first and the last step see the end points, so the comparison does not lose with the number of steps.
    bk       the last point:   W^n(z,x) ≤ K W^n(z,y)
    dg       **W^n(x,x) ≤ K² W^n(y,y) for at least two steps**
    au_le    the correlation of the diagonal lies between K⁻² A and K² A, A = Σ_u W^n(u,u)²
    cost     **if β' ≤ ε β + κ Λ and ∫ Λ ≤ η ∫ β then ∫ β' au ≤ (ε + κ K⁴ η) ∫ β au**
  With ym/CostMean this bounds the mean cost: ε is the cost of a small move, κ the crude cost, η the mass of the weight far from 1.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.CostMean

namespace DiagComp

open YMChain QBinom UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono PolyInv
open InvLoss (di)
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (w : A → R) (V : A → A → R) (l : List A) (k : R)

theorem step (a p q r : R) (a0 : O.le K.zero a) (h : O.le p (K.mul q r)) : O.le (K.mul a p) (K.mul q (K.mul a r)) :=
  of_cert K O _ _ _ (O.mul_nonneg _ _ a0 (to_sub K O _ _ h)) (by lib_ring)

variable (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (k0 : O.le K.zero k) (V1 : ∀ x y, O.le K.one (V x y)) (Vk : ∀ x y, O.le (V x y) k)

include k0 V1 Vk in
theorem one (x y x' y' : A) : O.le (V x y) (K.mul k (V x' y')) :=
  O.le_trans _ _ _ (Vk x y) (of_cert K O _ _ _ (O.mul_nonneg _ _ k0 (to_sub K O _ _ (V1 x' y'))) (by lib_ring))

include h1 w0 k0 V1 Vk in
/-- **the last point** -/
theorem bk (x y : A) : ∀ n z, O.le (pow K w V l n z x) (K.mul k (pow K w V l n z y))
  | 0, z => one K O V k k0 V1 Vk z x z y
  | n + 1, z => by
    show O.le (I K w l (fun u => K.mul (V z u) (pow K w V l n u x))) (K.mul k (I K w l (fun u => K.mul (V z u) (pow K w V l n u y))))
    rw [← I_c]
    exact I_mo K O w l w0 _ _ (fun u => step K O _ _ _ _ (O.le_trans _ _ _ h1 (V1 z u)) (bk x y n u))

include h1 w0 k0 V1 Vk in
/-- **the diagonal** -/
theorem dg (n : Nat) (x y : A) : O.le (pow K w V l (n + 1) x x) (K.mul (K.mul k k) (pow K w V l (n + 1) y y)) := by
  have V0 : ∀ x y, O.le K.zero (V x y) := fun x y => O.le_trans _ _ _ h1 (V1 x y)
  have a := bk K O w V l k h1 w0 k0 V1 Vk x y (n + 1) x
  have b : O.le (pow K w V l (n + 1) x y) (K.mul k (pow K w V l (n + 1) y y)) := by
    show O.le (I K w l (fun u => K.mul (V x u) (pow K w V l n u y))) (K.mul k (I K w l (fun u => K.mul (V y u) (pow K w V l n u y))))
    rw [← I_c]
    refine I_mo K O w l w0 _ _ (fun u => ?_)
    have P := pow_nn K O w V l w0 V0 n u y
    exact of_cert K O _ _ _ (O.mul_nonneg _ _ P (to_sub K O _ _ (one K O V k k0 V1 Vk x u y u))) (by lib_ring)
  exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (O.mul_nonneg _ _ k0 (to_sub K O _ _ b))) (by lib_ring)

variable (G : Gp A)

/-- Σ_u W^n(u,u)² -/
def Aa (n : Nat) : R := I K w l (fun u => K.mul (di K w l V n u) (di K w l V n u))

include h1 w0 k0 V1 Vk in
/-- **the correlation from both sides** -/
theorem au_le (n : Nat) (g : A) : O.le (au K G w l (di K w l V (n + 1)) g) (K.mul (K.mul k k) (Aa K w V l (n + 1))) ∧
    O.le (Aa K w V l (n + 1)) (K.mul (K.mul k k) (au K G w l (di K w l V (n + 1)) g)) := by
  have V0 : ∀ x y, O.le K.zero (V x y) := fun x y => O.le_trans _ _ _ h1 (V1 x y)
  have P : ∀ u, O.le K.zero (di K w l V (n + 1) u) := fun u => pow_nn K O w V l w0 V0 (n + 1) u u
  have D : ∀ x y, O.le (di K w l V (n + 1) x) (K.mul (K.mul k k) (di K w l V (n + 1) y)) := dg K O w V l k h1 w0 k0 V1 Vk n
  constructor
  · show O.le (I K w l (fun u => K.mul (di K w l V (n + 1) (G.mu g u)) (di K w l V (n + 1) u))) (K.mul (K.mul k k) (I K w l (fun u => K.mul (di K w l V (n + 1) u) (di K w l V (n + 1) u))))
    rw [← I_c]
    exact I_mo K O w l w0 _ _ (fun u => of_cert K O _ _ _ (O.mul_nonneg _ _ (P u) (to_sub K O _ _ (D (G.mu g u) u))) (by lib_ring))
  · show O.le (I K w l (fun u => K.mul (di K w l V (n + 1) u) (di K w l V (n + 1) u))) (K.mul (K.mul k k) (I K w l (fun u => K.mul (di K w l V (n + 1) (G.mu g u)) (di K w l V (n + 1) u))))
    rw [← I_c]
    exact I_mo K O w l w0 _ _ (fun u => of_cert K O _ _ _ (O.mul_nonneg _ _ (P u) (to_sub K O _ _ (D u (G.mu g u)))) (by lib_ring))

include h1 w0 k0 V1 Vk in
/-- **the cost of the far points** -/
theorem cost (n : Nat) (β β' Λ : A → R) (β0 : ∀ g, O.le K.zero (β g)) (Λ0 : ∀ g, O.le K.zero (Λ g)) (ε κ η : R) (κ0 : O.le K.zero κ) (η0 : O.le K.zero η)
    (hb : ∀ g, O.le (β' g) (K.add (K.mul ε (β g)) (K.mul κ (Λ g)))) (hΛ : O.le (I K w l Λ) (K.mul η (I K w l β))) :
    O.le (I K w l (fun g => K.mul (β' g) (au K G w l (di K w l V (n + 1)) g)))
      (K.mul (K.add ε (K.mul κ (K.mul (K.mul (K.mul k k) (K.mul k k)) η))) (I K w l (fun g => K.mul (β g) (au K G w l (di K w l V (n + 1)) g)))) := by
  have V0 : ∀ x y, O.le K.zero (V x y) := fun x y => O.le_trans _ _ _ h1 (V1 x y)
  have P : ∀ u, O.le K.zero (di K w l V (n + 1) u) := fun u => pow_nn K O w V l w0 V0 (n + 1) u u
  have a0 : ∀ g, O.le K.zero (au K G w l (di K w l V (n + 1)) g) := fun g => I_nn K O w l w0 _ (fun u => O.mul_nonneg _ _ (P _) (P _))
  have A0 : O.le K.zero (Aa K w V l (n + 1)) := I_nn K O w l w0 _ (fun u => O.mul_nonneg _ _ (P _) (P _))
  have kk := O.mul_nonneg _ _ k0 k0
  have e1 := I_mo K O w l w0 (fun g => K.mul (β' g) (au K G w l (di K w l V (n + 1)) g))
    (fun g => K.add (K.mul ε (K.mul (β g) (au K G w l (di K w l V (n + 1)) g))) (K.mul (K.mul κ (K.mul (K.mul k k) (Aa K w V l (n + 1)))) (Λ g))) (fun g => by
      have x := O.mul_nonneg _ _ (a0 g) (to_sub K O _ _ (hb g))
      have y := O.mul_nonneg _ _ (O.mul_nonneg _ _ κ0 (Λ0 g)) (to_sub K O _ _ (au_le K O w V l k h1 w0 k0 V1 Vk G n g).1)
      exact of_cert K O _ _ _ (nn_add K O _ _ x y) (by
        generalize au K G w l (di K w l V (n + 1)) g = s
        generalize Aa K w V l (n + 1) = t
        lib_ring))
  rw [I_ad, I_c, I_c] at e1
  have e2 : O.le (K.mul (Aa K w V l (n + 1)) (I K w l β)) (K.mul (K.mul k k) (I K w l (fun g => K.mul (β g) (au K G w l (di K w l V (n + 1)) g)))) := by
    rw [← I_c, ← I_c]
    exact I_mo K O w l w0 _ _ (fun g => of_cert K O _ _ _ (O.mul_nonneg _ _ (β0 g) (to_sub K O _ _ (au_le K O w V l k h1 w0 k0 V1 Vk G n g).2)) (by
      generalize au K G w l (di K w l V (n + 1)) g = s
      generalize Aa K w V l (n + 1) = t
      lib_ring))
  have f1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ κ0 (O.mul_nonneg _ _ kk A0)) (to_sub K O _ _ hΛ)
  have f2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ κ0 (O.mul_nonneg _ _ kk η0)) (to_sub K O _ _ e2)
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ e1) (nn_add K O _ _ f1 f2)) ?_
  generalize I K w l (fun g => K.mul (β g) (au K G w l (di K w l V (n + 1)) g)) = z1
  generalize I K w l (fun g => K.mul (β' g) (au K G w l (di K w l V (n + 1)) g)) = z2
  generalize I K w l Λ = z3
  generalize I K w l β = z4
  generalize Aa K w V l (n + 1) = z5
  lib_ring

end DiagComp

#print axioms DiagComp.bk
#print axioms DiagComp.dg
#print axioms DiagComp.au_le
#print axioms DiagComp.cost
