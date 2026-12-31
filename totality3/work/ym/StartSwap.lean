/-
  ym/StartSwap — T45, CL1-b3 (Band0, region of BandP, step 47m-10x): the first points of two paths are exchanged instead of the last ones.
  In ym/CrossTwo the points y and o lie in one cell, but z and z0 are any two good points; the shift z0 - z is not small in the directions of the holonomies.
  With ym/EndSwap.swap and shifts which are the identity at the last time:
    starts   V1^T(y,z) V1^T(o,z0) E_T(z,z0) ≤ (Π c) E_0(y,o) V2^T(o,z) V2^T(y,z0), with α_0 y = o, β_0 o = y: **the shift is the difference o - y inside a cell**
    bnd      the same with numbers in the place of E: E_0(y,o) ≤ e0 and 1 ≤ e1 E_T(z,z0)
    cr2      **CrossTwo.Cr2 from two such exchanges**, A' into B and B into A, and the comparison of A and A' at one pair (o,z0) for each cell
  The step inequality for the box is OPEN.  By hand: the shift follows a classical solution which decays in time from the first point, with the holonomy of the
  cell as the background, so that the paths feel the difference of their holonomies only near the first time.
  Lean 4 core only, no axioms.
-/
import ym.EndSwap

namespace StartSwap

open YMChain UVRec GaussSum CellLoss CubeMono
open EndSwap (Stp Ivr pc pc_nn swap)
open CrossTwo (Cr2)

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (w : A → R) (l : List A) (V1 V2 : A → A → R) (α β : Nat → A → A) (E : Nat → A → A → R) (c : Nat → R)
variable (w0 : ∀ z, O.le K.zero (w z)) (V10 : ∀ x y, O.le K.zero (V1 x y)) (V20 : ∀ x y, O.le K.zero (V2 x y)) (c0 : ∀ t, O.le K.zero (c t))
  (S : Stp K O V1 V2 α β E c) (ia : Ivr K w l V2 α) (ib : Ivr K w l V2 β)

include w0 V10 V20 c0 S ia ib in
/-- **the two first points exchanged** -/
theorem starts (n : Nat) (y z o z0 : A) (a0 : α 0 y = o) (b0 : β 0 o = y) (aT : α (n + 1) z = z) (bT : β (n + 1) z0 = z0) :
    O.le (K.mul (K.mul (pow K w V1 l n y z) (pow K w V1 l n o z0)) (E (n + 1) z z0))
      (K.mul (pc K c 0 n) (K.mul (E 0 y o) (K.mul (pow K w V2 l n o z) (pow K w V2 l n y z0)))) := by
  have h := swap K O w l V1 V2 α β E c w0 V10 V20 c0 S ia ib n 0 y o z z0
  rw [show (0 + n + 1 : Nat) = n + 1 by rw [Nat.zero_add], a0, b0, aT, bT] at h
  exact h

include w0 V10 V20 c0 S ia ib in
/-- **with numbers** -/
theorem bnd (n : Nat) (y z o z0 : A) (a0 : α 0 y = o) (b0 : β 0 o = y) (aT : α (n + 1) z = z) (bT : β (n + 1) z0 = z0) (e0 e1 : R) (e10 : O.le K.zero e1)
    (h0 : O.le (E 0 y o) e0) (hT : O.le K.one (K.mul e1 (E (n + 1) z z0))) :
    O.le (K.mul (pow K w V1 l n y z) (pow K w V1 l n o z0)) (K.mul (K.mul e1 (K.mul (pc K c 0 n) e0)) (K.mul (pow K w V2 l n y z0) (pow K w V2 l n o z))) := by
  have s := starts K O w l V1 V2 α β E c w0 V10 V20 c0 S ia ib n y z o z0 a0 b0 aT bT
  have p1 := PathShift.pow_nn K O w V1 l w0 V10 n
  have p2 := PathShift.pow_nn K O w V2 l w0 V20 n
  have q := O.mul_nonneg _ _ (O.mul_nonneg _ _ (p1 y z) (p1 o z0)) (to_sub K O _ _ hT)
  have r := O.mul_nonneg _ _ e10 (to_sub K O _ _ s)
  have u := O.mul_nonneg _ _ (O.mul_nonneg _ _ e10 (O.mul_nonneg _ _ (pc_nn K O c c0 n 0) (O.mul_nonneg _ _ (p2 y z0) (p2 o z)))) (to_sub K O _ _ h0)
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ q r) u) ?_
  generalize pow K w V1 l n y z = x1
  generalize pow K w V1 l n o z0 = x2
  generalize pow K w V2 l n y z0 = x3
  generalize pow K w V2 l n o z = x4
  generalize E (n + 1) z z0 = x5
  generalize E 0 y o = x6
  generalize pc K c 0 n = x7
  lib_ring
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type}

/-- **the two inequalities of ym/CrossTwo from two exchanges** -/
theorem cr2 (A1 A2 B : A → A → R) (A10 : ∀ x y, O.le K.zero (A1 x y)) (A20 : ∀ x y, O.le K.zero (A2 x y)) (B0 : ∀ x y, O.le K.zero (B x y)) (χ : A → Bool) (C : List (List A)) (o zz : List A → A)
    (ρ1 ρ2 ρ : R) (r1 : O.le K.zero ρ1) (h1 : O.le ρ1 ρ) (h2 : O.le (K.mul ρ1 ρ2) ρ)
    (H1 : ∀ c, c ∈ C → ∀ y, y ∈ c → χ y = true → ∀ z, χ z = true → O.le (K.mul (A1 y z) (A1 (o c) (zz c))) (K.mul ρ1 (K.mul (B y (zz c)) (B (o c) z))))
    (H2 : ∀ c, c ∈ C → ∀ y, y ∈ c → χ y = true → ∀ z, χ z = true → O.le (K.mul (B y (zz c)) (B (o c) z)) (K.mul ρ1 (K.mul (A2 y z) (A2 (o c) (zz c)))))
    (H3 : ∀ c, c ∈ C → O.le (A2 (o c) (zz c)) (K.mul ρ2 (A1 (o c) (zz c)))) : Cr2 K O A1 A2 B χ C o zz (fun c => A1 (o c) (zz c)) ρ := fun c hc y hy gy z gz => by
  have a := H1 c hc y hy gy z gz
  have b := H2 c hc y hy gy z gz
  have d := H3 c hc
  constructor
  · refine O.le_trans _ _ _ b (of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ r1 (A20 y z)) (to_sub K O _ _ d))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (A20 y z) (A10 (o c) (zz c))) (to_sub K O _ _ h2))) ?_)
    show K.add (K.mul ρ (K.mul (A2 y z) (A1 (o c) (zz c)))) (K.neg (K.mul ρ1 (K.mul (A2 y z) (A2 (o c) (zz c))))) = _
    generalize A2 y z = x1
    generalize A2 (o c) (zz c) = x2
    generalize A1 (o c) (zz c) = x3
    lib_ring
  · refine O.le_trans _ _ _ a (of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B0 y (zz c)) (B0 (o c) z)) (to_sub K O _ _ h1)) ?_)
    generalize B y (zz c) = x1
    generalize B (o c) z = x2
    lib_ring
end

end StartSwap
#print axioms StartSwap.starts
#print axioms StartSwap.bnd
#print axioms StartSwap.cr2
