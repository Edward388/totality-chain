/-
  ym/HeatMatch — T45, G44a4 (matching S_n into S_{n+1}): for f(j,k) = δ(j+k, n) H_j H_k on the grid j, k < L,
  each pair is moved to the next anti-diagonal by raising its smaller index:
    Σ_{j,k<L} f(j,k) = Σ_{a,b<L} (A(a,b) + B(a,b)),
    A(a+1,b) = [a ≤ b] f(a,b),  B(a,b+1) = [b < a] f(a,b),
  valid when n + 2 ≠ 2L (the corner pair (L−1, L−1) does not occur). Lean 4 core only, no axioms.
-/
import ym.HeatUpper

namespace HeatMatch

open YMChain LinkIntegral SU2Char QBinom SecondRingC1

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def A (f : Nat → Nat → R) : Nat → Nat → R
  | 0, _ => K.zero
  | a + 1, b => if a ≤ b then f a b else K.zero

def B (f : Nat → Nat → R) : Nat → Nat → R
  | _, 0 => K.zero
  | a, b + 1 => if b < a then f a b else K.zero

theorem split (f : Nat → Nat → R) (j k : Nat) : f j k = K.add (A K f (j + 1) k) (B K f j (k + 1)) := by
  show f j k = K.add (if j ≤ k then f j k else K.zero) (if k < j then f j k else K.zero)
  cases Nat.lt_or_ge k j with
  | inl h =>
    rw [if_neg (Nat.not_le_of_gt h), if_pos h]; lib_ring
  | inr h =>
    rw [if_pos h, if_neg (Nat.not_lt_of_ge h)]; lib_ring

theorem sum_shift0 (g : Nat → R) (h0 : g 0 = K.zero) : ∀ L, sumN K (fun j => g (j + 1)) L = K.add (sumN K g L) (K.add (g L) (K.neg K.zero))
  | 0 => by show K.zero = K.add K.zero (K.add (g 0) (K.neg K.zero)); rw [h0]; lib_ring
  | L + 1 => by
    show K.add (sumN K (fun j => g (j + 1)) L) (g (L + 1)) = K.add (K.add (sumN K g L) (g L)) (K.add (g (L + 1)) (K.neg K.zero))
    rw [sum_shift0 g h0 L]; lib_ring

/-- **matching identity** -/
theorem match_eq (f : Nat → Nat → R) (L : Nat)
    (hcorner : ∀ k, k < L → A K f L k = K.zero) :
    sumN K (fun j => sumN K (fun k => f j k) L) L
      = sumN K (fun a => sumN K (fun b => K.add (A K f a b) (B K f a b)) L) L := by
  have e1 : sumN K (fun j => sumN K (fun k => f j k) L) L
      = K.add (sumN K (fun j => sumN K (fun k => A K f (j + 1) k) L) L)
          (sumN K (fun j => sumN K (fun k => B K f j (k + 1)) L) L) := by
    rw [← sumN_add]
    apply SecondRing.sumN_ext_lt K _ _ L; intro j _
    rw [← sumN_add]
    apply SecondRing.sumN_ext_lt K _ _ L; intro k _
    exact split K f j k
  -- A part: shift the outer index
  have eA : sumN K (fun j => sumN K (fun k => A K f (j + 1) k) L) L = sumN K (fun a => sumN K (fun k => A K f a k) L) L := by
    rw [sum_shift0 K (fun a => sumN K (fun k => A K f a k) L)
      (by show sumN K (fun _ => K.zero) L = K.zero; exact SecondRingShift.sumN_zero K L) L]
    rw [SecondRing.sumN_ext_lt K (fun k => A K f L k) (fun _ => K.zero) L hcorner, SecondRingShift.sumN_zero]
    lib_ring
  -- B part: shift the inner index; B j L = 0 for j < L
  have eB : sumN K (fun j => sumN K (fun k => B K f j (k + 1)) L) L = sumN K (fun a => sumN K (fun b => B K f a b) L) L := by
    apply SecondRing.sumN_ext_lt K _ _ L; intro j hj
    rw [sum_shift0 K (fun b => B K f j b) rfl L]
    rw [show B K f j L = K.zero by
      cases L with
      | zero => rfl
      | succ L =>
        show (if L < j then f j L else K.zero) = K.zero
        rw [if_neg (Nat.not_lt_of_ge (Nat.le_of_lt_succ hj))]]
    lib_ring
  rw [e1, eA, eB, ← sumN_add]
  apply SecondRing.sumN_ext_lt K _ _ L; intro a _
  rw [← sumN_add]

end HeatMatch

#print axioms HeatMatch.split
#print axioms HeatMatch.sum_shift0
#print axioms HeatMatch.match_eq
