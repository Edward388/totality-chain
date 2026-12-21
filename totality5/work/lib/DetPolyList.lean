/-
  lib/DetPolyList.lean — T46 shared library: determinants of matrices with polynomial entries as coefficient lists,
  and the characteristic polynomial as a list (agent1 LGL TowerExists: feed det(xI − A) into the coefficient-list
  zero test of lib/RootZeroTest).
    sumP, ev_sumP     Σ of coefficient lists, evaluated
    detP, ev_detP     Laplace expansion with lib/Poly addP/mulP;  detP(P)(c) = det(P(c))
    cpoly, ev_cpoly   cpoly A = detP of [−A_ij, [i = j]];  cpoly A (α) = det(αI − A)
    ev_zeros          ev (0^j ++ q) α = α^j · ev q α
    cpoly_zero_test   cpoly A = 0^j ++ (c :: q), det(αI − A) = 0, c ∉ t^N R, α ≡ a (mod t^N)
                      ⇒ (α = 0 ↔ a ∈ t^N R)   (no zero divisors)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetTrick
import lib.RootZeroTest

namespace LibDetPolyList
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPoly LibDetTrick

variable {R : Type} (K : CRing R)

def sumP {A : Type} (f : A → List R) : List A → List R
  | [] => []
  | a :: l => addP K (f a) (sumP f l)

theorem ev_sumP {A : Type} (f : A → List R) (x : R) : ∀ l, ev K (sumP K f l) x = sum (toSemi K) (fun a => ev K (f a) x) l
  | [] => rfl
  | a :: l => by
    show ev K (addP K (f a) (sumP K f l)) x = K.add (ev K (f a) x) (sum (toSemi K) (fun a => ev K (f a) x) l)
    rw [ev_addP, ev_sumP f x l]

def minorP (Pm : Nat → Nat → List R) (j : Nat) : Nat → Nat → List R := fun i k => Pm (i + 1) (cond (Nat.blt k j) k (k + 1))

def detP : Nat → (Nat → Nat → List R) → List R
  | 0, _ => [K.one]
  | n + 1, Pm => sumP K (fun j => mulP K (mulC K (sg K j) (Pm 0 j)) (detP n (minorP Pm j))) (rng (n + 1))

/-- **Evaluating the polynomial determinant = determinant of the evaluated matrix.** -/
theorem ev_detP (x : R) : ∀ (n : Nat) (Pm : Nat → Nat → List R), ev K (detP K n Pm) x = det K n (fun i j => ev K (Pm i j) x)
  | 0, _ => by show K.add K.one (K.mul x K.zero) = K.one; lib_ring
  | n + 1, Pm => by
    show ev K (sumP K (fun j => mulP K (mulC K (sg K j) (Pm 0 j)) (detP K n (minorP Pm j))) (rng (n + 1))) x
      = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (ev K (Pm 0 j) x)) (det K n (minor (fun i j => ev K (Pm i j) x) j))) (rng (n + 1))
    rw [ev_sumP]
    apply sum_ext (toSemi K); intro j
    show ev K (mulP K (mulC K (sg K j) (Pm 0 j)) (detP K n (minorP Pm j))) x = _
    rw [ev_mulP, ev_mulC, ev_detP x n (minorP Pm j)]
    rfl

/-- the characteristic polynomial det(xI − A) as a coefficient list. -/
def cpoly (n : Nat) (A : Nat → Nat → R) : List R := detP K n (fun i j => [K.neg (A i j), idM K i j])

theorem ev_cpoly (n : Nat) (A : Nat → Nat → R) (α : R) : ev K (cpoly K n A) α = det K n (shiftM K α A) := by
  unfold cpoly
  rw [ev_detP]
  exact det_ext K n _ _ (fun i j _ _ => by
    show K.add (K.neg (A i j)) (K.mul α (K.add (idM K i j) (K.mul α K.zero))) = K.add (K.mul α (idM K i j)) (K.neg (A i j))
    lib_ring)

def zeros : Nat → List R
  | 0 => []
  | j + 1 => K.zero :: zeros j

theorem ev_zeros (q : List R) (α : R) : ∀ j, ev K (zeros K j ++ q) α = K.mul (pw K α j) (ev K q α)
  | 0 => by show ev K q α = K.mul K.one (ev K q α); lib_ring
  | j + 1 => by
    show K.add K.zero (K.mul α (ev K (zeros K j ++ q) α)) = K.mul (K.mul (pw K α j) α) (ev K q α)
    rw [ev_zeros q α j]; lib_ring

/-- **Zero test from the characteristic polynomial written as 0^j ++ (c :: q).** -/
theorem cpoly_zero_test (hK : NoZD K) (t : R) (N n j : Nat) (A : Nat → Nat → R) (c α a : R) (q : List R)
    (hcp : cpoly K n A = zeros K j ++ (c :: q)) (hroot : det K n (shiftM K α A) = K.zero)
    (hc : ¬ LibFrobLift.Div K t N c) (happ : LibFrobLift.Div K t N (K.add α (K.neg a))) :
    α = K.zero ↔ LibFrobLift.Div K t N a := by
  have h : K.mul (pw K α j) (ev K (c :: q) α) = K.zero := by
    rw [← ev_zeros, ← hcp, ev_cpoly]; exact hroot
  exact LibRootZeroTest.zero_test K hK t N j c α a q h hc happ

end LibDetPolyList

#print axioms LibDetPolyList.ev_sumP
#print axioms LibDetPolyList.ev_detP
#print axioms LibDetPolyList.ev_cpoly
#print axioms LibDetPolyList.ev_zeros
#print axioms LibDetPolyList.cpoly_zero_test
