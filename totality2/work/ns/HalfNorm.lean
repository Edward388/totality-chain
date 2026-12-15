/-
  ns/HalfNorm.lean — T37 goal NS-CN1c-9e4j (3f) (the Gram sum dominates the coefficients): for modes h in the box
  (h nonzero), the two basis directions e1 = h x a and e2 = h x e1 of ns/HalfBasis have integer squared lengths
  >= 1 (|e2|^2 = |h|^2 |e1|^2 by Lagrange's identity, as h . e1 = 0), so
    nq h c >= c0^2 + c1^2 + c2^2 + c3^2   and   gsum H c >= 2 ssq H c,
  where ssq H c is the sum of the squares of the first 4 |H| coefficients, grouped by modes.
    lagr        |k x a|^2 = |k|^2 |a|^2 - (k . a)^2 (integers)
    e2_eq       |k x a|^2 = |k|^2 |a|^2 when k . a = 0 (in Q)
    ge1_mul     x, y >= 1 give x y >= 1
    e1_ge1, e2_ge1
    nq_ge       the four terms of one mode
    ssq, gsum_ge
  Lean 4 core plus ns/HalfGram, ns/ModeBesselZ. Proofs by hand.
-/
import ns.HalfGram
import ns.ModeBesselZ

namespace HalfNorm
open LibRat LibRing LibInt GalerkinQ CrossBasis HalfGram ModeBesselZ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Lagrange's identity for the integer cross product.** -/
theorem lagr (k a : K3) :
    dot3 (crossI k a) (crossI k a) = dot3 k k * dot3 a a - dot3 k a * dot3 k a := by
  show (k.2.1 * a.2.2 - k.2.2 * a.2.1) * (k.2.1 * a.2.2 - k.2.2 * a.2.1)
      + (k.2.2 * a.1 - k.1 * a.2.2) * (k.2.2 * a.1 - k.1 * a.2.2)
      + (k.1 * a.2.1 - k.2.1 * a.1) * (k.1 * a.2.1 - k.2.1 * a.1)
    = (k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2) * (a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2)
      - (k.1 * a.1 + k.2.1 * a.2.1 + k.2.2 * a.2.2) * (k.1 * a.1 + k.2.1 * a.2.1 + k.2.2 * a.2.2)
  lib_int

theorem e2_eq (k a : K3) (h : dot3 k a = 0) :
    qI (dot3 (crossI k a) (crossI k a)) = M (qI (dot3 k k)) (qI (dot3 a a)) := by
  have e : dot3 k k * dot3 a a - dot3 k a * dot3 k a = dot3 k k * dot3 a a := by
    rw [h]
    generalize dot3 k k * dot3 a a = z
    lib_int
  rw [lagr, e]
  exact (qI_mul _ _).symm

theorem ge1_mul (x y : Q) (hx : ratPos.nn (A x (N ratR.one))) (hy : ratPos.nn (A y (N ratR.one))) :
    ratPos.nn (A (M x y) (N ratR.one)) :=
  ModeBessel.nn_eq _ (A (A (M (A x (N ratR.one)) (A y (N ratR.one))) (A x (N ratR.one))) (A y (N ratR.one)))
    (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hx hy) hx) hy)

theorem e1_ge1 (R : Nat) (k : K3) (hk : inBox R k = true) :
    ratPos.nn (A (qI (dot3 (HalfBasis.e1 k) (HalfBasis.e1 k))) (N ratR.one)) :=
  int_ge1 _ (sq_sum_nat _) (HalfBasis.e1_nz R k hk)

theorem e2_ge1 (R : Nat) (k : K3) (hk : inBox R k = true) :
    ratPos.nn (A (qI (dot3 (crossI k (HalfBasis.e1 k)) (crossI k (HalfBasis.e1 k)))) (N ratR.one)) := by
  rw [e2_eq k (HalfBasis.e1 k) (dot_cross k (HalfBasis.auxA k))]
  exact ge1_mul _ _ (int_ge1 _ (sq_sum_nat k) (HalfBasis.k_nz R k hk)) (e1_ge1 R k hk)

/-- The sum of the squares of the four coefficients of one mode. -/
def s4 (c : Nat → Q) : Q := A (A (M (c 0) (c 0)) (M (c 1) (c 1))) (A (M (c 2) (c 2)) (M (c 3) (c 3)))

/-- **The four terms of one mode dominate their coefficients.** -/
theorem nq_ge (R : Nat) (h : K3) (hh : inBox R h = true) (c : Nat → Q) :
    ratPos.nn (A (nq h c) (N (s4 c))) := by
  have h1 := e1_ge1 R h hh
  have h2 := e2_ge1 R h hh
  unfold nq s4
  generalize qI (dot3 (HalfBasis.e1 h) (HalfBasis.e1 h)) = E1 at h1 ⊢
  generalize qI (dot3 (crossI h (HalfBasis.e1 h)) (crossI h (HalfBasis.e1 h))) = E2 at h2 ⊢
  exact ModeBessel.nn_eq _ (A (M (A E1 (N ratR.one)) (A (M (c 0) (c 0)) (M (c 1) (c 1))))
      (M (A E2 (N ratR.one)) (A (M (c 2) (c 2)) (M (c 3) (c 3))))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h1 (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
      (ratPos.nn_mul _ _ h2 (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))))

/-- The squares of the first 4 |H| coefficients, grouped by modes. -/
def ssq : List K3 → (Nat → Q) → Q
  | [], _ => ratR.zero
  | _ :: t, c => A (s4 c) (ssq t (fun i => c (4 + i)))

/-- **The Gram sum is at least twice the squares of the coefficients.** -/
theorem gsum_ge (R : Nat) : ∀ (H : List K3), (∀ h, h ∈ H → inBox R h = true) → ∀ c : Nat → Q,
    ratPos.nn (A (gsum H c) (N (A (ssq H c) (ssq H c))))
  | [], _, _ => ModeBessel.nn_eq _ (M ratR.zero ratR.zero) (by
      show A ratR.zero (N (A ratR.zero ratR.zero)) = M ratR.zero ratR.zero
      lib_ring) (ratPos.nn_sq _)
  | h :: t, hb, c => by
    have p := nq_ge R h (hb h (List.Mem.head _)) c
    have q := gsum_ge R t (fun h' hm => hb h' (List.Mem.tail _ hm)) (fun i => c (4 + i))
    show ratPos.nn (A (A (A (nq h c) (nq h c)) (gsum t (fun i => c (4 + i))))
      (N (A (A (s4 c) (ssq t (fun i => c (4 + i)))) (A (s4 c) (ssq t (fun i => c (4 + i)))))))
    generalize nq h c = X at p ⊢
    generalize s4 c = S at p ⊢
    generalize gsum t (fun i => c (4 + i)) = G at q ⊢
    generalize ssq t (fun i => c (4 + i)) = T at q ⊢
    exact ModeBessel.nn_eq _ (A (A (A X (N S)) (A X (N S))) (A G (N (A T T)))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ p p) q)

end HalfNorm

#print axioms HalfNorm.lagr
#print axioms HalfNorm.e2_eq
#print axioms HalfNorm.ge1_mul
#print axioms HalfNorm.e1_ge1
#print axioms HalfNorm.e2_ge1
#print axioms HalfNorm.s4
#print axioms HalfNorm.nq_ge
#print axioms HalfNorm.ssq
#print axioms HalfNorm.gsum_ge
