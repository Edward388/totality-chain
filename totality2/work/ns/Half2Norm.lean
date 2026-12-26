/-
  ns/Half2Norm.lean — T37 goal G795cnB2-c5 (i) (the Gram bound for the two-dimensional basis): for a planar mode h of
  the box (h_3 = 0, h /= 0) the vector k-perp = (-h_2, h_1, 0) has |k-perp|^2 = |h|^2 >= 1, so the two terms of h
  dominate their coefficients, and the Gram sum gsum2 H c is at least twice sum_{i < nb2 H} c_i^2 (as ns/HalfNorm and
  ns/HalfSq for the three-dimensional basis).
    sp_dot, sp_nz, sp_ge1          |k-perp|^2 = |h|^2 is a nonzero square sum
    s2, nq2_ge, ssq2, gsum2_ge     one mode, then the list
    sum_front2, ssq2_eq, gram2_ge  the grouped squares are the plain sum
  Lean 4 core plus ns/Half2Gram, ns/HalfNorm, ns/HalfSq. Proofs by hand.
-/
import ns.Half2Gram
import ns.HalfNorm
import ns.HalfSq

namespace Half2Norm
open LibRat LibRing LibInt GalerkinQ CrossBasis HalfGram ModeBesselZ Basis2D Half2Val Half2Gram AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|k-perp|^2 = |h|^2 for a planar h.** -/
theorem sp_dot (h : K3) (hp : h.2.2 = 0) : dot3 (spK h) (spK h) = dot3 h h := by
  show (-h.2.1) * (-h.2.1) + h.1 * h.1 + 0 * 0 = h.1 * h.1 + h.2.1 * h.2.1 + h.2.2 * h.2.2
  rw [hp]
  lib_int

theorem sp_nz (R : Nat) (h : K3) (hb : inBox R h = true) (hp : h.2.2 = 0) : dot3 (spK h) (spK h) ≠ 0 := by
  rw [sp_dot h hp]
  exact HalfBasis.k_nz R h hb

theorem sp_ge1 (R : Nat) (h : K3) (hb : inBox R h = true) (hp : h.2.2 = 0) :
    ratPos.nn (A (qI (dot3 (spK h) (spK h))) (N ratR.one)) :=
  int_ge1 _ (sq_sum_nat _) (sp_nz R h hb hp)

/-- The sum of the squares of the two coefficients of one mode. -/
def s2 (c : Nat → Q) : Q := A (M (c 0) (c 0)) (M (c 1) (c 1))

/-- **The two terms of one mode dominate their coefficients.** -/
theorem nq2_ge (R : Nat) (h : K3) (hb : inBox R h = true) (hp : h.2.2 = 0) (c : Nat → Q) :
    ratPos.nn (A (nq2 h c) (N (s2 c))) := by
  have h1 := sp_ge1 R h hb hp
  unfold nq2 s2
  generalize qI (dot3 (spK h) (spK h)) = E at h1 ⊢
  exact ModeBessel.nn_eq _ (M (A E (N ratR.one)) (A (M (c 0) (c 0)) (M (c 1) (c 1)))) (by lib_ring)
    (ratPos.nn_mul _ _ h1 (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))

/-- The squares of the first 2 |H| coefficients, grouped by modes. -/
def ssq2 : List K3 → (Nat → Q) → Q
  | [], _ => ratR.zero
  | _ :: t, c => A (s2 c) (ssq2 t (fun i => c (2 + i)))

/-- **The Gram sum is at least twice the squares of the coefficients.** -/
theorem gsum2_ge (R : Nat) : ∀ (H : List K3), (∀ h, h ∈ H → inBox R h = true ∧ h.2.2 = 0) → ∀ c : Nat → Q,
    ratPos.nn (A (gsum2 H c) (N (A (ssq2 H c) (ssq2 H c))))
  | [], _, _ => ModeBessel.nn_eq _ (M ratR.zero ratR.zero) (by
      show A ratR.zero (N (A ratR.zero ratR.zero)) = M ratR.zero ratR.zero
      lib_ring) (ratPos.nn_sq _)
  | h :: t, hb, c => by
    have p := nq2_ge R h (hb h (List.Mem.head _)).1 (hb h (List.Mem.head _)).2 c
    have q := gsum2_ge R t (fun h' hm => hb h' (List.Mem.tail _ hm)) (fun i => c (2 + i))
    show ratPos.nn (A (A (A (nq2 h c) (nq2 h c)) (gsum2 t (fun i => c (2 + i))))
      (N (A (A (s2 c) (ssq2 t (fun i => c (2 + i)))) (A (s2 c) (ssq2 t (fun i => c (2 + i)))))))
    generalize nq2 h c = X at p ⊢
    generalize s2 c = S at p ⊢
    generalize gsum2 t (fun i => c (2 + i)) = G at q ⊢
    generalize ssq2 t (fun i => c (2 + i)) = T at q ⊢
    exact ModeBessel.nn_eq _ (A (A (A X (N S)) (A X (N S))) (A G (N (A T T)))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ p p) q)

theorem sum_front2 (f : Nat → Q) (m : Nat) :
    sumQ f (2 + m) = A (A (f 0) (f 1)) (sumQ (fun i => f (2 + i)) m) := by
  rw [add_comm2 m]
  show sumQ f ((m + 1) + 1) = _
  rw [HalfSq.sum_front f (m + 1)]
  show A (f 0) (sumQ (fun i => f (i + 1)) (m + 1)) = _
  rw [HalfSq.sum_front (fun i => f (i + 1)) m]
  have e : sumQ (fun i => f (i + 1 + 1)) m = sumQ (fun i => f (2 + i)) m :=
    AcuteP.sum_congr' _ _ m (fun i _ => congrArg f (add_comm2 i).symm)
  show A (f 0) (A (f 1) (sumQ (fun i => f (i + 1 + 1)) m)) = _
  rw [e]
  generalize sumQ (fun i => f (2 + i)) m = S
  lib_ring

/-- **The grouped squares are the plain sum of squares.** -/
theorem ssq2_eq : ∀ (H : List K3) (c : Nat → Q), ssq2 H c = sumQ (fun i => M (c i) (c i)) (nb2 H)
  | [], _ => rfl
  | _ :: t, c => by
    show A (s2 c) (ssq2 t (fun i => c (2 + i))) = sumQ (fun i => M (c i) (c i)) (2 + nb2 t)
    rw [sum_front2, ssq2_eq t (fun i => c (2 + i))]
    all_goals rfl

/-- **The Gram sum is at least twice the sum of the squares of the coefficients.** -/
theorem gram2_ge (R : Nat) (H : List K3) (hb : ∀ h, h ∈ H → inBox R h = true ∧ h.2.2 = 0) (c : Nat → Q) :
    ratPos.nn (A (gsum2 H c) (N (A (sumQ (fun i => M (c i) (c i)) (nb2 H)) (sumQ (fun i => M (c i) (c i)) (nb2 H))))) := by
  rw [← ssq2_eq H c]
  exact gsum2_ge R H hb c

end Half2Norm

#print axioms Half2Norm.sp_dot
#print axioms Half2Norm.sp_nz
#print axioms Half2Norm.sp_ge1
#print axioms Half2Norm.nq2_ge
#print axioms Half2Norm.gsum2_ge
#print axioms Half2Norm.sum_front2
#print axioms Half2Norm.ssq2_eq
#print axioms Half2Norm.gram2_ge
