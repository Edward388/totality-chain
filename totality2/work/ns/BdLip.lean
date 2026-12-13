/-
  ns/BdLip.lean — T37 goal NS-CN1c-9d (Lipschitz bounds without absolute values): the two-sided bound
  Bd x L (−L ≤ x ≤ L) is closed under sums and products, with the sign-free product rule
    2(LM − xy) = (L − x)(M + y) + (L + x)(M − y),   2(LM + xy) = (L − x)(M − y) + (L + x)(M + y);
  hence a quadratic form Q(c) = Σ_i Σ_j b_ij c_i c_j + Σ_i l_i c_i changes by at most
  δ (2ρ Σ_ij B_ij + Σ_i Bl_i) between two points of the box |c_i| ≤ ρ that differ by at most δ in each coordinate
  (b_ij, l_i bounded by B_ij, Bl_i). This is the neighbour hypothesis hP of ns/GridStepA for the dual coordinates.
    Bd, bd_add, bd_mul, bd_sum      the bound and its closure
    quadF, diff_id                  the quadratic form and Q(c) − Q(c') written with c − c'
    quad_lip                        the statement
  Lean 4 core plus ns/CNZero, ns/ScaleBack, ns/AcuteSum. Proofs by hand.
-/
import ns.CNZero
import ns.ScaleBack
import ns.AcuteSum

namespace BdLip
open LibRat LibRing GalerkinQ AcuteSum GalerkinCN

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- −L ≤ x ≤ L. -/
abbrev Bd (x L : Q) : Prop := ratPos.nn (A L (N x)) ∧ ratPos.nn (A L x)

theorem bd_add (x y L K : Q) (hx : Bd x L) (hy : Bd y K) : Bd (A x y) (A L K) := by
  have e1 : A (A L K) (N (A x y)) = A (A L (N x)) (A K (N y)) := by lib_ring
  have e2 : A (A L K) (A x y) = A (A L x) (A K y) := by lib_ring
  refine ⟨?_, ?_⟩
  · rw [e1]; exact ratPos.nn_add _ _ hx.1 hy.1
  · rw [e2]; exact ratPos.nn_add _ _ hx.2 hy.2

theorem half_nn : ratPos.nn halfQ := ScaleBack.nn_inv' (qI 2) ⟨2, rfl⟩

theorem half_two (W : Q) : M halfQ (M T2 W) = W := by
  have h : M T2 halfQ = ratR.one := CNZero.two_half
  have e : M halfQ (M T2 W) = M (M T2 halfQ) W := by lib_ring
  rw [e, h]
  lib_ring

/-- **Products of bounded quantities (L, K ≥ 0 not needed).** -/
theorem bd_mul (x y L K : Q) (hx : Bd x L) (hy : Bd y K) : Bd (M x y) (M L K) := by
  have e1 : A (M L K) (N (M x y)) = M halfQ (M T2 (A (M L K) (N (M x y)))) := (half_two _).symm
  have f1 : M T2 (A (M L K) (N (M x y))) = A (M (A L (N x)) (A K y)) (M (A L x) (A K (N y))) := by lib_ring
  have e2 : A (M L K) (M x y) = M halfQ (M T2 (A (M L K) (M x y))) := (half_two _).symm
  have f2 : M T2 (A (M L K) (M x y)) = A (M (A L (N x)) (A K (N y))) (M (A L x) (A K y)) := by lib_ring
  refine ⟨?_, ?_⟩
  · rw [e1, f1]
    exact ratPos.nn_mul _ _ half_nn
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hx.1 hy.2) (ratPos.nn_mul _ _ hx.2 hy.1))
  · rw [e2, f2]
    exact ratPos.nn_mul _ _ half_nn
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hx.1 hy.1) (ratPos.nn_mul _ _ hx.2 hy.2))

theorem bd_zero : Bd ratR.zero ratR.zero := by
  have e1 : A ratR.zero (N ratR.zero) = ratR.zero := by lib_ring
  have e2 : A ratR.zero ratR.zero = ratR.zero := by lib_ring
  exact ⟨by rw [e1]; exact ratPos.nn_zero, by rw [e2]; exact ratPos.nn_zero⟩

/-- **Sums of bounded terms.** -/
theorem bd_sum (f L : Nat → Q) : ∀ m : Nat, (∀ i, i < m → Bd (f i) (L i)) → Bd (sumQ f m) (sumQ L m)
  | 0, _ => bd_zero
  | m + 1, h =>
    bd_add _ _ _ _ (bd_sum f L m (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem bd_congr (x y L : Q) (e : x = y) (h : Bd x L) : Bd y L := by
  rw [← e]
  exact h

/-- The quadratic form Σ_i Σ_j b_ij c_i c_j + Σ_i l_i c_i. -/
def quadF (m : Nat) (b : Nat → Nat → Q) (l : Nat → Q) (c : Nat → Q) : Q :=
  A (sumQ (fun i => sumQ (fun j => M (b i j) (M (c i) (c j))) m) m) (sumQ (fun i => M (l i) (c i)) m)

theorem sum_sub (f g : Nat → Q) : ∀ m : Nat, A (sumQ f m) (N (sumQ g m)) = sumQ (fun i => A (f i) (N (g i))) m
  | 0 => by
    show A ratR.zero (N ratR.zero) = ratR.zero
    lib_ring
  | m + 1 => by
    show A (A (sumQ f m) (f m)) (N (A (sumQ g m) (g m))) = A (sumQ (fun i => A (f i) (N (g i))) m) (A (f m) (N (g m)))
    rw [← sum_sub f g m]
    lib_ring

theorem sum_congr (f g : Nat → Q) (h : ∀ i, f i = g i) : ∀ m : Nat, sumQ f m = sumQ g m
  | 0 => rfl
  | m + 1 => by
    show A (sumQ f m) (f m) = A (sumQ g m) (g m)
    rw [sum_congr f g h m, h m]

theorem term_id (b ci cj di dj : Q) :
    A (M b (M ci cj)) (N (M b (M di dj)))
      = A (M (M b (A ci (N di))) cj) (M (M b di) (A cj (N dj))) := by
  lib_ring

theorem lin_id (l ci di : Q) : A (M l ci) (N (M l di)) = M l (A ci (N di)) := by
  lib_ring

/-- **Q(c) − Q(c') written with the differences c − c'.** -/
theorem diff_id (m : Nat) (b : Nat → Nat → Q) (l c d : Nat → Q) :
    A (quadF m b l c) (N (quadF m b l d))
      = A (sumQ (fun i => sumQ (fun j =>
            A (M (M (b i j) (A (c i) (N (d i)))) (c j)) (M (M (b i j) (d i)) (A (c j) (N (d j))))) m) m)
        (sumQ (fun i => M (l i) (A (c i) (N (d i)))) m) := by
  have e : A (quadF m b l c) (N (quadF m b l d))
      = A (A (sumQ (fun i => sumQ (fun j => M (b i j) (M (c i) (c j))) m) m)
            (N (sumQ (fun i => sumQ (fun j => M (b i j) (M (d i) (d j))) m) m)))
          (A (sumQ (fun i => M (l i) (c i)) m) (N (sumQ (fun i => M (l i) (d i)) m))) := by
    show A (A (sumQ (fun i => sumQ (fun j => M (b i j) (M (c i) (c j))) m) m) (sumQ (fun i => M (l i) (c i)) m))
        (N (A (sumQ (fun i => sumQ (fun j => M (b i j) (M (d i) (d j))) m) m) (sumQ (fun i => M (l i) (d i)) m))) = _
    generalize sumQ (fun i => sumQ (fun j => M (b i j) (M (c i) (c j))) m) m = P
    generalize sumQ (fun i => M (l i) (c i)) m = R
    generalize sumQ (fun i => sumQ (fun j => M (b i j) (M (d i) (d j))) m) m = P'
    generalize sumQ (fun i => M (l i) (d i)) m = R'
    lib_ring
  rw [e, sum_sub, sum_sub]
  congr 1
  · exact sum_congr _ _ (fun i => (sum_sub _ _ m).trans (sum_congr _ _ (fun j => term_id _ _ _ _ _) m)) m
  · exact sum_congr _ _ (fun i => lin_id _ _ _) m

/-- **A quadratic form is Lipschitz on the box.** -/
theorem quad_lip (m : Nat) (b : Nat → Nat → Q) (l c d : Nat → Q) (B : Nat → Nat → Q) (Bl : Nat → Q) (ρ δ : Q)
    (hb : ∀ i j, i < m → j < m → Bd (b i j) (B i j)) (hl : ∀ i, i < m → Bd (l i) (Bl i))
    (hc : ∀ i, i < m → Bd (c i) ρ) (hd : ∀ i, i < m → Bd (d i) ρ) (hδ : ∀ i, i < m → Bd (A (c i) (N (d i))) δ) :
    Bd (A (quadF m b l c) (N (quadF m b l d)))
      (A (sumQ (fun i => sumQ (fun j => A (M (M (B i j) δ) ρ) (M (M (B i j) ρ) δ)) m) m)
        (sumQ (fun i => M (Bl i) δ) m)) := by
  rw [diff_id]
  apply bd_add
  · apply bd_sum
    intro i hi
    apply bd_sum
    intro j hj
    exact bd_add _ _ _ _ (bd_mul _ _ _ _ (bd_mul _ _ _ _ (hb i j hi hj) (hδ i hi)) (hc j hj))
      (bd_mul _ _ _ _ (bd_mul _ _ _ _ (hb i j hi hj) (hd i hi)) (hδ j hj))
  · apply bd_sum
    intro i hi
    exact bd_mul _ _ _ _ (hl i hi) (hδ i hi)

end BdLip

#print axioms BdLip.Bd
#print axioms BdLip.bd_add
#print axioms BdLip.half_nn
#print axioms BdLip.half_two
#print axioms BdLip.bd_mul
#print axioms BdLip.bd_zero
#print axioms BdLip.bd_sum
#print axioms BdLip.bd_congr
#print axioms BdLip.quadF
#print axioms BdLip.sum_sub
#print axioms BdLip.sum_congr
#print axioms BdLip.term_id
#print axioms BdLip.lin_id
#print axioms BdLip.diff_id
#print axioms BdLip.quad_lip
