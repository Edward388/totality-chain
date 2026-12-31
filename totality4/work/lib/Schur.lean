/-
  lib/Schur.lean — T46 shared library (G851–G853): intertwiners from finite group averaging and Schur orthogonality.

  G a finite group (els lists each element exactly once: OneHotK), ρ σ : G → matrices (ι → ι → R; index lists la, lb), multiplicative.
    mm l A B                      matrix product (AB)_ij = Σ_{k∈l} A_ik B_kj
    mm_assoc                      (AB)C = A(BC)  (pointwise)
    inv_mul_rev                   (hg)⁻¹ h = g⁻¹
    avg_intertwine                if T_A = Σ_g ρ(g) A σ(g⁻¹) then ρ(h) T_A = T_A σ(h)
    schur_entry                   if the only intertwiner is 0 then Σ_g ρ(g)_ij σ(g⁻¹)_kl = 0
    schur_char                    under the same hypothesis Σ_g χ_ρ(g) χ_σ(g⁻¹) = 0
  Any commutative semiring (LibSemi.CSemi). Character version of agent3's 2I ⊂ SU(2) link integrals (ym/GroupAverage).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegSum

namespace LibSchur
open LibSum LibSemi LibGS LibLegSum

variable {R : Type} (K : CSemi R) {ι : Type}

def mm (l : List ι) (A B : ι → ι → R) (i j : ι) : R := sum K (fun k => K.mul (A i k) (B k j)) l

theorem mm_congr (l : List ι) (A A' B B' : ι → ι → R) (hA : ∀ i j, A i j = A' i j) (hB : ∀ i j, B i j = B' i j)
    (i j : ι) : mm K l A B i j = mm K l A' B' i j :=
  sum_ext K _ _ (fun k => by rw [hA, hB]) l

/-- **Associativity.** -/
theorem mm_assoc (la lb : List ι) (A B C : ι → ι → R) (i l : ι) :
    mm K la (mm K lb A B) C i l = mm K lb A (mm K la B C) i l := by
  show sum K (fun k => K.mul (sum K (fun j => K.mul (A i j) (B j k)) lb) (C k l)) la
    = sum K (fun j => K.mul (A i j) (sum K (fun k => K.mul (B j k) (C k l)) la)) lb
  have e1 : sum K (fun k => K.mul (sum K (fun j => K.mul (A i j) (B j k)) lb) (C k l)) la
      = sum K (fun k => sum K (fun j => K.mul (A i j) (K.mul (B j k) (C k l))) lb) la :=
    sum_ext K _ _ (fun k => by
      rw [sum_mul]; exact sum_ext K _ _ (fun j => K.mul_assoc _ _ _) lb) la
  rw [e1, sum_swap]
  exact sum_ext K _ _ (fun j => (mul_sum K (A i j) _ la).symm) lb

/-- Sums and matrix products: A (Σ_g B_g) = Σ_g A B_g. -/
theorem mm_sum_right {G : Type} (l : List ι) (els : List G) (A : ι → ι → R) (B : G → ι → ι → R) (i j : ι) :
    mm K l A (fun a b => sum K (fun g => B g a b) els) i j = sum K (fun g => mm K l A (B g) i j) els := by
  show sum K (fun k => K.mul (A i k) (sum K (fun g => B g k j) els)) l = _
  rw [sum_ext K _ _ (fun k => mul_sum K (A i k) _ els) l, sum_swap]
  rfl

theorem mm_sum_left {G : Type} (l : List ι) (els : List G) (A : G → ι → ι → R) (B : ι → ι → R) (i j : ι) :
    mm K l (fun a b => sum K (fun g => A g a b) els) B i j = sum K (fun g => mm K l (A g) B i j) els := by
  show sum K (fun k => K.mul (sum K (fun g => A g i k) els) (B k j)) l = _
  rw [sum_ext K _ _ (fun k => sum_mul K (B k j) _ els) l, sum_swap]
  rfl

section Group
variable {G : Type} (Gp : Grp G)

theorem inv_mul_rev (h g : G) : Gp.mul (Gp.inv (Gp.mul h g)) h = Gp.inv g :=
  calc Gp.mul (Gp.inv (Gp.mul h g)) h
      = Gp.mul (Gp.mul (Gp.inv (Gp.mul h g)) h) (Gp.mul g (Gp.inv g)) := by rw [Gp.mul_inv, Gp.mul_one]
    _ = Gp.mul (Gp.mul (Gp.mul (Gp.inv (Gp.mul h g)) h) g) (Gp.inv g) := (Gp.assoc _ _ _).symm
    _ = Gp.mul (Gp.mul (Gp.inv (Gp.mul h g)) (Gp.mul h g)) (Gp.inv g) := by rw [Gp.assoc (Gp.inv (Gp.mul h g)) h g]
    _ = Gp.inv g := by rw [Gp.inv_mul, Gp.one_mul]

variable [DecidableEq G] (els : List G) (hall : ∀ z, OneHotK K els z) (la lb : List ι)
  (ρ σ : G → ι → ι → R)
  (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K la (ρ g) (ρ h) i j)
  (hσ : ∀ g h i j, σ (Gp.mul g h) i j = mm K lb (σ g) (σ h) i j)

/-- Average: T_A = Σ_g ρ(g) A σ(g⁻¹). -/
def avg (A : ι → ι → R) (i l : ι) : R :=
  sum K (fun g => mm K la (ρ g) (mm K lb A (σ (Gp.inv g))) i l) els

include hall hρ hσ in
/-- **The average is an intertwiner.** ρ(h) T_A = T_A σ(h). -/
theorem avg_intertwine (A : ι → ι → R) (h : G) (i l : ι) :
    mm K la (ρ h) (avg K Gp els la lb ρ σ A) i l = mm K lb (avg K Gp els la lb ρ σ A) (σ h) i l := by
  unfold avg
  rw [mm_sum_right, mm_sum_left]
  have eL : ∀ g, mm K la (ρ h) (mm K la (ρ g) (mm K lb A (σ (Gp.inv g)))) i l
      = mm K la (ρ (Gp.mul h g)) (mm K lb A (σ (Gp.inv g))) i l := by
    intro g
    rw [← mm_assoc]
    exact mm_congr K la _ _ _ _ (fun a b => (hρ h g a b).symm) (fun _ _ => rfl) i l
  have eR : ∀ g, mm K lb (mm K la (ρ g) (mm K lb A (σ (Gp.inv g)))) (σ h) i l
      = mm K la (ρ g) (mm K lb A (σ (Gp.mul (Gp.inv g) h))) i l := by
    intro g
    rw [mm_assoc]
    refine mm_congr K la _ _ _ _ (fun _ _ => rfl) (fun a b => ?_) i l
    rw [mm_assoc]
    exact mm_congr K lb _ _ _ _ (fun _ _ => rfl) (fun c d => (hσ _ _ c d).symm) a b
  rw [sum_ext K _ _ eL els, sum_ext K _ _ eR els]
  have e2 := reindex_bij K els hall (Gp.mul h) (Gp.mul (Gp.inv h))
    (fun x => by rw [← Gp.assoc, Gp.mul_inv, Gp.one_mul]) (fun x => by rw [← Gp.assoc, Gp.inv_mul, Gp.one_mul])
    (fun g => mm K la (ρ g) (mm K lb A (σ (Gp.mul (Gp.inv g) h))) i l)
  rw [← e2]
  refine sum_ext K _ _ (fun g => ?_) els
  show _ = mm K la (ρ (Gp.mul h g)) (mm K lb A (σ (Gp.mul (Gp.inv (Gp.mul h g)) h))) i l
  rw [inv_mul_rev]

/-- Matrix unit E_jk. -/
def E (j k : ι) [DecidableEq ι] (a b : ι) : R := K.mul (indK K (decide (a = j))) (indK K (decide (b = k)))

theorem mm_E_right [DecidableEq ι] (l : List ι) (j k : ι) (hk : OneHotK K l k) (B : ι → ι → R) (a b : ι) :
    mm K l (E K j k) B a b = K.mul (indK K (decide (a = j))) (B k b) := by
  show sum K (fun c => K.mul (K.mul (indK K (decide (a = j))) (indK K (decide (c = k)))) (B c b)) l = _
  rw [sum_ext K _ _ (fun c => K.mul_assoc _ _ _) l, ← mul_sum, pickK K l k hk (fun c => B c b)]

theorem mm_ind_left [DecidableEq ι] (l : List ι) (j : ι) (hj : OneHotK K l j) (A : ι → ι → R) (c : ι → R) (i : ι) :
    sum K (fun a => K.mul (A i a) (K.mul (indK K (decide (a = j))) (c a))) l = K.mul (A i j) (c j) := by
  have : ∀ a, K.mul (A i a) (K.mul (indK K (decide (a = j))) (c a))
      = K.mul (indK K (decide (a = j))) (K.mul (A i a) (c a)) := by
    intro a
    rw [← K.mul_assoc, K.mul_comm (A i a), K.mul_assoc]
  rw [sum_ext K _ _ this l]
  exact pickK K l j hj (fun a => K.mul (A i a) (c a))

include hall hρ hσ in
/-- **Schur orthogonality of matrix entries.** If the only intertwiner is 0 then Σ_g ρ(g)_ij σ(g⁻¹)_kl = 0. -/
theorem schur_entry [DecidableEq ι]
    (only0 : ∀ T : ι → ι → R, (∀ h i l, mm K la (ρ h) T i l = mm K lb T (σ h) i l) → ∀ i l, T i l = K.zero)
    (i j k l : ι) (hj : OneHotK K la j) (hk : OneHotK K lb k) :
    sum K (fun g => K.mul (ρ g i j) (σ (Gp.inv g) k l)) els = K.zero := by
  have h0 := only0 (avg K Gp els la lb ρ σ (E K j k))
    (fun h a b => avg_intertwine K Gp els hall la lb ρ σ hρ hσ (E K j k) h a b) i l
  rw [← h0]
  unfold avg
  refine sum_ext K _ _ (fun g => ?_) els
  show _ = sum K (fun a => K.mul (ρ g i a) (mm K lb (E K j k) (σ (Gp.inv g)) a l)) la
  rw [sum_ext K _ _ (fun a => by rw [mm_E_right K lb j k hk]) la]
  exact (mm_ind_left K la j hj (ρ g) (fun _ => σ (Gp.inv g) k l) i).symm

/-- Character (trace). -/
def chr (l : List ι) (A : ι → ι → R) : R := sum K (fun a => A a a) l

include hall hρ hσ in
/-- **Orthogonality of characters.** If the only intertwiner is 0 then Σ_g χ_ρ(g) χ_σ(g⁻¹) = 0. -/
theorem schur_char [DecidableEq ι]
    (only0 : ∀ T : ι → ι → R, (∀ h i l, mm K la (ρ h) T i l = mm K lb T (σ h) i l) → ∀ i l, T i l = K.zero)
    (hla : ∀ j, j ∈ la → OneHotK K la j) (hlb : ∀ k, k ∈ lb → OneHotK K lb k) :
    sum K (fun g => K.mul (chr K la (ρ g)) (chr K lb (σ (Gp.inv g)))) els = K.zero := by
  have e1 : ∀ g, K.mul (chr K la (ρ g)) (chr K lb (σ (Gp.inv g)))
      = sum K (fun j => sum K (fun k => K.mul (ρ g j j) (σ (Gp.inv g) k k)) lb) la :=
    fun g => sum_mul_sum K _ _ la lb
  rw [sum_ext K _ _ e1 els, sum_swap]
  have e2 : ∀ j, j ∈ la → sum K (fun g => sum K (fun k => K.mul (ρ g j j) (σ (Gp.inv g) k k)) lb) els = K.zero := by
    intro j hj
    rw [sum_swap]
    have : ∀ k, k ∈ lb → sum K (fun g => K.mul (ρ g j j) (σ (Gp.inv g) k k)) els = K.zero :=
      fun k hk => schur_entry K Gp els hall la lb ρ σ hρ hσ only0 j j k k (hla j hj) (hlb k hk)
    rw [sum_ext_mem K _ _ lb this]
    exact sum_zero K lb
  rw [sum_ext_mem K _ _ la e2]
  exact sum_zero K la

end Group

end LibSchur

#print axioms LibSchur.mm_assoc
#print axioms LibSchur.inv_mul_rev
#print axioms LibSchur.avg_intertwine
#print axioms LibSchur.mm_E_right
#print axioms LibSchur.schur_entry
#print axioms LibSchur.schur_char

#print axioms LibSchur.mm_congr
#print axioms LibSchur.mm_sum_right
#print axioms LibSchur.mm_sum_left
#print axioms LibSchur.mm_ind_left
