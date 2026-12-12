/-
  lib/LinkAvg.lean — T46 shared library (G881–G884): finite-group link averages (any commutative semiring, LibSchur.mm).

  Adds right invariance and link elimination to the lib version of agent3 ym/GroupAverage (YMChain sums, commutative ring).
    M g-sum         M_ij = Σ_g ρ(g)_ij
    link_left      ρ(h)M = M            link_right   Mρ(h) = M
    link_idem      MM = |G|·M
    link_zero      no invariant vectors ⇒ M = 0;  chr_sum_zero: Σ_g χ(g) = 0
    link_kill      Σ_g Σ_h F(h)·ρ(g)_ij = (Σ_h F h)·M_ij, so a single nontrivial irreducible link gives 0  (finite-group version of S2b-gap)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GroupConv

namespace LibLinkAvg
open LibSum LibSemi LibGS LibLegSum LibSchur LibGroupConv

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) [DecidableEq G] (els : List G)
  (hall : ∀ z, OneHotK K els z) {ι : Type} (l : List ι) (ρ : G → ι → ι → R)
  (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K l (ρ g) (ρ h) i j)

def M (i j : ι) : R := sum K (fun g => ρ g i j) els

include hall hρ in
/-- **Left invariance.** ρ(h)M = M. -/
theorem link_left (h : G) (i j : ι) : mm K l (ρ h) (M K els ρ) i j = M K els ρ i j := by
  show sum K (fun k => K.mul (ρ h i k) (sum K (fun g => ρ g k j) els)) l = _
  rw [sum_ext K _ _ (fun k => mul_sum K (ρ h i k) _ els) l, sum_swap]
  rw [sum_ext K (fun g => sum K (fun a => K.mul (ρ h i a) (ρ g a j)) l) (fun g => ρ (Gp.mul h g) i j)
    (fun g => (hρ h g i j).symm) els]
  exact haar_left K Gp els hall h (fun g => ρ g i j)

include hall hρ in
/-- **Right invariance.** Mρ(h) = M. -/
theorem link_right (h : G) (i j : ι) : mm K l (M K els ρ) (ρ h) i j = M K els ρ i j := by
  show sum K (fun k => K.mul (sum K (fun g => ρ g i k) els) (ρ h k j)) l = _
  rw [sum_ext K _ _ (fun k => sum_mul K (ρ h k j) _ els) l, sum_swap]
  rw [sum_ext K (fun g => sum K (fun a => K.mul (ρ g i a) (ρ h a j)) l) (fun g => ρ (Gp.mul g h) i j)
    (fun g => (hρ g h i j).symm) els]
  exact haar_right K Gp els hall h (fun g => ρ g i j)

include hall hρ in
/-- **Idempotence.** MM = |G|·M. -/
theorem link_idem (i j : ι) :
    mm K l (M K els ρ) (M K els ρ) i j = K.mul (sum K (fun _ => K.one) els) (M K els ρ i j) := by
  show sum K (fun k => K.mul (sum K (fun g => ρ g i k) els) (M K els ρ k j)) l = _
  rw [sum_ext K _ _ (fun k => sum_mul K (M K els ρ k j) _ els) l, sum_swap]
  rw [sum_ext K (fun g => sum K (fun a => K.mul (ρ g i a) (M K els ρ a j)) l) (fun _ => M K els ρ i j)
    (fun g => link_left K Gp els hall l ρ hρ g i j) els]
  rw [sum_mul]
  exact sum_ext K _ _ (fun _ => (K.one_mul _).symm) els

include hall hρ in
/-- **With no invariant vectors the link integral is 0.** -/
theorem link_zero (noinv : ∀ c : ι → R, (∀ h i, sum K (fun k => K.mul (ρ h i k) (c k)) l = c i) → ∀ i, c i = K.zero)
    (i j : ι) : M K els ρ i j = K.zero :=
  noinv (fun k => M K els ρ k j) (fun h i' => link_left K Gp els hall l ρ hρ h i' j) i

include hall hρ in
/-- Σ_g χ(g) = 0. -/
theorem chr_sum_zero (noinv : ∀ c : ι → R, (∀ h i, sum K (fun k => K.mul (ρ h i k) (c k)) l = c i) → ∀ i, c i = K.zero) :
    sum K (fun g => chr K l (ρ g)) els = K.zero := by
  show sum K (fun g => sum K (fun a => ρ g a a) l) els = K.zero
  rw [sum_swap, sum_ext K (fun a => sum K (fun g => ρ g a a) els) (fun _ => K.zero)
    (fun a => link_zero K Gp els hall l ρ hρ noinv a a) l]
  exact sum_zero K l

omit [DecidableEq G] in
/-- **Eliminating a single link.** -/
theorem link_kill {H : Type} (hs : List H) (F : H → R) (i j : ι) :
    sum K (fun g => sum K (fun h => K.mul (F h) (ρ g i j)) hs) els = K.mul (sum K F hs) (M K els ρ i j) := by
  show _ = K.mul (sum K F hs) (sum K (fun g => ρ g i j) els)
  rw [mul_sum]
  exact sum_ext K _ _ (fun g => (sum_mul K (ρ g i j) F hs).symm) els

end LibLinkAvg

#print axioms LibLinkAvg.link_left
#print axioms LibLinkAvg.link_right
#print axioms LibLinkAvg.link_idem
#print axioms LibLinkAvg.link_zero
#print axioms LibLinkAvg.chr_sum_zero
#print axioms LibLinkAvg.link_kill
