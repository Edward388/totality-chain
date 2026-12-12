/-
  lib/MaclaurinAll.lean — T46 shared library: Maclaurin's inequalities for every n (positive entries, ordered ring).

    maclaurin_all   a_k = k!(n−k)! e_k:  n!·a_{k+1}^k ≤ a_k^{k+1}      (E_k^{1/k} ≥ E_{k+1}^{1/(k+1)})
    e1_all          a_0^k a_{k+1} ≤ a_1^{k+1}                         (E_{k+1} ≤ E_1^{k+1})
  From NewtonAll.newton_all with MaclaurinN.maclaurin_of_newton and LCRatio.lc_e1. Lean 4 core only, no axioms.
-/
import lib.NewtonAll
import lib.LCRatio

namespace LibMaclaurinAll
open DetChain LibRing YMChain LibNewtonRev LibMaclaurinN LibLCRatio LibNewtonAll

variable {R : Type} (K : CRing R) (O : ORing K)

/-- **Maclaurin's inequalities, every n.** -/
theorem maclaurin_all (h10 : K.one ≠ K.zero) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ x ≠ K.zero) :
    ∀ k, k + 1 ≤ l.length → O.le (K.mul (aseq K l 0) (pw K (aseq K l (k + 1)) k)) (pw K (aseq K l k) (k + 1)) :=
  maclaurin_of_newton K O h10 l hx (fun a b hab => newton_all K O h10 a b l hab)

/-- **E_{k+1} ≤ E_1^{k+1}, every n.** -/
theorem e1_all (h10 : K.one ≠ K.zero) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ x ≠ K.zero) :
    ∀ k, k + 1 ≤ l.length → O.le (K.mul (pw K (aseq K l 0) k) (aseq K l (k + 1))) (pw K (aseq K l 1) (k + 1)) := by
  apply lc_e1 K O (aseq K l) l.length
  · intro k hk
    have f1 := fct_pos K O h10 k
    have f2 := fct_pos K O h10 (l.length - k)
    have f3 := esym_pos K O h10 l hx k hk
    exact ⟨O.mul_nonneg _ _ (O.mul_nonneg _ _ f1.1 f2.1) f3.1, mul_ne K O _ _ (mul_ne K O _ _ f1.2 f2.2) f3.2⟩
  · intro k hk
    obtain ⟨c, hc⟩ := LibNatSub.le_ex hk
    exact lc_step K O l k c hc (newton_all K O h10 k (c + 1) l (hc.trans (Nat.succ_add (k + 1) c)))

end LibMaclaurinAll

#print axioms LibMaclaurinAll.maclaurin_all
#print axioms LibMaclaurinAll.e1_all
