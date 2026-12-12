/-
  lib/FpCount.lean — T46 shared library (G1825–G1829): counting ℓ-th power residues in 𝔽_p
  (p = k m + 1 prime, k m = ℓE, ℓ = n + 2), via LibFpData.fpData and LibSymCount.

    fp_ker_list     exactly E nonzero x with x^E = 1, and they are the nonzero ℓ-th powers
    fp_fiber_list   for w ∈ 𝔽_p with w^ℓ = 1: exactly E nonzero x with x^E = w^j
    fp_roots_list   the ℓ-th roots of unity of 𝔽_p are w^0, …, w^(ℓ−1)
    fp_cube_count   p = 3E + 1: exactly E nonzero cubes
  (G1825 is LibFpData.fpData.)  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymCount
import lib.FpData

namespace LibFpCount
open DetChain LibRing LibMod LibZp LibEulerCrit LibPoly

variable (m n : Nat) (hp : Prime1 (k m)) (E : Nat) (hE : k m = (n + 2) * E)

include hp hE in
theorem fpU : (LibKumUnits.erase (LibFpData.fpData m hp).dec (LibFpData.fpData m hp).K.zero (LibFpData.fpData m hp).els).length
    = (n + 2) * E := by rw [LibFpData.fpData_U]; exact hE

include hp hE in
/-- **Exactly E nonzero ℓ-th power residues mod p.** -/
theorem fp_ker_list : ∃ L : List (ZN (k m)), Dist L ∧ L.length = E ∧
    ∀ x, x ∈ L ↔ (x ≠ (znR (k m)).zero ∧ ∃ y, x = pw (znR (k m)) y (n + 2)) := by
  obtain ⟨L, hd, hl, hm⟩ := LibSymCount.ker_list (LibFpData.fpData m hp) n E (fpU m n hp E hE)
  refine ⟨L, hd, hl, fun x => ⟨fun h => ?_, fun ⟨hx, h⟩ => ?_⟩⟩
  · obtain ⟨hx, e⟩ := (hm x).1 h
    exact ⟨hx, (LibSymCrit.sym_triv_crit (LibFpData.fpData m hp) n E (fpU m n hp E hE) x hx).1 e⟩
  · exact (hm x).2 ⟨hx, (LibSymCrit.sym_triv_crit (LibFpData.fpData m hp) n E (fpU m n hp E hE) x hx).2 h⟩

include hp hE in
theorem fp_fiber_list (w : ZN (k m)) (hw : pw (znR (k m)) w (n + 2) = (znR (k m)).one) (j : Nat) :
    ∃ L : List (ZN (k m)), Dist L ∧ L.length = E ∧
      ∀ x, x ∈ L ↔ (x ≠ (znR (k m)).zero ∧ pw (znR (k m)) x E = pw (znR (k m)) w j) :=
  LibSymCount.fiber_list (LibFpData.fpData m hp) n E (fpU m n hp E hE) w hw j

include hp in
theorem fp_roots_list (w : ZN (k m)) (hw : pw (znR (k m)) w (n + 2) = (znR (k m)).one)
    (ho : ∀ i, 0 < i → i < n + 2 → pw (znR (k m)) w i ≠ (znR (k m)).one) :
    Dist ((LibSum.rng (n + 2)).map (pw (znR (k m)) w)) ∧ ((LibSum.rng (n + 2)).map (pw (znR (k m)) w)).length = n + 2 ∧
      ∀ y, y ∈ (LibSum.rng (n + 2)).map (pw (znR (k m)) w) ↔ pw (znR (k m)) y (n + 2) = (znR (k m)).one :=
  LibSymCount.roots_list (LibFpData.fpData m hp) n w hw ho

include hp in
/-- **p = 3E + 1: exactly E nonzero cubes.** -/
theorem fp_cube_count (hE3 : k m = 3 * E) : ∃ L : List (ZN (k m)), Dist L ∧ L.length = E ∧
    ∀ x, x ∈ L ↔ (x ≠ (znR (k m)).zero ∧ ∃ y, x = pw (znR (k m)) y 3) :=
  fp_ker_list m 1 hp E hE3

end LibFpCount

#print axioms LibFpCount.fpU
#print axioms LibFpCount.fp_ker_list
#print axioms LibFpCount.fp_fiber_list
#print axioms LibFpCount.fp_roots_list
#print axioms LibFpCount.fp_cube_count
