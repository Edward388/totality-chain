/-
  lib/Theta2Half.lean — T46 shared library (G936): the two half products on the θ₂ side (any commutative ring).

    half_even1    Π_{n<N}(1 + q^{2n+2}) = Σ_{a≤N} q^{a²+a}[N; a]_{q²}
    half_even0    Π_{n<N}(1 + q^{2n})   = Σ_{b≤N} q^{2tri b}[N; b]_{q²}       (2tri b = b² − b)
  (Their product is the Σ_{k∈ℤ} q^{k²+k} side — the first step toward the product formula for θ₂(Q) = Σ_{d odd} Q^{d²}.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MacMahon

namespace LibTheta2Half
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibMacMahon

variable {S : Type} (T : CRing S)

theorem half_even1 (q : S) (N : Nat) :
    prodF T (fun n => T.add T.one (pw T q (n + n + 2))) N
      = sum (toSemi T) (fun a => T.mul (T.mul (pw T q (a * a + a)) (gb T (T.mul q q) N a)) T.one) (rng (N + 1)) := by
  have e : ∀ n, T.add T.one (pw T q (n + n + 2)) = T.add T.one (T.mul (pw T (T.mul q q) n) (T.mul q q)) := by
    intro n
    rw [pw_sq T q n]
    show T.add T.one (T.mul (T.mul (pw T q (n + n)) q) q) = _
    lib_ring
  rw [prodF_ext T _ _ e N]
  have e2 := (P_eq_prodF T (T.mul q q) N (T.mul q q)).symm
  rw [e2, rothe]
  refine sum_ext (toSemi T) _ _ (fun a => ?_) _
  rw [pw_sq T q (tri a), pw_sq T q a]
  have ex : tri a + tri a + (a + a) = a * a + a := by
    rw [show tri a + tri a + (a + a) = (tri a + tri a + a) + a by lib_nat, tri_sq a]
  rw [← ex, pw_add' T q (tri a + tri a) (a + a)]; lib_ring

theorem half_even0 (q : S) (N : Nat) :
    prodF T (fun n => T.add T.one (pw T q (n + n))) N
      = sum (toSemi T) (fun b => T.mul (pw T q (tri b + tri b)) (gb T (T.mul q q) N b)) (rng (N + 1)) := by
  have e : ∀ n, T.add T.one (pw T q (n + n)) = T.add T.one (T.mul (pw T (T.mul q q) n) T.one) := by
    intro n; rw [pw_sq T q n]; lib_ring
  rw [prodF_ext T _ _ e N]
  have e2 := (P_eq_prodF T (T.mul q q) N T.one).symm
  rw [e2, rothe]
  refine sum_ext (toSemi T) _ _ (fun b => ?_) _
  rw [pw_sq T q (tri b), pw_one' T b]; lib_ring

end LibTheta2Half

#print axioms LibTheta2Half.half_even1
#print axioms LibTheta2Half.half_even0
