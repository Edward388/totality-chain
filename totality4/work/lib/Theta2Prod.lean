/-
  lib/Theta2Prod.lean — T46 shared library (G937): diagonal expansion of the θ₂-side product (any commutative ring).

    corr2 N j     Σ_{a≤N} q^{a²+a+2tri(a+j)}[N; a+j][N; a]        (= q^{−j}·corr_{N,j}, subtraction-free form)
    corr2_shift   q^j·corr2_{N,j} = corr_{N,j}
    prod_theta2   Π_{n<N}(1+q^{2n+2})·Π_{n<N}(1+q^{2n}) = Σ_{k≤N} q^k corr_{N,k} + Σ_{k≤N} corr2_{N,k+1}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta2Half
import lib.JTPTrunc
import lib.DiagSum

namespace LibTheta2Prod
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibMacMahon LibJTPTrunc LibDiagSum LibTheta2Half

variable {S : Type} (T : CRing S)

def corr2 (q : S) (N j : Nat) : S :=
  sum (toSemi T) (fun a => T.mul (pw T q (a * a + a + (tri (a + j) + tri (a + j))))
    (T.mul (gb T (T.mul q q) N (a + j)) (gb T (T.mul q q) N a))) (rng (N + 1))

theorem exp_shift (a j : Nat) : j + (a * a + a + (tri (a + j) + tri (a + j))) = (a + j) * (a + j) + a * a := by
  have h := tri_sq (a + j)
  rw [← h]; lib_nat

theorem corr2_shift (q : S) (N j : Nat) : T.mul (pw T q j) (corr2 T q N j) = corr T q N j := by
  unfold corr2 corr
  refine (mul_sum (toSemi T) _ _ _).trans (sum_ext (toSemi T) _ _ (fun a => ?_) _)
  show T.mul (pw T q j) (T.mul (pw T q (a * a + a + (tri (a + j) + tri (a + j)))) _) = _
  rw [← T.mul_assoc, ← pw_add', exp_shift]

theorem exp_diag1 (b k : Nat) : (b + k) * (b + k) + (b + k) + (tri b + tri b) = k + ((b + k) * (b + k) + b * b) := by
  have h := tri_sq b
  rw [← h]; lib_nat

/-- **Diagonal expansion of the θ₂-side product.** -/
theorem prod_theta2 (q : S) (N : Nat) :
    T.mul (prodF T (fun n => T.add T.one (pw T q (n + n + 2))) N) (prodF T (fun n => T.add T.one (pw T q (n + n))) N)
      = T.add (sum (toSemi T) (fun k => T.mul (pw T q k) (corr T q N k)) (rng (N + 1)))
          (sum (toSemi T) (fun k => corr2 T q N (k + 1)) (rng (N + 1))) := by
  rw [half_even1, half_even0]
  refine (sum_mul_sum (toSemi T) _ _ _ _).trans ?_
  let F : Nat → Nat → S := fun a b => T.mul (T.mul (T.mul (pw T q (a * a + a)) (gb T (T.mul q q) N a)) T.one)
    (T.mul (pw T q (tri b + tri b)) (gb T (T.mul q q) N b))
  have hA : ∀ a b, N + 1 ≤ a → F a b = T.zero := by
    intro a b h; show T.mul (T.mul (T.mul _ (gb T (T.mul q q) N a)) _) _ = _; rw [gb_above T _ N a h]; lib_ring
  have hB : ∀ a b, N + 1 ≤ b → F a b = T.zero := by
    intro a b h; show T.mul _ (T.mul _ (gb T (T.mul q q) N b)) = _; rw [gb_above T _ N b h]; lib_ring
  refine (diag_split T F (N + 1) hA hB).trans ?_
  have h1 : sum (toSemi T) (fun k => sum (toSemi T) (fun b => F (b + k) b) (rng (N + 1))) (rng (N + 1))
      = sum (toSemi T) (fun k => T.mul (pw T q k) (corr T q N k)) (rng (N + 1)) := by
    refine sum_ext (toSemi T) _ _ (fun k => ?_) _
    unfold corr
    refine Eq.trans ?_ (mul_sum (toSemi T) _ _ _).symm
    refine sum_ext (toSemi T) _ _ (fun b => ?_) _
    show T.mul (T.mul (T.mul (pw T q ((b + k) * (b + k) + (b + k))) (gb T (T.mul q q) N (b + k))) T.one)
        (T.mul (pw T q (tri b + tri b)) (gb T (T.mul q q) N b))
      = T.mul (pw T q k) (T.mul (pw T q ((b + k) * (b + k) + b * b)) (T.mul (gb T (T.mul q q) N (b + k)) (gb T (T.mul q q) N b)))
    have e : T.mul (pw T q ((b + k) * (b + k) + (b + k))) (pw T q (tri b + tri b)) = T.mul (pw T q k) (pw T q ((b + k) * (b + k) + b * b)) := by
      rw [← pw_add', ← pw_add', exp_diag1]
    generalize gb T (T.mul q q) N (b + k) = g1
    generalize gb T (T.mul q q) N b = g2
    have e2 : T.mul (T.mul (T.mul (pw T q ((b + k) * (b + k) + (b + k))) g1) T.one) (T.mul (pw T q (tri b + tri b)) g2)
        = T.mul (T.mul (pw T q ((b + k) * (b + k) + (b + k))) (pw T q (tri b + tri b))) (T.mul g1 g2) := by lib_ring
    rw [e2, e]; lib_ring
  have h2 : sum (toSemi T) (fun k => sum (toSemi T) (fun a => F a (a + k + 1)) (rng (N + 1))) (rng (N + 1))
      = sum (toSemi T) (fun k => corr2 T q N (k + 1)) (rng (N + 1)) := by
    refine sum_ext (toSemi T) _ _ (fun k => ?_) _
    unfold corr2
    refine sum_ext (toSemi T) _ _ (fun a => ?_) _
    show T.mul (T.mul (T.mul (pw T q (a * a + a)) (gb T (T.mul q q) N a)) T.one)
        (T.mul (pw T q (tri (a + (k + 1)) + tri (a + (k + 1)))) (gb T (T.mul q q) N (a + (k + 1))))
      = T.mul (pw T q (a * a + a + (tri (a + (k + 1)) + tri (a + (k + 1))))) (T.mul (gb T (T.mul q q) N (a + (k + 1))) (gb T (T.mul q q) N a))
    rw [pw_add' T q (a * a + a)]; lib_ring
  rw [h1, h2]

end LibTheta2Prod

#print axioms LibTheta2Prod.corr2_shift
#print axioms LibTheta2Prod.prod_theta2

#print axioms LibTheta2Prod.exp_shift
#print axioms LibTheta2Prod.exp_diag1
