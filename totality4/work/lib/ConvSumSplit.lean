/-
  lib/ConvSumSplit.lean — T46 shared library: the partial sums of a Cauchy product split by rows
  (commutative ring).
    conv_sum_step           Σ_{T<n+1} conv c h T = c_0 Σ_{j<n+1} h_j + Σ_{T<n} conv (c ∘ succ) h T
    rows c h n              Σ_{i<n} c_i Σ_{j<n−i} h_j   (by rows c h (n+1) = c_0 Σ_{j<n+1} h_j + rows (c ∘ succ) h n)
    conv_sum_rows           Σ_{T<n} conv c h T = rows c h n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvAnti
import lib.SConvPoly

namespace LibConvSumSplit
open DetChain LibRing LibConvAnti LibSConvPoly

variable {R : Type} (K : CRing R)

theorem conv_sum_step (c h : Nat → R) : ∀ n,
    fsum K (conv K c h) (n + 1) = K.add (K.mul (c 0) (fsum K h (n + 1))) (fsum K (conv K (fun i => c (i + 1)) h) n)
  | 0 => by
    show K.add K.zero (K.mul (c 0) (h 0)) = K.add (K.mul (c 0) (K.add K.zero (h 0))) K.zero
    lib_ring
  | n + 1 => by
    show K.add (fsum K (conv K c h) (n + 1)) (K.add (K.mul (c 0) (h (n + 1))) (conv K (fun i => c (i + 1)) h n))
      = K.add (K.mul (c 0) (K.add (fsum K h (n + 1)) (h (n + 1))))
          (K.add (fsum K (conv K (fun i => c (i + 1)) h) n) (conv K (fun i => c (i + 1)) h n))
    rw [conv_sum_step c h n]; lib_ring

def rows (h : Nat → R) : (Nat → R) → Nat → R
  | _, 0 => K.zero
  | c, n + 1 => K.add (K.mul (c 0) (fsum K h (n + 1))) (rows h (fun i => c (i + 1)) n)

/-- **Row decomposition of the Cauchy-product partial sums.** -/
theorem conv_sum_rows (h : Nat → R) : ∀ n (c : Nat → R), fsum K (conv K c h) n = rows K h c n
  | 0, _ => rfl
  | n + 1, c => by
    rw [conv_sum_step K c h n, conv_sum_rows h n (fun i => c (i + 1))]
    rfl

end LibConvSumSplit

#print axioms LibConvSumSplit.conv_sum_step
#print axioms LibConvSumSplit.conv_sum_rows
