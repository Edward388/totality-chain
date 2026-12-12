/-
  lib/RowsTail.lean — T46 shared library: product of partial sums = Cauchy-product partial sums + a tail
  (commutative ring; bounds in an ordered field, 1 ≠ 0).
    fsum_front              Σ_{i<n+1} c_i = c_0 + Σ_{i<n} c_{i+1}
    tr c h n                tr c h 0 = 0, tr c h (n+1) = (Σ_{i<n} c_{i+1}) h_n + tr (c ∘ succ) h n
    prod_rows_tr            (Σ_{i<n} c_i)(Σ_{j<n} h_j) = rows c h n + tr c h n
    prod_conv_tr            (Σ c)(Σ h) = Σ_{T<n} conv c h T + tr c h n
    tr_bound                |c_i| ≤ A_i, |h_j| ≤ B_j ⇒ |tr c h n| ≤ tr A B n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvSumSplit
import lib.SinCosLip

namespace LibRowsTail
open DetChain LibRing LibCS LibGron LibCauchy LibConvAnti LibSConvPoly LibConvSumSplit

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem fsum_front (c : Nat → R) : ∀ n, fsum K c (n + 1) = K.add (c 0) (fsum K (fun i => c (i + 1)) n)
  | 0 => by show K.add K.zero (c 0) = K.add (c 0) K.zero; lib_ring
  | n + 1 => by
    show K.add (fsum K c (n + 1)) (c (n + 1)) = K.add (c 0) (K.add (fsum K (fun i => c (i + 1)) n) (c (n + 1)))
    rw [fsum_front c n]; lib_ring

def tr (h : Nat → R) : (Nat → R) → Nat → R
  | _, 0 => K.zero
  | c, n + 1 => K.add (K.mul (fsum K (fun i => c (i + 1)) n) (h n)) (tr h (fun i => c (i + 1)) n)

/-- **Product of partial sums = row sums + tail.** -/
theorem prod_rows_tr (h : Nat → R) : ∀ n (c : Nat → R),
    K.mul (fsum K c n) (fsum K h n) = K.add (rows K h c n) (tr K h c n)
  | 0, _ => by show K.mul K.zero K.zero = K.add K.zero K.zero; lib_ring
  | n + 1, c => by
    have ih := prod_rows_tr h n (fun i => c (i + 1))
    rw [fsum_front K c n]
    show K.mul (K.add (c 0) (fsum K (fun i => c (i + 1)) n)) (K.add (fsum K h n) (h n))
      = K.add (K.add (K.mul (c 0) (K.add (fsum K h n) (h n))) (rows K h (fun i => c (i + 1)) n))
          (K.add (K.mul (fsum K (fun i => c (i + 1)) n) (h n)) (tr K h (fun i => c (i + 1)) n))
    lib_lc K [ih] [K.one]

theorem prod_conv_tr (c h : Nat → R) (n : Nat) :
    K.mul (fsum K c n) (fsum K h n) = K.add (fsum K (conv K c h) n) (tr K h c n) := by
  rw [conv_sum_rows K h n c]; exact prod_rows_tr K h n c

include F h10 in
/-- **Majorants bound the tail.** -/
theorem tr_bound (h B : Nat → R) (hb : ∀ j, Close K P (B j) (h j) K.zero) : ∀ n (c A : Nat → R),
    (∀ i, Close K P (A i) (c i) K.zero) → Close K P (tr K B A n) (tr K h c n) K.zero
  | 0, _, _, _ => close_refl K P P.nn_zero K.zero
  | n + 1, c, A, ha => by
    have s := LibSinCosSeries.fsum_close K P (fun i => c (i + 1)) (fun i => A (i + 1)) (fun i => ha (i + 1)) n
    have c1 := close_add K P (close_mul K P F h10 s (hb n)) (tr_bound h B hb n (fun i => c (i + 1)) (fun i => A (i + 1)) (fun i => ha (i + 1)))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at c1
    exact c1

end LibRowsTail

#print axioms LibRowsTail.fsum_front
#print axioms LibRowsTail.prod_rows_tr
#print axioms LibRowsTail.prod_conv_tr
#print axioms LibRowsTail.tr_bound
