/-
  lib/BinomSums.lean — T46 shared library, cycle 285: row sums of Pascal's triangle (commutative ring).

    row_sum      Σ_{k ≤ n} C(n,k) = 2^n
    alt_row      n ≥ 1 ⇒ Σ_{k ≤ n} (−1)^k C(n,k) = 0
    even_odd     Σ_{k ≤ n} (1 + (−1)^k) C(n,k) = 2^n   (n ≥ 1; twice the sum over even k)
  (LibBinom.binom at a = b = 1 and a = −1.)
  Lean 4 core only, no axioms.
-/
import lib.Binom
import lib.Fermat

namespace LibBinomSums
open DetChain LibRing LibSum LibSemi LibBinom

variable {R : Type} (K : CRing R)

theorem row_sum (n : Nat) :
    sum (toSemi K) (fun k => castN K (C n k)) (rng (n + 1)) = pw K (castN K 2) n := by
  rw [show castN K 2 = K.add K.one K.one by lib_ring, binom K K.one K.one n]
  apply sum_ext (toSemi K); intro k
  unfold LibBinom.T; rw [LibFermat.pw_one, LibFermat.pw_one]; lib_ring

theorem alt_row (n : Nat) :
    sum (toSemi K) (fun k => K.mul (pw K (K.neg K.one) k) (castN K (C (n + 1) k))) (rng (n + 2)) = K.zero := by
  have h := binom K (K.neg K.one) K.one (n + 1)
  rw [show K.add (K.neg K.one) K.one = K.zero by lib_ring,
    show pw K K.zero (n + 1) = K.zero from (show K.mul (pw K K.zero n) K.zero = K.zero by lib_ring)] at h
  rw [h]
  apply sum_ext (toSemi K); intro k
  unfold LibBinom.T; rw [LibFermat.pw_one]; lib_ring

theorem even_odd (n : Nat) :
    sum (toSemi K) (fun k => K.mul (K.add K.one (pw K (K.neg K.one) k)) (castN K (C (n + 1) k))) (rng (n + 2))
      = pw K (castN K 2) (n + 1) := by
  rw [← row_sum K (n + 1)]
  have e : ∀ k, K.mul (K.add K.one (pw K (K.neg K.one) k)) (castN K (C (n + 1) k))
      = K.add (castN K (C (n + 1) k)) (K.mul (pw K (K.neg K.one) k) (castN K (C (n + 1) k))) := fun k => by lib_ring
  rw [sum_ext (toSemi K) _ _ e, show sum (toSemi K) (fun a => K.add (castN K (C (n + 1) a)) (K.mul (pw K (K.neg K.one) a) (castN K (C (n + 1) a)))) (rng (n + 2)) = K.add (sum (toSemi K) (fun a => castN K (C (n + 1) a)) (rng (n + 2))) (sum (toSemi K) (fun a => K.mul (pw K (K.neg K.one) a) (castN K (C (n + 1) a))) (rng (n + 2))) from sum_add (toSemi K) _ _ _]
  show K.add _ (sum (toSemi K) (fun k => K.mul (pw K (K.neg K.one) k) (castN K (C (n + 1) k))) (rng (n + 2))) = _
  rw [alt_row]
  show K.add (sum (toSemi K) (fun a => castN K (C (n + 1) a)) (rng (n + 1 + 1))) K.zero
    = sum (toSemi K) (fun k => castN K (C (n + 1) k)) (rng (n + 1 + 1))
  lib_ring

end LibBinomSums

#print axioms LibBinomSums.row_sum
#print axioms LibBinomSums.alt_row
#print axioms LibBinomSums.even_odd
