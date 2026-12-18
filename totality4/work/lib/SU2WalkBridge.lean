/-
  lib/SU2WalkBridge.lean — T46 shared library: the level-k walk counts W_k(m, n) (lib/SU2Walks) against the
  untruncated multiplicities Bf(m, n) of chi_n in chi_1^m (lib/SatoTateExp).
    ballot_Bf     B(m, n) = Bf(m, n)
    W_eq_Bf       m ≤ k -> W_k(m, n) = Bf(m, n)
    mask_le, W_le_Bf   W_k(m, n) ≤ Bf(m, n)                       (truncation only removes walks)
    W_first       n ≤ k -> W_k(k+1, n) = Bf(k+1, n)  (and W_k(k+1, k+1) = 0 < 1 = Bf(k+1, k+1))
    at_two        any commutative ring: 2^m = Σ_(n ≤ k) W_k(m,n) (n+1) + (k+2) Q_m(2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2WalkProps
import lib.SatoTateExp
import lib.SU2Weyl

namespace LibSU2WalkBridge
open DetChain LibRing LibSU2Char LibSU2SMatrix LibSU2Walks LibSU2WalkProps LibSatoTateExp

/-- **The untruncated ballot numbers are the multiplicities Bf.** -/
theorem ballot_Bf : ∀ m n, ballot m n = Bf m n
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, 0 => by rw [(ballot_rec m 0).2, ballot_Bf m 1]; rfl
  | m + 1, n + 1 => by rw [(ballot_rec m n).1, ballot_Bf m n, ballot_Bf m (n + 2), Bf_succ_succ, Nat.add_comm]

/-- **m ≤ k: W_k(m, n) = Bf(m, n).** -/
theorem W_eq_Bf (k m n : Nat) (h : m ≤ k) : W k m n = Bf m n := by
  match Nat.le.dest h with
  | ⟨j, hj⟩ => rw [← hj, ballot_W m j n, ballot_Bf]

theorem mask_le (k n x : Nat) : mask k n x ≤ x := by
  show (match Nat.ble n k with | true => x | false => 0) ≤ x
  generalize Nat.ble n k = b
  cases b
  · exact Nat.zero_le x
  · exact Nat.le_refl x

/-- **W_k(m, n) ≤ Bf(m, n).** -/
theorem W_le_Bf (k : Nat) : ∀ m n, W k m n ≤ Bf m n
  | 0, 0 => Nat.le_refl 1
  | 0, _ + 1 => Nat.le_refl 0
  | m + 1, 0 => W_le_Bf k m 1
  | m + 1, n + 1 => by
    show mask k (n + 1) (W k m n + W k m (n + 2)) ≤ Bf (m + 1) (n + 1)
    rw [Bf_succ_succ, Nat.add_comm (Bf m (n + 2))]
    exact Nat.le_trans (mask_le k (n + 1) _) (Nat.add_le_add (W_le_Bf k m n) (W_le_Bf k m (n + 2)))

/-- **The first truncation: W_k(k+1, n) = Bf(k+1, n) for n ≤ k.** -/
theorem W_first (k : Nat) : ∀ n, n ≤ k → W k (k + 1) n = Bf (k + 1) n
  | 0, _ => W_eq_Bf k k 1 (Nat.le_refl k)
  | n + 1, h => by
    rw [W_succ k k n h, W_eq_Bf k k n (Nat.le_refl k), W_eq_Bf k k (n + 2) (Nat.le_refl k), Bf_succ_succ, Nat.add_comm]

/-- **At t = 2: 2^m = Σ_(n ≤ k) W_k(m, n)(n + 1) + (k + 2) Q_m(2).** -/
theorem at_two {R : Type} (K : CRing R) (k m : Nat) :
    pw K (K.add K.one K.one) m
      = K.add (sS K (fun n => K.mul (castN K (W k m n)) (castN K (n + 1))) (k + 1)) (K.mul (castN K (k + 2)) (remQ K (K.add K.one K.one) k m)) := by
  rw [rem_form K (K.add K.one K.one) k m, (LibSU2Weyl.chi_dim K (k + 1)).1]
  rw [sS_congr K _ (fun n => K.mul (castN K (W k m n)) (castN K (n + 1)))
    (fun n => by rw [(LibSU2Weyl.chi_dim K n).1]) (k + 1)]

end LibSU2WalkBridge

#print axioms LibSU2WalkBridge.ballot_Bf
#print axioms LibSU2WalkBridge.W_eq_Bf
#print axioms LibSU2WalkBridge.mask_le
#print axioms LibSU2WalkBridge.W_le_Bf
#print axioms LibSU2WalkBridge.W_first
#print axioms LibSU2WalkBridge.at_two
