/-
  lib/WittGhostHm.lean — T46 shared library: for every n the ghost component w_n : W(S) → S is a map of commutative
  rings up to equivalence (lib/WittSR's wittSR, lib/WittMapS's SSHm).
    ghost_zero_s      w_n(0) ≈ 0
    ghostHm S hp n    w_n as an SSHm (wittSR hp S) S
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittGhostTS

namespace LibWittGhostHm
open DetChain LibRing LibZp LibCReal LibSRingEv LibWittAny LibWittSR LibWittMapS LibWittGhostS LibWittGhostTS LibWittFrobS
  LibWittExpandS

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1))

theorem sumR_zero (f : Nat → T) : ∀ m, (∀ i, i < m → S.eqv (f i) S.zero) → S.eqv (sumR S f m) S.zero
  | 0, _ => S.refl _
  | m + 1, h => S.trans (S.add_congr (sumR_zero f m (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m)))
      (S.zero_add _)

theorem ghost_zero_s (n : Nat) : S.eqv (ghostS S k (wzero_s S) n) S.zero :=
  sumR_zero S _ (n + 1) (fun i _ => S.trans (S.mul_congr (S.refl _) (pwS_zero_pos S _ (LibWittVT.pow_pos' k (n - i))))
    (mul_zero_s S _))

/-- **w_n is a ring map W(S) → S up to equivalence.** -/
def ghostHm (n : Nat) : SSHm (wittSR hp S) S where
  f x := ghostS S k x n
  congr h := ghostS_congr S k _ _ n (fun i _ => h i)
  add a b := ghost_add_s S hp a b n
  mul a b := ghost_mul_s S hp a b n
  one := ghost_one_s S hp n
  zero := ghost_zero_s S n

end LibWittGhostHm

#print axioms LibWittGhostHm.sumR_zero
#print axioms LibWittGhostHm.ghost_zero_s
#print axioms LibWittGhostHm.ghostHm
