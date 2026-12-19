/-
  lib/WittEll.lean — T46 shared library: in W(S) over a commutative ring up to equivalence with p ≈ 0, the element
  p · 1 is (0, 1, 0, 0, …) and p^d · 1 is V^d 1 (the element written ellA, and its powers, in window 1's lang/BdR).
    ellS              (0, 1, 0, 0, …)
    ell_s             p · 1 ≈ ellS
    ellpow_s          p^d · 1 ≈ V^d [1]
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittPerfS

namespace LibWittEll
open DetChain LibRing LibZp LibCReal LibSRingEv LibWittAny LibWittSR LibWittMapS LibWittGhostS LibWittVshS LibWittPS
  LibWittExpandS LibWittFrobS

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1)) (hc : S.eqv (natS S (k + 2)) S.zero)

/-- (0, 1, 0, 0, …). -/
def ellS : Nat → T
  | 1 => S.one
  | _ => S.zero

theorem wone_teich (i : Nat) : wone_s S i = teich_s S S.one i := by
  cases i with
  | zero => rfl
  | succ i => rfl

include hc in
/-- **p · 1 ≈ (0, 1, 0, 0, …).** -/
theorem ell_s (n : Nat) : S.eqv (pW_s S hp (wone_s S) n) (ellS S n) := by
  refine S.trans (pW_charp_s S hp hc _ n) ?_
  match n with
  | 0 => exact S.refl _
  | 1 => exact pwS_one S (k + 2)
  | m + 2 => exact pwS_zero_pos S (k + 2) (Nat.zero_lt_succ _)

include hc in
/-- **p^d · 1 ≈ V^d [1].** -/
theorem ellpow_s (d n : Nat) : S.eqv (pN_s S hp d (teich_s S S.one) n) (vshN_s S d (teich_s S S.one) n) :=
  S.trans (pN_teich_s S hp hc S.one d n) (vshN_congr_s S d _ _ (teich_congr_s S (pwS_one S _)) n)

end LibWittEll

#print axioms LibWittEll.ellS
#print axioms LibWittEll.wone_teich
#print axioms LibWittEll.ell_s
#print axioms LibWittEll.ellpow_s
