/-
  lib/WittPerfS.lean — T46 shared library: the p-adic expansion x ≈ Σ_(i<m) p^i [r_i] + V^m(x_m, x_(m+1), …) of Witt
  vectors over a commutative ring up to equivalence with p ≈ 0, given roots r_i with r_i^(p^i) ≈ x_i (as in a perfect
  ring) (lib/WittExpandS).
    psum_s m r        Σ_(i<m) p^i [r_i]
    vsh_root_s        V^i [c] ≈ p^i [r]  when r^(p^i) ≈ c
    perf_expand_s     x ≈ psum_s m r + V^m(x_m, x_(m+1), …)
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittExpandS

namespace LibWittPerfS
open DetChain LibRing LibZp LibCReal LibSRingEv LibWittAny LibWittSR LibWittMapS LibWittGhostS LibWittVshS LibWittExpandS

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1)) (hc : S.eqv (natS S (k + 2)) S.zero)

/-- Σ_(i<m) p^i [r_i]. -/
def psum_s (r : Nat → T) : Nat → Nat → T
  | 0 => wzero_s S
  | m + 1 => wadd_s hp S (psum_s r m) (pN_s S hp m (teich_s S (r m)))

include hc in
/-- **V^i [c] ≈ p^i [r] when r^(p^i) ≈ c.** -/
theorem vsh_root_s (i : Nat) (r c : T) (h : S.eqv (pwS S r (Nat.pow (k + 2) i)) c) (n : Nat) :
    S.eqv (vshN_s S i (teich_s S c) n) (pN_s S hp i (teich_s S r) n) :=
  S.symm (S.trans (pN_teich_s S hp hc r i n) (vshN_congr_s S i _ _ (teich_congr_s S h) n))

include hc in
theorem tsum_psum (x r : Nat → T) (h : ∀ i, S.eqv (pwS S (r i) (Nat.pow (k + 2) i)) (x i)) :
    ∀ m n, S.eqv (tsum_s S hp x m n) (psum_s S hp r m n)
  | 0, _ => S.refl _
  | m + 1, n => wadd_congr_s hp S (fun n' => tsum_psum x r h m n') (fun n' => vsh_root_s S hp hc m (r m) (x m) (h m) n') n

include hc in
/-- **x ≈ Σ_(i<m) p^i [r_i] + V^m(x_m, x_(m+1), …) when r_i^(p^i) ≈ x_i.** -/
theorem perf_expand_s (x r : Nat → T) (h : ∀ i, S.eqv (pwS S (r i) (Nat.pow (k + 2) i)) (x i)) (m n : Nat) :
    S.eqv (x n) (wadd_s hp S (psum_s S hp r m) (vshN_s S m (fun i => x (i + m))) n) :=
  S.trans (expand_s S hp x m n) (wadd_congr_s hp S (fun n' => tsum_psum S hp hc x r h m n') (fun _ => S.refl _) n)

end LibWittPerfS

#print axioms LibWittPerfS.psum_s
#print axioms LibWittPerfS.vsh_root_s
#print axioms LibWittPerfS.tsum_psum
#print axioms LibWittPerfS.perf_expand_s
