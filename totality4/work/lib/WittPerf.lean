/-
  lib/WittPerf.lean — T46 shared library: the p-adic expansion x = Σ_(i<m) p^i [r_i] + V^m(x_m, x_(m+1), …) of Witt
  vectors over a commutative ring with p = 0, given roots r_i with r_i^(p^i) = x_i (as in a perfect ring)
  (lib/WittExpand, lib/WittPowP).
    psum m r          Σ_(i<m) p^i [r_i]
    perf_expand       x = psum m r + V^m(x_m, x_(m+1), …)
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittPowP

namespace LibWittPerf
open DetChain LibRing LibZp LibWittAny LibWittVT LibWittExpand LibWittPowP

variable {k : Nat} (hp : Prime1 (k + 1)) {S : Type} (L : CRing S) (hc : castN L (k + 2) = L.zero)

/-- Σ_(i<m) p^i [r_i]. -/
def psum (r : Nat → S) : Nat → Nat → S
  | 0 => wzero L
  | m + 1 => wadd hp L (psum r m) (pN hp L m (teich L (r m)))

include hc in
theorem tsum_psum (x r : Nat → S) (h : ∀ i, pw L (r i) (Nat.pow (k + 2) i) = x i) :
    ∀ m n, tsum hp L x m n = psum hp L r m n
  | 0, _ => rfl
  | m + 1, n => wadd_congr hp L _ _ _ _ (fun n' => tsum_psum x r h m n') (fun n' => by
      rw [pN_teich hp L hc (r m) m n', h m]) n

include hc in
/-- **x = Σ_(i<m) p^i [r_i] + V^m(x_m, x_(m+1), …) when r_i^(p^i) = x_i.** -/
theorem perf_expand (x r : Nat → S) (h : ∀ i, pw L (r i) (Nat.pow (k + 2) i) = x i) (m n : Nat) :
    x n = wadd hp L (psum hp L r m) (vshN L m (fun i => x (i + m))) n :=
  (expand_w hp L x m n).trans (wadd_congr hp L _ _ _ _ (fun n' => tsum_psum hp L hc x r h m n') (fun _ => rfl) n)

end LibWittPerf

#print axioms LibWittPerf.psum
#print axioms LibWittPerf.tsum_psum
#print axioms LibWittPerf.perf_expand
