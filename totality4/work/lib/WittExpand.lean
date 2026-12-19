/-
  lib/WittExpand.lean — T46 shared library: the finite Teichmuller expansion of Witt vectors over an arbitrary
  commutative ring,  x = Σ_(i<m) V^i [x_i] + V^m(x_m, x_(m+1), …)  (lib/WittSplit).
    vshN m x          V^m x
    vshN_congr, vshN_add      V^m respects equality of coordinates and is additive
    tsum m x          Σ_(i<m) V^i [x_i]  (Witt sums)
    expand_w          x = tsum m x + V^m(x_m, x_(m+1), …)
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittSplit

namespace LibWittExpand
open DetChain LibRing LibZp LibWittAny LibWittVT LibWittTeich LibWittSplit

section V
variable {S : Type} (L : CRing S)

/-- V^m. -/
def vshN : Nat → (Nat → S) → Nat → S
  | 0, x => x
  | m + 1, x => vshN m (vsh L x)

theorem vsh_congr (f g : Nat → S) (h : ∀ i, f i = g i) : ∀ i, vsh L f i = vsh L g i
  | 0 => rfl
  | i + 1 => h i

theorem vshN_congr : ∀ m (f g : Nat → S), (∀ i, f i = g i) → ∀ i, vshN L m f i = vshN L m g i
  | 0, _, _, h => h
  | m + 1, f, g, h => vshN_congr m _ _ (vsh_congr L f g h)

end V

variable {k : Nat} (hp : Prime1 (k + 1)) {S : Type} (L : CRing S)

theorem vshN_add : ∀ m (a b : Nat → S) i, vshN L m (wadd hp L a b) i = wadd hp L (vshN L m a) (vshN L m b) i
  | 0, _, _, _ => rfl
  | m + 1, a, b, i => (vshN_congr L m _ _ (vsh_add_any hp L a b) i).trans (vshN_add m _ _ i)

/-- Σ_(i<m) V^i [x_i]. -/
def tsum (x : Nat → S) : Nat → Nat → S
  | 0 => wzero L
  | m + 1 => wadd hp L (tsum x m) (vshN L m (teich L (x m)))

/-- **x = Σ_(i<m) V^i [x_i] + V^m(x_m, x_(m+1), …).** -/
theorem expand_w (x : Nat → S) : ∀ m n, x n = wadd hp L (tsum hp L x m) (vshN L m (fun i => x (i + m))) n
  | 0, n => (w_zero_add hp L x n).symm
  | m + 1, n => by
    let y : Nat → S := fun i => x (i + m)
    have hy : ∀ i, y i = wadd hp L (teich L (x m)) (vsh L (fun i => x (i + (m + 1)))) i := fun i => by
      refine (split_w hp L y i).trans (wadd_congr hp L _ _ _ _ (fun j => ?_) (vsh_congr L _ _ (fun j => ?_)) i)
      · cases j with
        | zero => show teich L (x (0 + m)) 0 = teich L (x m) 0; rw [Nat.zero_add]
        | succ j => rfl
      · show x (j + 1 + m) = x (j + (m + 1))
        rw [show j + 1 + m = j + (m + 1) by lib_nat]
    refine (expand_w x m n).trans ?_
    refine (wadd_congr hp L _ _ _ _ (fun _ => rfl) (fun i => (vshN_congr L m _ _ hy i).trans (vshN_add hp L m _ _ i)) n).trans ?_
    exact (w_add_assoc hp L _ _ _ n).symm

end LibWittExpand

#print axioms LibWittExpand.vshN
#print axioms LibWittExpand.vsh_congr
#print axioms LibWittExpand.vshN_congr
#print axioms LibWittExpand.vshN_add
#print axioms LibWittExpand.tsum
#print axioms LibWittExpand.expand_w
