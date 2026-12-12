/-
  lib/QRDiffSet.lean — T46 shared library, cycle 397 (G74): the set of quadratic residues is a difference set (q ≡ 3 mod 4).

  Finite-field data, q − 1 = n + 1 = 2h, integer χ, 2 invertible, χ(−1) = −1:
    diff_set    t ≠ 0 ⇒ 4·#{x : χ(x) = 1, χ(x + t) = 1} = q − 3
  (Independent of t: the number of ways t is a difference of two residues is always (q − 3)/4 — the Paley difference set. ε = δ = 1 in ChiPairsT.count_t.)
  Lean 4 core only, no axioms.
-/
import lib.ChiPairsT

namespace LibQRDiffSet
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hq hn in
/-- **χ(−1) = −1, t ≠ 0 ⇒ 4·#{χ(x) = χ(x+t) = 1} = q − 3.** -/
theorem diff_set (u t w : R) (hu : K.mul (K.add K.one K.one) u = K.one) (htw : K.mul t w = K.one)
    (hm1 : chi K h (K.neg K.one) = -1) :
    4 * Int.ofNat (filt (fun x => decide (chi K h x = 1) && decide (chi K h (K.add x t) = 1)) els).length
      = Int.ofNat (n + 2) - 3 := by
  rw [LibChiPairsT.count_t K hK h10 els hd hall n hlen hfer hq h hn u t w hu htw 1 1 (Or.inl rfl) (Or.inl rfl), hm1]
  generalize chi K h t = τ
  show Int.ofNat (n + 2) - 2 - 1 * τ - 1 * 1 - 1 * τ * -1 = Int.ofNat (n + 2) - 3; lib_int

end LibQRDiffSet

#print axioms LibQRDiffSet.diff_set
