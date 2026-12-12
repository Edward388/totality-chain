/-
  lib/ResMulF.lean — T46 shared library: multiplicativity of the resultant in a linear factor of the first argument
  (any commutative ring):  Res((x − a) h, g) = (−1)^n g(a) Res(h, g)   (deg h = m + 1 ≥ 1, deg g = n).
    res_mul_first, res_mul_first_root
    res_mulLins_first   Res(Π_i (x − a_i) · h, g) = ((−1)^n)^k Π_i g(a_i) · Res(h, g)
  (ResSwap twice around ResMulB.res_mul_lin; the signs combine to (−1)^n.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResSwap
import lib.ResPoisson

namespace LibResMulF
open DetChain LibRing LibDet LibPoly LibSylvRes LibResRoots LibResMulB LibResSwap

variable {R : Type} (K : CRing R)

/-- **Res((x − a) h, g) = (−1)^n g(a) Res(h, g).** -/
theorem res_mul_first (m n : Nat) (h g : List R) (a : R) (hh : h.length = m + 2) (hg : g.length = n + 1) :
    det K (n + (m + 1 + 1)) (sylv K n (lmul K a h) g)
      = K.mul (sg K n) (K.mul (ev K g a) (det K (n + (m + 1)) (sylv K n h g))) := by
  rw [res_swap' K n (m + 1) (lmul K a h) g, res_mul_lin K n (m + 1) g h a hg hh, res_swap K n m h g]
  have hs : K.mul (sg K ((m + 1 + 1) * n)) (sg K ((m + 1) * n)) = sg K n := by
    rw [← sg_add, show (m + 1 + 1) * n + (m + 1) * n = n + 2 * ((m + 1) * n) by lib_nat, sg_add, sg_two_mul]; lib_ring
  calc K.mul (sg K ((m + 1 + 1) * n)) (K.mul (ev K g a) (K.mul (sg K ((m + 1) * n)) (det K (n + (m + 1)) (sylv K n h g))))
      = K.mul (K.mul (sg K ((m + 1 + 1) * n)) (sg K ((m + 1) * n))) (K.mul (ev K g a) (det K (n + (m + 1)) (sylv K n h g))) := by
        lib_ring
    _ = _ := by rw [hs]

theorem res_mul_first_root (m n : Nat) (h g : List R) (a : R) (hh : h.length = m + 2) (hg : g.length = n + 1)
    (ha : ev K g a = K.zero) : det K (n + (m + 1 + 1)) (sylv K n (lmul K a h) g) = K.zero := by
  rw [res_mul_first K m n h g a hh hg, ha]; lib_ring

/-- **Res(Π_i (x − a_i) · h, g) = ((−1)^n)^k Π_i g(a_i) · Res(h, g)**  (k = number of a_i, deg h ≥ 1). -/
theorem res_mulLins_first (m n : Nat) (h g : List R) (hh : h.length = m + 2) (hg : g.length = n + 1) : ∀ as : List R,
    det K (n + (m + 1 + as.length)) (sylv K n (LibResPoisson.mulLins K h as) g)
      = K.mul (pw K (sg K n) as.length) (K.mul (LibResPoisson.prodF K g as) (det K (n + (m + 1)) (sylv K n h g)))
  | [] => by
    show det K (n + (m + 1)) (sylv K n h g) = K.mul K.one (K.mul K.one (det K (n + (m + 1)) (sylv K n h g))); lib_ring
  | a :: as => by
    show det K (n + (m + 1 + (as.length + 1))) (sylv K n (lmul K a (LibResPoisson.mulLins K h as)) g)
      = K.mul (K.mul (pw K (sg K n) as.length) (sg K n))
          (K.mul (K.mul (ev K g a) (LibResPoisson.prodF K g as)) (det K (n + (m + 1)) (sylv K n h g)))
    rw [show n + (m + 1 + (as.length + 1)) = n + (m + as.length + 1 + 1) by lib_nat,
      res_mul_first K (m + as.length) n _ g a ((LibResPoisson.len_mulLins K h as).trans (by rw [hh]; lib_nat)) hg,
      show n + (m + as.length + 1) = n + (m + 1 + as.length) by lib_nat, res_mulLins_first m n h g hh hg as]
    lib_ring

end LibResMulF

#print axioms LibResMulF.res_mul_first
#print axioms LibResMulF.res_mul_first_root
#print axioms LibResMulF.res_mulLins_first
