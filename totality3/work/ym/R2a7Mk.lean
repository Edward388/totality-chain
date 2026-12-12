/-
  ym/R2a7Mk — T45, G56e-4b5 [T1] (R2a-7h, step h2): the Gaussian moments M_k(m) = Σ_{i<m} i^k q^{i²} against the
  block certificates ZgK{k}B{ib}.bound (which give 10⁶·Σ_{j<n} (j+1)^k h^{j²} ≤ G for h = q^{L²}):
      sum_more  f ≥ 0  ⇒  Σ_{i<m} f_i ≤ Σ_{i<m+d} f_i
      mk        L·n = m + d, 10⁶·Σ_{j<n} (j+1)^k (q^{L²})^{j²} ≤ G  ⇒  10⁶·M_k(m) ≤ L^{k+1}·G   (R2a7Gm.momA)
  Lean 4 core only, no axioms.
-/
import ym.R2a7Gm

namespace R2a7Mk

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_more (f : Nat → R) (hf : ∀ i, O.le K.zero (f i)) (m : Nat) : ∀ d, O.le (sumN K f m) (sumN K f (m + d))
  | 0 => O.le_refl _
  | d + 1 => by
    show O.le (sumN K f m) (K.add (sumN K f (m + d)) (f (m + d)))
    have s := O.add_le_add _ _ _ _ (sum_more f hf m d) (hf (m + d))
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) s

theorem mk (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (L k n m d G : Nat)
    (hd : L * n = m + d)
    (hb : O.le (K.mul (cN K 1000000) (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) k) (pwR K (pwR K q (L * L)) (j * j))) n))
      (cN K G)) :
    O.le (K.mul (cN K 1000000) (sumN K (fun i => K.mul (pwR K (cN K i) k) (pwR K q (i * i))) m))
      (K.mul (pwR K (cN K L) (k + 1)) (cN K G)) := by
  have s1 := sum_more K O (fun i => K.mul (pwR K (cN K i) k) (pwR K q (i * i)))
    (fun i => O.mul_nonneg _ _ (AreaLower.pw_nn K O _ (BDom.cnn K O h1 i) h1 k) (AreaLower.pw_nn K O q hq0 h1 (i * i))) m d
  rw [← hd] at s1
  have s2 := O.le_trans _ _ _ s1 (R2a7Gm.momA K O h1 q hq0 hq1 L k n)
  have c6 := BDom.cnn K O h1 1000000
  have s3 := PolyMono.mul_le_left K O _ _ _ c6 s2
  have Ln := AreaLower.pw_nn K O _ (BDom.cnn K O h1 L) h1 (k + 1)
  have s4 := PolyMono.mul_le_left K O _ _ _ Ln hb
  refine O.le_trans _ _ _ s3 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) s4)
  generalize sumN K (fun j => K.mul (pwR K (cN K (j + 1)) k) (pwR K (pwR K q (L * L)) (j * j))) n = T
  generalize pwR K (cN K L) (k + 1) = P
  generalize cN K 1000000 = C
  lib_ring

end R2a7Mk

#print axioms R2a7Mk.sum_more
#print axioms R2a7Mk.mk
