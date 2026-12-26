/-
  lang/GalCohVan — LGL Shimura step, piece E4 (vanishing of H^1 of a finite cyclic group of invertible order). For the
  Frobenius cocycles of lang/GalCohFrob: with the weighted sum js(n) = Σ_(j<n) j F^j m one has
      F(js n) − js n = n F^n m + m − c_m(n+1)                                                  (js_step)
  so when F^N m = m and the norm c_m(N) vanishes (the cocycle descends to Z/N, lang/GalCohFin), F(js N) − js N = N m.
  If w N = 1 and F commutes with multiplication by w, then b = w js(N) has F b − b = m (h1_vanish), and c_m is the
  coboundary k ↦ F^k b − b (cyc_is_cob): H^1(Z/N, M) = 0 when N is invertible on M.
    nR, F_nR, js, js_step, h1_vanish, cyc_is_cob
  Lean 4 core plus lang/GalCohFrob; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohFrob

namespace GalCohVan

open DetChain LibRing GalCohFrob

section
variable {R : Type} (K : CRing R)

/-- the image of a natural number. -/
def nR : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (nR n) K.one

/-- **an additive F commutes with multiplication by integers.** -/
theorem F_nR (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (x : R) :
    ∀ k, F (K.mul (nR K k) x) = K.mul (nR K k) (F x)
  | 0 => by
    show F (K.mul K.zero x) = K.mul K.zero (F x)
    rw [show K.mul K.zero x = K.zero from by lib_ring, hF0]
    lib_ring
  | k + 1 => by
    show F (K.mul (K.add (nR K k) K.one) x) = K.mul (K.add (nR K k) K.one) (F x)
    rw [show K.mul (K.add (nR K k) K.one) x = K.add (K.mul (nR K k) x) x from by lib_ring, hF, F_nR F hF hF0 x k]
    lib_ring

/-- js(n) = Σ_(j<n) j F^j m. -/
def js (F : R → R) (m : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (js F m n) (K.mul (nR K n) (Fpow F n m))

/-- **F(js n) − js n = n F^n m + m − c_m(n+1).** -/
theorem js_step (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (m : R) :
    ∀ n, K.add (F (js K F m n)) (K.neg (js K F m n))
      = K.add (K.mul (nR K n) (Fpow F n m)) (K.add m (K.neg (cyc K F m (n + 1))))
  | 0 => by
    show K.add (F K.zero) (K.neg K.zero) = K.add (K.mul K.zero m) (K.add m (K.neg (K.add K.zero m)))
    rw [hF0]
    lib_ring
  | n + 1 => by
    show K.add (F (K.add (js K F m n) (K.mul (nR K n) (Fpow F n m))))
        (K.neg (K.add (js K F m n) (K.mul (nR K n) (Fpow F n m))))
      = K.add (K.mul (K.add (nR K n) K.one) (F (Fpow F n m)))
          (K.add m (K.neg (K.add (K.add (cyc K F m n) (Fpow F n m)) (F (Fpow F n m)))))
    rw [hF, F_nR K F hF hF0]
    have e := js_step F hF hF0 m n
    have g : K.add (K.add (F (js K F m n)) (K.mul (nR K n) (F (Fpow F n m))))
        (K.neg (K.add (js K F m n) (K.mul (nR K n) (Fpow F n m))))
        = K.add (K.add (F (js K F m n)) (K.neg (js K F m n)))
          (K.add (K.mul (nR K n) (F (Fpow F n m))) (K.neg (K.mul (nR K n) (Fpow F n m)))) := by lib_ring
    rw [g, e]
    show K.add (K.add (K.mul (nR K n) (Fpow F n m)) (K.add m (K.neg (K.add (cyc K F m n) (Fpow F n m)))))
        (K.add (K.mul (nR K n) (F (Fpow F n m))) (K.neg (K.mul (nR K n) (Fpow F n m))))
      = K.add (K.mul (K.add (nR K n) K.one) (F (Fpow F n m)))
          (K.add m (K.neg (K.add (K.add (cyc K F m n) (Fpow F n m)) (F (Fpow F n m)))))
    lib_ring

/-- **H^1 vanishes: if F^N m = m, the norm c_m(N) is 0, w N = 1 and F commutes with w, then m = F b − b.** -/
theorem h1_vanish (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero)
    (N : Nat) (w : R) (hw : K.mul w (nR K N) = K.one) (hFw : ∀ x, F (K.mul w x) = K.mul w (F x)) (m : R)
    (hper : Fpow F N m = m) (hnorm : cyc K F m N = K.zero) :
    m = K.add (F (K.mul w (js K F m N))) (K.neg (K.mul w (js K F m N))) := by
  rw [hFw]
  have e := js_step K F hF hF0 m N
  have c1 : cyc K F m (N + 1) = K.add (cyc K F m N) (Fpow F N m) := rfl
  rw [c1, hnorm, hper] at e
  have g : K.add (K.mul w (F (js K F m N))) (K.neg (K.mul w (js K F m N)))
      = K.mul w (K.add (F (js K F m N)) (K.neg (js K F m N))) := by lib_ring
  rw [g, e]
  have g2 : K.mul w (K.add (K.mul (nR K N) m) (K.add m (K.neg (K.add K.zero m))))
      = K.mul (K.mul w (nR K N)) m := by lib_ring
  rw [g2, hw]
  lib_ring

/-- **the cocycle c_m is the coboundary k ↦ F^k b − b, b = w js(N).** -/
theorem cyc_is_cob (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero)
    (N : Nat) (w : R) (hw : K.mul w (nR K N) = K.one) (hFw : ∀ x, F (K.mul w x) = K.mul w (F x)) (m : R)
    (hper : Fpow F N m = m) (hnorm : cyc K F m N = K.zero) (k : Nat) :
    cyc K F m k = K.add (Fpow F k (K.mul w (js K F m N))) (K.neg (K.mul w (js K F m N))) :=
  cyc_cob K F hF hF0 (K.mul w (js K F m N)) m (h1_vanish K F hF hF0 N w hw hFw m hper hnorm) k

end

end GalCohVan

#print axioms GalCohVan.nR
#print axioms GalCohVan.F_nR
#print axioms GalCohVan.js
#print axioms GalCohVan.js_step
#print axioms GalCohVan.h1_vanish
#print axioms GalCohVan.cyc_is_cob
