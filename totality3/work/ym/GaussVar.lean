/-
  ym/GaussVar — T45, G78m 6f-A′-1: the discrete Gaussian second moment is at most 1/(1 − y²).
    gs       gs t n = Σ_{i<n} t^{2i}  (gs t (n+1) = 1 + t² gs t n)
    gs_top   gs t (n+1) = gs t n + t^{2n}
    amgm1    2 t^m ≤ 1 + t^{2m}
    gs_low   (n + 1) t^n ≤ gs t (n + 1)            (AM–GM, step n → n + 2)
    gs_mul   (1 − t²) gs t n = 1 − t^{2n}
    pair     2 m² (1 − y²) y^{m²} ≤ m (y^{(m−1)²} − y^{(m+1)²})   (m = N + 1)
    var_le   (1 − y²) Σ_{m=1}^{N} 2 m² y^{m²} + (N+1) y^{N²} + N y^{(N+1)²} ≤ ϑ₃⁽ᴺ⁾(y) = U_N(y^{c²})
  The identity behind var_le is the telescoping ϑ₃⁽ᴺ⁾ − (boundary) = Σ_{m ≤ N} m (y^{(m−1)²} − y^{(m+1)²});
  each term dominates 2m²(1 − y²) y^{m²} by AM–GM on the pairs y^{2i}, y^{2(2m−1−i)}.
  Lean 4 core only, no axioms.
-/
import ym.ThetaLow
import ym.ThetaBound
import ym.GKS
import ym.SU2CharExp

namespace GaussVar

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- gs t n = Σ_{i<n} t^{2i} -/
def gs (t : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add K.one (K.mul (K.mul t t) (gs t n))

/-- t^{2(n+1)} = t² t^{2n} -/
theorem pw2 (t : R) (n : Nat) : pwR K t (2 * (n + 1)) = K.mul (K.mul t t) (pwR K t (2 * n)) := by
  rw [show 2 * (n + 1) = 2 * n + 2 by lib_nat, GKS.pwR_add K t (2 * n) 2]
  show K.mul (pwR K t (2 * n)) (K.mul (K.mul K.one t) t) = _
  generalize pwR K t (2 * n) = p
  lib_ring

/-- gs t (n+1) = gs t n + t^{2n} -/
theorem gs_top (t : R) : ∀ n, gs K t (n + 1) = K.add (gs K t n) (pwR K t (2 * n))
  | 0 => by
    show K.add K.one (K.mul (K.mul t t) K.zero) = K.add K.zero K.one
    lib_ring
  | n + 1 => by
    show K.add K.one (K.mul (K.mul t t) (gs K t (n + 1))) = K.add (gs K t (n + 1)) (pwR K t (2 * (n + 1)))
    rw [pw2 K t n]
    show K.add K.one (K.mul (K.mul t t) (gs K t (n + 1)))
      = K.add (K.add K.one (K.mul (K.mul t t) (gs K t n))) (K.mul (K.mul t t) (pwR K t (2 * n)))
    rw [gs_top t n]
    generalize gs K t n = g
    generalize pwR K t (2 * n) = p
    lib_ring

/-- AM–GM: 2 t^m ≤ 1 + t^{2m} -/
theorem amgm1 (t : R) (m : Nat) :
    O.le (K.mul (AltDiff.two K) (pwR K t m)) (K.add K.one (pwR K t (2 * m))) := by
  apply ThetaLow.le_of_sub K O
  have e : K.add (K.add K.one (pwR K t (2 * m))) (K.neg (K.mul (AltDiff.two K) (pwR K t m)))
      = K.mul (K.add K.one (K.neg (pwR K t m))) (K.add K.one (K.neg (pwR K t m))) := by
    rw [show 2 * m = m + m by lib_nat, GKS.pwR_add K t m m]
    show K.add (K.add K.one (K.mul (pwR K t m) (pwR K t m))) (K.neg (K.mul (K.add K.one K.one) (pwR K t m))) = _
    generalize pwR K t m = p
    lib_ring
  rw [e]
  exact ThetaBound.sq_nn K O _

/-- **(n + 1) t^n ≤ Σ_{i ≤ n} t^{2i}** for 0 ≤ t -/
theorem gs_low (t : R) (ht : O.le K.zero t) : ∀ n, O.le (K.mul (cN K (n + 1)) (pwR K t n)) (gs K t (n + 1))
  | 0 => by
    have e : K.mul (cN K (0 + 1)) (pwR K t 0) = gs K t (0 + 1) := by
      show K.mul (K.add K.one K.zero) K.one = K.add K.one (K.mul (K.mul t t) K.zero)
      lib_ring
    rw [e]; exact O.le_refl _
  | 1 => by
    have a := amgm1 K O t 1
    have e1 : K.mul (AltDiff.two K) (pwR K t 1) = K.mul (cN K (1 + 1)) (pwR K t 1) := by
      show K.mul (K.add K.one K.one) (pwR K t 1) = K.mul (K.add K.one (K.add K.one K.zero)) (pwR K t 1)
      generalize pwR K t 1 = p
      lib_ring
    have e2 : K.add K.one (pwR K t (2 * 1)) = gs K t (1 + 1) := by
      show K.add K.one (K.mul (K.mul K.one t) t) = K.add K.one (K.mul (K.mul t t) (K.add K.one (K.mul (K.mul t t) K.zero)))
      lib_ring
    rw [e1, e2] at a
    exact a
  | n + 2 => by
    have a := amgm1 K O t (n + 2)
    have b := O.mul_le_mul_right _ _ _ (gs_low t ht n) (O.mul_nonneg _ _ ht ht)
    have c := O.add_le_add _ _ _ _ a b
    have eL : K.add (K.mul (AltDiff.two K) (pwR K t (n + 2))) (K.mul (K.mul (cN K (n + 1)) (pwR K t n)) (K.mul t t))
        = K.mul (cN K (n + 2 + 1)) (pwR K t (n + 2)) := by
      show K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (pwR K t n) t) t)) (K.mul (K.mul (cN K (n + 1)) (pwR K t n)) (K.mul t t))
        = K.mul (K.add K.one (K.add K.one (cN K (n + 1)))) (K.mul (K.mul (pwR K t n) t) t)
      generalize pwR K t n = p
      generalize cN K (n + 1) = q
      lib_ring
    have eR : K.add (K.add K.one (pwR K t (2 * (n + 2)))) (K.mul (gs K t (n + 1)) (K.mul t t))
        = gs K t (n + 2 + 1) := by
      show K.add (K.add K.one (pwR K t (2 * (n + 1 + 1)))) (K.mul (gs K t (n + 1)) (K.mul t t))
        = K.add K.one (K.mul (K.mul t t) (gs K t (n + 1 + 1)))
      rw [gs_top K t (n + 1), pw2 K t (n + 1)]
      generalize gs K t (n + 1) = g
      generalize pwR K t (2 * (n + 1)) = p
      lib_ring
    rw [eL, eR] at c
    exact c

/-- (1 − t²) gs t n = 1 − t^{2n} -/
theorem gs_mul (t : R) : ∀ n, K.mul (K.add K.one (K.neg (K.mul t t))) (gs K t n) = K.add K.one (K.neg (pwR K t (2 * n)))
  | 0 => by
    show K.mul (K.add K.one (K.neg (K.mul t t))) K.zero = K.add K.one (K.neg K.one)
    lib_ring
  | n + 1 => by
    show K.mul (K.add K.one (K.neg (K.mul t t))) (K.add K.one (K.mul (K.mul t t) (gs K t n)))
      = K.add K.one (K.neg (pwR K t (2 * (n + 1))))
    have ih := gs_mul t n
    rw [pw2 K t n]
    have e : K.mul (K.add K.one (K.neg (K.mul t t))) (K.add K.one (K.mul (K.mul t t) (gs K t n)))
        = K.add (K.add K.one (K.neg (K.mul t t)))
            (K.mul (K.mul t t) (K.mul (K.add K.one (K.neg (K.mul t t))) (gs K t n))) := by
      generalize gs K t n = g
      lib_ring
    rw [e, ih]
    generalize pwR K t (2 * n) = p
    lib_ring

/-- **pair**: 2 (N+1)² (1 − y²) y^{(N+1)²} ≤ (N+1) (y^{N²} − y^{(N+2)²}) for 0 ≤ y ≤ 1 -/
theorem pair (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat) :
    O.le (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1)))
        (K.mul (K.add K.one (K.neg (K.mul y y))) (pwR K y ((N + 1) * (N + 1))))))
      (K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1)))))) := by
  have hyy : O.le (K.mul y y) K.one := by
    have := O.mul_le_mul_right _ _ _ hy1 hy0
    rw [show K.mul K.one y = y by lib_ring] at this
    exact O.le_trans _ _ _ this hy1
  have h1y : O.le K.zero (K.add K.one (K.neg (K.mul y y))) := AltSum.le_sub K O _ _ hyy
  have g := gs_low K O y hy0 (2 * N + 1)
  have g1 := O.mul_le_mul_right _ _ _ g h1y
  have g2 := O.mul_le_mul_right _ _ _ g1 (ThetaDup5.pw_nn K O y hy0 h1 (N * N))
  have g3 := O.mul_le_mul_right _ _ _ g2 (SU2CharExp.cN_nn K O h1 (N + 1))
  have eL : K.mul (K.mul (K.mul (K.mul (cN K (2 * N + 1 + 1)) (pwR K y (2 * N + 1))) (K.add K.one (K.neg (K.mul y y))))
        (pwR K y (N * N))) (cN K (N + 1))
      = K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1)))
        (K.mul (K.add K.one (K.neg (K.mul y y))) (pwR K y ((N + 1) * (N + 1))))) := by
    rw [show 2 * N + 1 + 1 = (N + 1) + (N + 1) by lib_nat, SU2Char.cN_add K (N + 1),
      show (N + 1) * (N + 1) = N * N + (2 * N + 1) by lib_nat, GKS.pwR_add K y (N * N) (2 * N + 1)]
    show _ = K.mul (K.add K.one K.one) _
    generalize cN K (N + 1) = c
    generalize pwR K y (2 * N + 1) = p
    generalize pwR K y (N * N) = q
    lib_ring
  have eR : K.mul (K.mul (K.mul (gs K y (2 * N + 1 + 1)) (K.add K.one (K.neg (K.mul y y)))) (pwR K y (N * N))) (cN K (N + 1))
      = K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1))))) := by
    have m := gs_mul K y (2 * N + 1 + 1)
    have e1 : K.mul (K.mul (K.mul (gs K y (2 * N + 1 + 1)) (K.add K.one (K.neg (K.mul y y)))) (pwR K y (N * N))) (cN K (N + 1))
        = K.mul (K.mul (K.mul (K.add K.one (K.neg (K.mul y y))) (gs K y (2 * N + 1 + 1))) (pwR K y (N * N))) (cN K (N + 1)) := by
      generalize gs K y (2 * N + 1 + 1) = g
      lib_ring
    rw [e1, m, show (N + 1 + 1) * (N + 1 + 1) = N * N + 2 * (2 * N + 1 + 1) by lib_nat, GKS.pwR_add K y (N * N) (2 * (2 * N + 1 + 1))]
    generalize cN K (N + 1) = c
    generalize pwR K y (2 * (2 * N + 1 + 1)) = p
    generalize pwR K y (N * N) = q
    lib_ring
  rw [eL, eR] at g3
  exact g3

/-- V y N = Σ_{m=1}^{N} 2 m² y^{m²} -/
def V (y : R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (V y N) (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1))) (pwR K y ((N + 1) * (N + 1)))))

/-- **discrete Gaussian variance bound**:
  (1 − y²) Σ_{m=1}^{N} 2m² y^{m²} + (N+1) y^{N²} + N y^{(N+1)²} ≤ ϑ₃⁽ᴺ⁾(y) for 0 ≤ y ≤ 1 -/
theorem var_le (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) : ∀ N,
    O.le (K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y N))
        (K.add (K.mul (cN K (N + 1)) (pwR K y (N * N))) (K.mul (cN K N) (pwR K y ((N + 1) * (N + 1))))))
      (AltDiff.tU K (fun c => pwR K y (c * c)) N)
  | 0 => by
    have e : K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y 0))
        (K.add (K.mul (cN K (0 + 1)) (pwR K y (0 * 0))) (K.mul (cN K 0) (pwR K y ((0 + 1) * (0 + 1)))))
        = AltDiff.tU K (fun c => pwR K y (c * c)) 0 := by
      show K.add (K.mul (K.add K.one (K.neg (K.mul y y))) K.zero)
          (K.add (K.mul (K.add K.one K.zero) (pwR K y (0 * 0))) (K.mul K.zero (pwR K y ((0 + 1) * (0 + 1)))))
          = pwR K y (0 * 0)
      generalize pwR K y (0 * 0) = p
      generalize pwR K y ((0 + 1) * (0 + 1)) = r
      lib_ring
    rw [e]; exact O.le_refl _
  | N + 1 => by
    have ih := var_le h1 y hy0 hy1 N
    have pr := pair K O h1 y hy0 hy1 N
    have s := O.add_le_add _ _ _ _ ih pr
    have s2 := O.add_le_add _ _ _ _ s (O.le_refl (K.add (K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1))))
      (K.neg (K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1)))))))))
    have eL : K.add (K.add (K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y N))
          (K.add (K.mul (cN K (N + 1)) (pwR K y (N * N))) (K.mul (cN K N) (pwR K y ((N + 1) * (N + 1))))))
          (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1)))
            (K.mul (K.add K.one (K.neg (K.mul y y))) (pwR K y ((N + 1) * (N + 1)))))))
        (K.add (K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1))))
          (K.neg (K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1))))))))
        = K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y (N + 1)))
          (K.add (K.mul (cN K (N + 1 + 1)) (pwR K y ((N + 1) * (N + 1))))
            (K.mul (cN K (N + 1)) (pwR K y ((N + 1 + 1) * (N + 1 + 1))))) := by
      show _ = K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (K.add (V K y N) (K.mul (K.add K.one K.one)
            (K.mul (K.mul (K.add K.one (cN K N)) (K.add K.one (cN K N))) (pwR K y ((N + 1) * (N + 1)))))))
          (K.add (K.mul (K.add K.one (K.add K.one (cN K N))) (pwR K y ((N + 1) * (N + 1))))
            (K.mul (K.add K.one (cN K N)) (pwR K y ((N + 1 + 1) * (N + 1 + 1)))))
      show K.add (K.add (K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y N))
          (K.add (K.mul (K.add K.one (cN K N)) (pwR K y (N * N))) (K.mul (cN K N) (pwR K y ((N + 1) * (N + 1))))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul (K.add K.one (cN K N)) (K.add K.one (cN K N)))
            (K.mul (K.add K.one (K.neg (K.mul y y))) (pwR K y ((N + 1) * (N + 1)))))))
        (K.add (K.mul (K.add K.one K.one) (pwR K y ((N + 1) * (N + 1))))
          (K.neg (K.mul (K.add K.one (cN K N)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1))))))))
        = _
      generalize V K y N = v
      generalize cN K N = c
      generalize pwR K y (N * N) = a
      generalize pwR K y ((N + 1) * (N + 1)) = b
      generalize pwR K y ((N + 1 + 1) * (N + 1 + 1)) = d
      lib_ring
    have eR : K.add (K.add (AltDiff.tU K (fun c => pwR K y (c * c)) N)
          (K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1)))))))
        (K.add (K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1))))
          (K.neg (K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1))))))))
        = AltDiff.tU K (fun c => pwR K y (c * c)) (N + 1) := by
      show _ = K.add (AltDiff.tU K (fun c => pwR K y (c * c)) N) (K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1))))
      generalize AltDiff.tU K (fun c => pwR K y (c * c)) N = T
      generalize K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1))))) = P
      generalize K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1))) = W
      lib_ring
    rw [eL, eR] at s2
    exact s2

end GaussVar

#print axioms GaussVar.pw2
#print axioms GaussVar.gs_top
#print axioms GaussVar.amgm1
#print axioms GaussVar.gs_low
#print axioms GaussVar.gs_mul
#print axioms GaussVar.pair
#print axioms GaussVar.var_le
