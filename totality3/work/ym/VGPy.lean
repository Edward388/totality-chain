/-
  ym/VGPy — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L2, y-bracket): the lower bracket of gP (VGPbonf) with
  the atom y = Z^{2xo+1} also replaced by bounds.  Every monomial sum sT of VGPlo has nonnegative coefficients, so it is
  monotone in y ≥ 0; and a Horner polynomial with nonnegative argument is monotone in its coefficients.  Hence for
  0 ≤ ylo ≤ y ≤ yhi:
      evP zlo [sT(ylo) P_j] − evP zhi [sT(yhi) M_j]  ≤  evP zlo [sT(y) P_j] − evP zhi [sT(y) M_j]  ≤  gP.
  Lemmas: pw_mono, sT_mono_y, evP_mono_coef; main gP_y.  (Numerically, with ylo = Tr(2xo+1, 3), yhi = Tr(2xo+1, 4),
  zlo = 1 − Tr(2a, 4), zhi = 1 − Tr(2a, 3): positive with margin ≥ 0.18 for a ≥ 2, xo·x ≤ 1/4, Z^{2a} ≥ 0.7.)
  Lean 4 core only, no axioms.
-/
import ym.VGPbonf

namespace VGPy

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_mono (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hab : O.le a b) :
    ∀ n, O.le (LibRing.pw K a n) (LibRing.pw K b n)
  | 0 => O.le_refl _
  | n + 1 => by
    have hb : O.le K.zero b := O.le_trans _ _ _ ha hab
    have ih := pw_mono h1 a b ha hab n
    have s1 : O.le (K.mul (LibRing.pw K a n) a) (K.mul (LibRing.pw K b n) a) :=
      O.mul_le_mul_right _ _ _ ih ha
    have s2 : O.le (K.mul a (LibRing.pw K b n)) (K.mul b (LibRing.pw K b n)) :=
      O.mul_le_mul_right _ _ _ hab (PolyBox.pw_nn K O h1 b hb n)
    rw [K.mul_comm a, K.mul_comm b] at s2
    exact O.le_trans _ _ _ s1 s2

/-- a·u ≤ a·v for a ≥ 0, u ≤ v -/
theorem mul_le_mul_left' (a u v : R) (ha : O.le K.zero a) (h : O.le u v) : O.le (K.mul a u) (K.mul a v) := by
  have s := O.mul_le_mul_right _ _ _ h ha
  rw [K.mul_comm u a, K.mul_comm v a] at s
  exact s

theorem sT_mono_y (h1 : O.le K.zero K.one) (A X y y' Z : R) (hA : O.le K.zero A) (hX : O.le K.zero X)
    (hy : O.le K.zero y) (hyy : O.le y y') (hZ : O.le K.zero Z) :
    ∀ L, O.le (VGPlo.sT K A X y Z L) (VGPlo.sT K A X y' Z L)
  | [] => O.le_refl _
  | t :: r => by
    have m1 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 t.1) (PolyBox.pw_nn K O h1 A hA t.2.1)
    have m2 := O.mul_nonneg _ _ m1 (PolyBox.pw_nn K O h1 X hX t.2.2.1)
    have py := pw_mono K O h1 y y' hy hyy t.2.2.2.1
    have s1 := mul_le_mul_left' K O _ _ _ m2 py
    have s2 := O.mul_le_mul_right _ _ _ s1 (PolyBox.pw_nn K O h1 Z hZ t.2.2.2.2)
    exact O.add_le_add _ _ _ _ s2 (sT_mono_y h1 A X y y' Z hA hX hy hyy hZ r)

/-- coefficientwise comparison of two coefficient lists -/
def leL : List R → List R → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | c :: p, d :: q => O.le c d ∧ leL p q

theorem evP_mono_coef (x : R) (hx : O.le K.zero x) :
    ∀ p q : List R, leL K O p q → O.le (RingD.evP K (fun c => c) x p) (RingD.evP K (fun c => c) x q)
  | [], [], _ => O.le_refl _
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | c :: p, d :: q, h => by
    have ih := evP_mono_coef x hx p q h.2
    exact O.add_le_add _ _ _ _ h.1 (mul_le_mul_left' K O _ _ _ hx ih)

/-- **gP bounded below with both atoms z and y bracketed** -/
theorem gP_y (h1 : O.le K.zero K.one) (Z ylo yhi : R) (a xo : Nat)
    (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (h4 : O.le (BonfK.Tr K Z (2 * a) 4) K.one)
    (hy0 : O.le K.zero ylo) (hyl : O.le ylo (pwR K Z (2 * xo + 1))) (hyu : O.le (pwR K Z (2 * xo + 1)) yhi) :
    O.le (K.add (RingD.evP K (fun c => c) (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 4))) [VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP0, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP1, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP2, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP3, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP4, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP5, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP6, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP7, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP8, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP9])
        (K.neg (RingD.evP K (fun c => c) (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 3))) [VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM0, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM1, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM2, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM3, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM4, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM5, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM6, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM7, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM8, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM9])))
      (VH8Poly.gP K Z a xo) := by
  have base := VGPbonf.gP_bonf K O h1 Z a xo hZ0 hZ1 h4
  have hA := SU2CharExp.cN_nn K O h1 a
  have hX := SU2CharExp.cN_nn K O h1 xo
  have hY : O.le K.zero (pwR K Z (2 * xo + 1)) := O.le_trans _ _ _ hy0 hyl
  have hzlo : O.le K.zero (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 4))) := VGPbonf.zero_le_one_sub K O _ h4
  have hup : O.le (pwR K Z (2 * a)) (BonfK.Tr K Z (2 * a) 4) := BonfK.up_even K O h1 Z hZ0 hZ1 (2 * a) 2
  have hlo : O.le (BonfK.Tr K Z (2 * a) 3) (pwR K Z (2 * a)) := BonfK.lo_odd K O h1 Z hZ0 hZ1 (2 * a) 1
  have hzz : O.le (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 4))) (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 3))) := VGPbonf.one_sub_le K O _ _ (O.le_trans _ _ _ hlo hup)
  have hzhi : O.le K.zero (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 3))) := O.le_trans _ _ _ hzlo hzz
  have cP := evP_mono_coef K O (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 4))) hzlo [VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP0, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP1, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP2, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP3, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP4, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP5, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP6, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP7, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP8, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP9] [VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP0, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP1, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP2, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP3, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP4, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP5, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP6, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP7, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP8, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP9]
    (And.intro (sT_mono_y K O h1 _ _ ylo (pwR K Z (2 * xo + 1)) Z hA hX hy0 hyl hZ0 VGPlo.PP0) (And.intro (sT_mono_y K O h1 _ _ ylo (pwR K Z (2 * xo + 1)) Z hA hX hy0 hyl hZ0 VGPlo.PP1) (And.intro (sT_mono_y K O h1 _ _ ylo (pwR K Z (2 * xo + 1)) Z hA hX hy0 hyl hZ0 VGPlo.PP2) (And.intro (sT_mono_y K O h1 _ _ ylo (pwR K Z (2 * xo + 1)) Z hA hX hy0 hyl hZ0 VGPlo.PP3) (And.intro (sT_mono_y K O h1 _ _ ylo (pwR K Z (2 * xo + 1)) Z hA hX hy0 hyl hZ0 VGPlo.PP4) (And.intro (sT_mono_y K O h1 _ _ ylo (pwR K Z (2 * xo + 1)) Z hA hX hy0 hyl hZ0 VGPlo.PP5) (And.intro (sT_mono_y K O h1 _ _ ylo (pwR K Z (2 * xo + 1)) Z hA hX hy0 hyl hZ0 VGPlo.PP6) (And.intro (sT_mono_y K O h1 _ _ ylo (pwR K Z (2 * xo + 1)) Z hA hX hy0 hyl hZ0 VGPlo.PP7) (And.intro (sT_mono_y K O h1 _ _ ylo (pwR K Z (2 * xo + 1)) Z hA hX hy0 hyl hZ0 VGPlo.PP8) (And.intro (sT_mono_y K O h1 _ _ ylo (pwR K Z (2 * xo + 1)) Z hA hX hy0 hyl hZ0 VGPlo.PP9) True.intro))))))))))
  have cM := evP_mono_coef K O (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 3))) hzhi [VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM0, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM1, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM2, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM3, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM4, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM5, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM6, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM7, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM8, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM9] [VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM0, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM1, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM2, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM3, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM4, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM5, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM6, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM7, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM8, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM9]
    (And.intro (sT_mono_y K O h1 _ _ (pwR K Z (2 * xo + 1)) yhi Z hA hX hY hyu hZ0 VGPlo.PM0) (And.intro (sT_mono_y K O h1 _ _ (pwR K Z (2 * xo + 1)) yhi Z hA hX hY hyu hZ0 VGPlo.PM1) (And.intro (sT_mono_y K O h1 _ _ (pwR K Z (2 * xo + 1)) yhi Z hA hX hY hyu hZ0 VGPlo.PM2) (And.intro (sT_mono_y K O h1 _ _ (pwR K Z (2 * xo + 1)) yhi Z hA hX hY hyu hZ0 VGPlo.PM3) (And.intro (sT_mono_y K O h1 _ _ (pwR K Z (2 * xo + 1)) yhi Z hA hX hY hyu hZ0 VGPlo.PM4) (And.intro (sT_mono_y K O h1 _ _ (pwR K Z (2 * xo + 1)) yhi Z hA hX hY hyu hZ0 VGPlo.PM5) (And.intro (sT_mono_y K O h1 _ _ (pwR K Z (2 * xo + 1)) yhi Z hA hX hY hyu hZ0 VGPlo.PM6) (And.intro (sT_mono_y K O h1 _ _ (pwR K Z (2 * xo + 1)) yhi Z hA hX hY hyu hZ0 VGPlo.PM7) (And.intro (sT_mono_y K O h1 _ _ (pwR K Z (2 * xo + 1)) yhi Z hA hX hY hyu hZ0 VGPlo.PM8) (And.intro (sT_mono_y K O h1 _ _ (pwR K Z (2 * xo + 1)) yhi Z hA hX hY hyu hZ0 VGPlo.PM9) True.intro))))))))))
  exact O.le_trans _ _ _ (O.add_le_add _ _ _ _ cP (RingDMono.neg_le_neg K O _ _ cM)) base

end VGPy

#print axioms VGPy.pw_mono
#print axioms VGPy.mul_le_mul_left'
#print axioms VGPy.sT_mono_y
#print axioms VGPy.evP_mono_coef
#print axioms VGPy.gP_y
