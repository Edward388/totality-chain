/-
  ym/R2a7Rem — T45, G56e-4b5 [T1] (R2a-7c): the Boole remainder Alt_m(Δ⁸g) for g_e = P(e)·w^e·q^{e²}, P(e) = e^d,
  q = 1 − x, 0 ≤ w ≤ 1, 0 ≤ x, 100x ≤ 1, keeping the Gaussian weight q^{i²}:
      rem_d   |Alt_m(Δ⁸g)| ≤ Σ_{i<m} w^i·q^{i²}·Bd_d(i, (1 − w) + 2i·x, x)          (R2a7Sum.bi_d)
      bdu_d   Bd_d(i, (1 − w) + 2i·x, x) = Σ_k i^k·C_dk(1 − w, x)                  (R2a7Poly.lk_d)
  Lean 4 core only, no axioms.
-/
import ym.R2a7Sum
import ym.R2a7Poly
import ym.R2aBoole

namespace R2a7Rem

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the Gaussian weight w^i·q^{i²} -/
def wt (w q : R) (i : Nat) : R := K.mul (pwR K w i) (pwR K q (i * i))

theorem rem1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one)
    (hx0 : O.le K.zero x) (hx1 : O.le (K.mul (cN K 100) x) K.one) (m : Nat) :
    O.le (K.neg (sumN K (fun i => K.mul (wt K w (K.add K.one (K.neg x)) i)
        (R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)) m))
      (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8) m)
    ∧ O.le (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8) m)
      (sumN K (fun i => K.mul (wt K w (K.add K.one (K.neg x)) i)
        (R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)) m) := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ (R2a7Sum.x_le1 K O h1 x hx0 hx1)
  refine R2aBoole.alt_abs K O _ _ (fun i => ?_) m
  rw [R2aDiff.d8 K (fun e => cN K e) w (K.add K.one (K.neg x)) i]
  have hz := O.mul_nonneg _ _ (AreaLower.pw_nn K O w hw0 h1 i) (AreaLower.pw_nn K O _ hq0 h1 (i * i))
  exact R2a7Coef.mabs K O _ _ _ hz (R2a7Sum.bi1 K O h1 h10 w x hw0 hw1 hx0 hx1 i)

theorem rem2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one)
    (hx0 : O.le K.zero x) (hx1 : O.le (K.mul (cN K 100) x) K.one) (m : Nat) :
    O.le (K.neg (sumN K (fun i => K.mul (wt K w (K.add K.one (K.neg x)) i)
        (R2a7Coef.Bd2 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)) m))
      (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8) m)
    ∧ O.le (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8) m)
      (sumN K (fun i => K.mul (wt K w (K.add K.one (K.neg x)) i)
        (R2a7Coef.Bd2 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)) m) := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ (R2a7Sum.x_le1 K O h1 x hx0 hx1)
  refine R2aBoole.alt_abs K O _ _ (fun i => ?_) m
  rw [R2aDiff.d8 K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x)) i]
  have hz := O.mul_nonneg _ _ (AreaLower.pw_nn K O w hw0 h1 i) (AreaLower.pw_nn K O _ hq0 h1 (i * i))
  exact R2a7Coef.mabs K O _ _ _ hz (R2a7Sum.bi2 K O h1 h10 w x hw0 hw1 hx0 hx1 i)

/-- 2i·x written as (2·i)·x for R2a7Poly.lk_d -/
theorem y2 (w x : R) (i : Nat) :
    K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x) = K.add (K.add K.one (K.neg w)) (K.mul (K.mul (cN K 2) (cN K i)) x) := by
  rw [SU2CharExp.cN_mul K 2 i]

theorem bdu1 (w x : R) (i : Nat) :
    R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x =
      R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (K.mul (cN K 2) (cN K i)) x)) x := by
  rw [y2 K w x i]

theorem bdu2 (w x : R) (i : Nat) :
    R2a7Coef.Bd2 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x =
      R2a7Coef.Bd2 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (K.mul (cN K 2) (cN K i)) x)) x := by
  rw [y2 K w x i]

end R2a7Rem

#print axioms R2a7Rem.rem1
#print axioms R2a7Rem.rem2
#print axioms R2a7Rem.y2
#print axioms R2a7Rem.bdu1
#print axioms R2a7Rem.bdu2
