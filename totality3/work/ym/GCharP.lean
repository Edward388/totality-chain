/-
  ym/GCharP — T45C-CL1-G-d step 2: the character coefficients of a weight under the Haar integral h of a gauge
  group G (stmt/clay/GaugeGrp.HaarOK, a linear functional on polynomials MP in the matrix coordinates).  For
  polynomials χ_i (OnlyX) with h(χ_i χ_k) = δ_ik n_i (orthogonal, not normalised: Q has no square roots) and the weight w_n = Σ_{i<n} a_i χ_i (wsum):
    wsum        w_n as a polynomial
    only_wsum   w_n involves only the matrix coordinates
    h_wsum      h(w_n χ_k) = Σ_{i<n} a_i h(χ_i χ_k)
    coef_h      h(w_L χ_k) = a_k n_k for k < L   (ym/GChar.sum_delta)
  This is ym/GChar.coef_eq on the polynomial model of the chain (no function space on G needed).  The existence of
  such χ_i for a general G (Peter–Weyl) is not part of the GG data: step CL1-G-e.
  Lean 4 core only, no axioms.
-/
import ym.GChar
import ym.HaarGenS

namespace GCharP

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP

/-- Σ_{i<n} a_i χ_i -/
def wsum (a : Nat → Q) (χ : Nat → MP) : Nat → MP
  | 0 => []
  | n + 1 => mpAdd (wsum a χ n) (mpScale (a n) [] (χ n))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem only_wsum (a : Nat → Q) (χ : Nat → MP) (hχ : ∀ i, OnlyX G.N (χ i)) : ∀ n, OnlyX G.N (wsum a χ n)
  | 0 => fun _ ht => nomatch ht
  | n + 1 => HaarGenS.onlyX_app G.N _ _ (only_wsum a χ hχ n) (HaarGenI.only_scale G (a n) (χ n) (hχ n))

include hh in
theorem h_wsum (a : Nat → Q) (χ : Nat → MP) (hχ : ∀ i, OnlyX G.N (χ i)) (k : Nat) : ∀ n,
    h (mpMul (wsum a χ n) (χ k)) = ExpProdE.sumR ratR (fun i => ratR.mul (a i) (h (mpMul (χ i) (χ k)))) n
  | 0 => by
    show h [] = ratR.zero
    have e : h (mpScale zeroQ [] []) = mulQ zeroQ (h []) := hh.smul zeroQ []
    have e2 : mpScale zeroQ [] [] = [] := rfl
    rw [e2] at e
    rw [e]; q_ring
  | n + 1 => by
    show h (mpMul (mpAdd (wsum a χ n) (mpScale (a n) [] (χ n))) (χ k)) =
      ratR.add (ExpProdE.sumR ratR (fun i => ratR.mul (a i) (h (mpMul (χ i) (χ k)))) n) (ratR.mul (a n) (h (mpMul (χ n) (χ k))))
    have ow := only_wsum G a χ hχ n
    have pe : PEq (mpMul (mpAdd (wsum a χ n) (mpScale (a n) [] (χ n))) (χ k))
        (mpAdd (mpMul (wsum a χ n) (χ k)) (mpScale (a n) [] (mpMul (χ n) (χ k)))) := fun ρ => by
      repeat (first | rw [evP_mul] | rw [evP_add] | rw [evP_scale])
      generalize evP ρ (wsum a χ n) = W; generalize evP ρ (χ n) = X; generalize evP ρ (χ k) = Y
      generalize evMono ρ [] = M
      q_ring
    have o1 := HaarGenS.onlyX_mul G.N _ _ (HaarGenS.onlyX_app G.N _ _ ow (HaarGenI.only_scale G (a n) (χ n) (hχ n))) (hχ k)
    have o2 := HaarGenS.onlyX_app G.N _ _ (HaarGenS.onlyX_mul G.N _ _ ow (hχ k))
      (HaarGenI.only_scale G (a n) _ (HaarGenS.onlyX_mul G.N _ _ (hχ n) (hχ k)))
    rw [hh.congr _ _ o1 o2 pe, hh.add, hh.smul, h_wsum a χ hχ k n]
    rfl

theorem cond_w (b : Bool) (x y : Q) :
    ratR.mul x (cond b y ratR.zero) = ratR.mul (ratR.mul x y) (cond b ratR.one ratR.zero) := by
  cases b with
  | false => show ratR.mul x ratR.zero = ratR.mul (ratR.mul x y) ratR.zero; lib_ring
  | true => show ratR.mul x y = ratR.mul (ratR.mul x y) ratR.one; lib_ring

include hh in
/-- **h recovers the coefficients** for an orthogonal family h(χ_i χ_j) = δ_ij n_i (no normalisation over Q):
    h(w_L χ_k) = a_k n_k -/
theorem coef_h (a n : Nat → Q) (χ : Nat → MP) (hχ : ∀ i, OnlyX G.N (χ i)) (L : Nat)
    (horth : ∀ i j, i < L → j < L → h (mpMul (χ i) (χ j)) = cond (Nat.beq i j) (n i) ratR.zero) (k : Nat) (hk : k < L) :
    h (mpMul (wsum a χ L) (χ k)) = ratR.mul (a k) (n k) := by
  rw [h_wsum G h hh a χ hχ k L]
  rw [GChar.sumR_congr_lt ratR _ (fun i => ratR.mul (ratR.mul (a i) (n i)) (cond (Nat.beq i k) ratR.one ratR.zero)) L
    (fun i hi => by rw [horth i k hi hk]; exact cond_w _ _ _)]
  exact GChar.sum_delta ratR (fun i => ratR.mul (a i) (n i)) k L hk

end

end GCharP

#print axioms GCharP.only_wsum
#print axioms GCharP.h_wsum
#print axioms GCharP.cond_w
#print axioms GCharP.coef_h
