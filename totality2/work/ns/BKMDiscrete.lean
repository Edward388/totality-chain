/-
  ns/BKMDiscrete.lean — T37 cycle 86: a Beale–Kato–Majda-type discrete closure.

  Lean 4 core plus the shared lib/OField (young), lib/Gronwall (gronwall_hom, le arithmetic). In an
  ordered field, a nonnegative enstrophy sequence with
      z_{k+1} ≤ z_k − hν p_k + h·2x_k y_k,     x_k² ≤ K z_k,  y_k² ≤ p_k
  (the stretching term written as 2xy with x controlled by a velocity-gradient bound K = ‖∇u‖²_∞-type and
  y² by the palinstrophy p) satisfies
      z_{k+1} ≤ (1 + hK/ν) z_k,   z_k ≤ (1 + hK/ν)^k z_0       (no blowup while K is bounded)
    step_bound   Young 2xy ≤ νy² + x²/ν absorbs the stretching into the dissipation
    bkm          the exponential bound by the shared Grönwall
-/
import lib.OField

namespace BKMDiscrete
open DetChain LibRing LibCS LibGron LibOF

variable {R : Type} (K : CRing R) (P : Pos K) (F : OF K P)

theorem step_bound (z z' p x y h nu Kc : R) (hh : P.nn h) (hnu : P.nn nu) (hnu0 : nu ≠ K.zero)
    (step : le K P z' (K.add (sub K z (K.mul h (K.mul nu p))) (K.mul h (K.mul (castZ K 2) (K.mul x y)))))
    (hx : le K P (K.mul x x) (K.mul Kc z)) (hy : le K P (K.mul y y) p) :
    le K P z' (K.mul (K.add K.one (K.mul h (K.mul Kc (F.inv nu)))) z) := by
  -- 2xy = 2yx ≤ ν y² + x² ν⁻¹
  have yg := young K P F nu y x hnu hnu0
  have comm : K.mul (castZ K 2) (K.mul x y) = K.mul (castZ K 2) (K.mul y x) := by lib_ring
  have inv_nn : P.nn (F.inv nu) := nn_inv K P F nu hnu hnu0
  -- ν y² ≤ ν p,  x² ν⁻¹ ≤ K z ν⁻¹
  have t1 : le K P (K.mul nu (K.mul y y)) (K.mul nu p) := le_mul_left K P hnu hy
  have t2 : le K P (K.mul (K.mul x x) (F.inv nu)) (K.mul (K.mul Kc z) (F.inv nu)) := by
    have := le_mul_left K P inv_nn hx
    rw [show K.mul (F.inv nu) (K.mul x x) = K.mul (K.mul x x) (F.inv nu) by lib_ring,
      show K.mul (F.inv nu) (K.mul Kc z) = K.mul (K.mul Kc z) (F.inv nu) by lib_ring] at this
    exact this
  have s : le K P (K.mul (castZ K 2) (K.mul x y)) (K.add (K.mul nu p) (K.mul (K.mul Kc z) (F.inv nu))) := by
    rw [comm]; exact le_trans K P yg (le_add2 K P t1 t2)
  have s2 := le_mul_left K P hh s
  have s3 := le_add K P (sub K z (K.mul h (K.mul nu p))) s2
  refine le_trans K P step ?_
  rw [show K.add (sub K z (K.mul h (K.mul nu p))) (K.mul h (K.mul (castZ K 2) (K.mul x y)))
      = K.add (K.mul h (K.mul (castZ K 2) (K.mul x y))) (sub K z (K.mul h (K.mul nu p))) by lib_ring]
  refine le_trans K P s3 ?_
  rw [show K.add (K.mul h (K.add (K.mul nu p) (K.mul (K.mul Kc z) (F.inv nu)))) (sub K z (K.mul h (K.mul nu p)))
      = K.mul (K.add K.one (K.mul h (K.mul Kc (F.inv nu)))) z by lib_ring]
  exact le_refl K P _

/-- **BKM-type bound**: z_k ≤ (1 + hK/ν)^k z_0. -/
theorem bkm (z p x y : Nat → R) (h nu Kc : R) (hh : P.nn h) (hnu : P.nn nu) (hnu0 : nu ≠ K.zero) (hK : P.nn Kc)
    (step : ∀ k, le K P (z (k + 1)) (K.add (sub K (z k) (K.mul h (K.mul nu (p k))))
      (K.mul h (K.mul (castZ K 2) (K.mul (x k) (y k))))))
    (hx : ∀ k, le K P (K.mul (x k) (x k)) (K.mul Kc (z k))) (hy : ∀ k, le K P (K.mul (y k) (y k)) (p k)) (n : Nat) :
    le K P (z n) (K.mul (pw K (K.add K.one (K.mul h (K.mul Kc (F.inv nu)))) n) (z 0)) :=
  gronwall_hom K P z _ (P.nn_add _ _ (nn_one K P) (P.nn_mul _ _ hh (P.nn_mul _ _ hK (nn_inv K P F nu hnu hnu0))))
    (fun k => step_bound K P F (z k) (z (k + 1)) (p k) (x k) (y k) h nu Kc hh hnu hnu0 (step k) (hx k) (hy k)) n

end BKMDiscrete

#print axioms BKMDiscrete.step_bound
#print axioms BKMDiscrete.bkm
