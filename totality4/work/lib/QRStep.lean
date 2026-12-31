/-
  lib/QRStep.lean — T46 shared library, cycle 362 (G36): the key step of quadratic reciprocity.

    recip_step     integral domain E, G ≠ 0, G² = s, G^{2j+1} = e·G ⇒ e = s^j
    quad_recip_E   finite field data and quadratic η, E an integral domain of characteristic ℓ = 2j + 1 (prime), q ≠ 0 in E, ℓ ≠ 0 in 𝔽:
                   η(ℓ) = (η(−1)·q)^j     in E      (JacobiNorm.gauss_sq + GaussFrobFF.gauss_frob_quad)
  (If E = 𝔽_ℓ, Euler's criterion gives (η(−1)q)^j = (η(−1)q / ℓ): quadratic reciprocity.)
  Lean 4 core only, no axioms.
-/
import lib.CubeSum

namespace LibQRStep
open DetChain LibRing LibSum LibSemi LibLegSum LibPoly LibGaussJacobi

variable {E : Type} (KE : CRing E)

theorem pw_odd (G : E) (j : Nat) : pw KE G (2 * j + 1) = KE.mul (pw KE (KE.mul G G) j) G := by
  induction j with
  | zero => show KE.mul KE.one G = KE.mul KE.one G; rfl
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by lib_nat]
    show KE.mul (KE.mul (pw KE G (2 * j + 1)) G) G = KE.mul (KE.mul (pw KE (KE.mul G G) j) (KE.mul G G)) G
    rw [ih]; lib_ring

/-- **G ≠ 0, G² = s, G^{2j+1} = e G ⇒ e = s^j.** -/
theorem recip_step (hE : NoZD KE) (G s e : E) (j : Nat) (hG : G ≠ KE.zero) (hs : KE.mul G G = s)
    (he : pw KE G (2 * j + 1) = KE.mul e G) : e = pw KE s j := by
  rw [pw_odd, hs] at he
  have : KE.mul (KE.add (pw KE s j) (KE.neg e)) G = KE.zero := by
    calc KE.mul (KE.add (pw KE s j) (KE.neg e)) G = KE.add (KE.mul (pw KE s j) G) (KE.neg (KE.mul e G)) := by lib_ring
      _ = KE.zero := by rw [he]; lib_ring
  cases hE _ _ this with
  | inl h => calc e = KE.add e (KE.add (pw KE s j) (KE.neg e)) := by rw [h]; lib_ring
      _ = pw KE s j := by lib_ring
  | inr h => exact absurd h hG

variable {R : Type} [DecidableEq R] (K : CRing R) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (ψ : R → E)
  (hψ : ∀ x y, ψ (K.add x y) = KE.mul (ψ x) (ψ y)) (hψ0 : ψ K.zero = KE.one)
  (hnt : ∀ c, c ≠ K.zero → sum (toSemi KE) (fun x => ψ (K.mul c x)) els = KE.zero)
  (hinv : ∀ t, t ≠ K.zero → ∃ ti, K.mul t ti = K.one) (h10 : K.one ≠ K.zero)

include hd hall hψ hψ0 hnt hinv h10 in
/-- **η(ℓ) = (η(−1) q)^j in E.** -/
theorem quad_recip_E (hE : NoZD KE) (k j : Nat) (hk : LibZp.Prime1 k) (hkj : k + 1 = 2 * j + 1)
    (hcE : castN KE (k + 1) = KE.zero) (hq : sum (toSemi KE) (fun _ => KE.one) els ≠ KE.zero)
    (η : R → E) (hpow : ∀ x, pw KE (η x) (k + 1) = η x)
    (hη : ∀ x y, η (K.mul x y) = KE.mul (η x) (η y)) (hη0 : η K.zero = KE.zero)
    (hηη : ∀ x, x ≠ K.zero → KE.mul (η x) (η x) = KE.one) (hs : sum (toSemi KE) η els = KE.zero)
    (hl : castN K (k + 1) ≠ K.zero) (li : R) (hli : K.mul (castN K (k + 1)) li = K.one) :
    η (castN K (k + 1)) = pw KE (KE.mul (η (K.neg K.one)) (sum (toSemi KE) (fun _ => KE.one) els)) j := by
  have hsq := LibJacobiNorm.gauss_sq K KE els hd hall ψ hψ hψ0 hnt hinv h10 η hη hη0 hηη hs
  have hfr := LibGaussFrobFF.gauss_frob_quad K KE els hd hall ψ hψ hψ0 k hk hcE η hpow hη hηη h10 hl li hli
  have hm1 : KE.mul (η (K.neg K.one)) (η (K.neg K.one)) = KE.one :=
    hηη _ (fun e => h10 (by rw [show K.one = K.neg (K.neg K.one) by lib_ring, e]; lib_ring))
  have hG : G KE els ψ η ≠ KE.zero := fun e => hq (by
    have : KE.mul (η (K.neg K.one)) (sum (toSemi KE) (fun _ => KE.one) els) = KE.zero := by rw [← hsq, e]; lib_ring
    calc sum (toSemi KE) (fun _ => KE.one) els
        = KE.mul (KE.mul (η (K.neg K.one)) (η (K.neg K.one))) (sum (toSemi KE) (fun _ => KE.one) els) := by rw [hm1]; lib_ring
      _ = KE.mul (η (K.neg K.one)) (KE.mul (η (K.neg K.one)) (sum (toSemi KE) (fun _ => KE.one) els)) := by lib_ring
      _ = KE.zero := by rw [this]; lib_ring)
  have hfr' : pw KE (G KE els ψ η) (2 * j + 1) = KE.mul (η (castN K (k + 1))) (G KE els ψ η) := by
    rw [← hkj]; exact hfr
  exact recip_step KE hE _ _ _ j hG hsq hfr'

end LibQRStep

#print axioms LibQRStep.recip_step
#print axioms LibQRStep.quad_recip_E

#print axioms LibQRStep.pw_odd
