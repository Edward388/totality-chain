/-
  lang/JacNormN — T54, cycle 828 (step 1): **the Jacobi sum of a character of any order has norm p**:
  for multiplicative ψ : 𝔽_p → E (ψ(1) = 1, ψ(0) = 0) with ψ and ψ² nontrivial (Σψ = Σψ² = Σψ'² = 0, ψ' = ψ∘ι, ι(x) = x^(p−2)),
    J(ψ, ψ) · J(ψ', ψ') = p      provided p − 1 cancels in E (e.g. E = ℤ[ζ_ℓ]).
  As JacobiNorm (ℓ = 3) but for any E: G² = J G_(ψ²) (jacobi_gauss), G G' = ψ'(−1) X (gauss_norm), X² = pX (XX);
  compute (G G')² both ways and read the ζ⁰ coefficient (gt_X).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GaussNormN
import lang.JacobiGauss
import lang.GaussCritN
import lib.RingTac

namespace CharSumGen

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {S : Type} (E : CRing S) (j : Nat)

theorem pw_oneJ {T : Type} (K : CRing T) : ∀ n : Nat, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw K K.one n) K.one = K.one
    rw [pw_oneJ K n]; lib_ring

/-- the scalar m0(s) = s ζ⁰ in E[C_p]. -/
abbrev m0 (s : S) : V S (j + 1 + 1 + 1) := mono E (j + 1 + 1) (ring (j + 1 + 1)).zero s

theorem m0_mul (s t : S) : (gring E (j + 1 + 1)).mul (m0 E j s) (m0 E j t) = m0 E j (E.mul s t) := by
  show gmul E (j + 1 + 1) (mono E (j + 1 + 1) _ s) (mono E (j + 1 + 1) _ t) = _
  rw [mono_mul]
  show mono E (j + 1 + 1) ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).zero (ring (j + 1 + 1)).zero) (E.mul s t) = _
  rw [show (ring (j + 1 + 1)).add (ring (j + 1 + 1)).zero (ring (j + 1 + 1)).zero = (ring (j + 1 + 1)).zero by lib_ring]

/-- **J(ψ, ψ) J(ψ', ψ') = p.** -/
theorem jac_norm (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (ψ : Zp (j + 1 + 1) → S)
    (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (h1 : ψ (ring (j + 1 + 1)).one = E.one)
    (h0 : ψ (ring (j + 1 + 1)).zero = E.zero) (hs : sumK E ψ (LL j) = E.zero)
    (hs2 : sumK E (fun a => E.mul (ψ a) (ψ a)) (LL j) = E.zero)
    (hs2' : sumK E (fun a => E.mul (ψ (iv j a)) (ψ (iv j a))) (LL j) = E.zero)
    (hcan : ∀ a b, E.mul a (E.add (Pp E j) (E.neg E.one)) = E.mul b (E.add (Pp E j) (E.neg E.one)) → a = b) :
    E.mul (J2 E j ψ ψ) (J2 E j (fun x => ψ (iv j x)) (fun x => ψ (iv j x))) = Pp E j := by
  let R := gring E (j + 1 + 1)
  let ψ' : Zp (j + 1 + 1) → S := fun x => ψ (iv j x)
  let ψ2 : Zp (j + 1 + 1) → S := fun x => E.mul (ψ x) (ψ x)
  let e : S := ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))
  have hm' : ∀ x y, ψ' ((ring (j + 1 + 1)).mul x y) = E.mul (ψ' x) (ψ' y) := fun x y => by
    show ψ (iv j ((ring (j + 1 + 1)).mul x y)) = _; rw [iv_mulmul, hm]
  have h0' : ψ' (ring (j + 1 + 1)).zero = E.zero := by show ψ (iv j _) = _; rw [iv_zero, h0]
  have hm2 : ∀ x y, ψ2 ((ring (j + 1 + 1)).mul x y) = E.mul (ψ2 x) (ψ2 y) := fun x y => by
    show E.mul (ψ _) (ψ _) = E.mul (E.mul (ψ x) (ψ x)) (E.mul (ψ y) (ψ y)); rw [hm]; lib_ring
  have h12 : ψ2 (ring (j + 1 + 1)).one = E.one := by show E.mul (ψ _) (ψ _) = _; rw [h1]; lib_ring
  have h02 : ψ2 (ring (j + 1 + 1)).zero = E.zero := by show E.mul (ψ _) (ψ _) = _; rw [h0]; lib_ring
  -- e² = 1
  have hee : E.mul e e = E.one := by
    show E.mul (ψ (iv j _)) (ψ (iv j _)) = _
    rw [← hm, ← iv_mulmul, show (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)
      ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) = (ring (j + 1 + 1)).one by lib_ring]
    show ψ (pw (ring (j + 1 + 1)) (ring (j + 1 + 1)).one (j + 1)) = _
    rw [pw_oneJ, h1]
  -- the four group-ring identities
  have hA : R.mul (Gv j ψ) (Gv j ψ) = R.mul (m0 E j (J2 E j ψ ψ)) (Gv j ψ2) := ext E (j + 1 + 1) _ _ (fun c => by
    show gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j ψ) (Gv j ψ)) c = gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j _) (Gv j ψ2)) c
    rw [jacobi_gauss E j hpr ψ ψ hm hm h0 hs2 c, gt_mono0]
    unfold Gv; rw [gt_tb])
  have hB : R.mul (Gv j ψ') (Gv j ψ') = R.mul (m0 E j (J2 E j ψ' ψ')) (Gv j (fun x => ψ2 (iv j x))) := ext E (j + 1 + 1) _ _ (fun c => by
    show gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j ψ') (Gv j ψ')) c = gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j _) (Gv j _)) c
    rw [jacobi_gauss E j hpr ψ' ψ' hm' hm' h0' hs2' c, gt_mono0]
    unfold Gv; rw [gt_tb])
  have hC : R.mul (Gv j ψ) (Gv j ψ') = R.mul (m0 E j e) (Xv E j) := ext E (j + 1 + 1) _ _ (fun c => by
    show gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j ψ) (Gv j (fun x => ψ (iv j x)))) c = gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j e) (Xv E j)) c
    rw [gauss_norm E j hpr ψ hm h1 h0 hs c, gt_mono0])
  have hD : R.mul (Gv j ψ2) (Gv j (fun x => ψ2 (iv j x))) = R.mul (m0 E j (E.mul e e)) (Xv E j) := ext E (j + 1 + 1) _ _ (fun c => by
    show gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j ψ2) (Gv j (fun x => ψ2 (iv j x)))) c = gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j _) (Xv E j)) c
    rw [gauss_norm E j hpr ψ2 hm2 h12 h02 hs2 c, gt_mono0])
  have hX : R.mul (Xv E j) (Xv E j) = R.mul (m0 E j (Pp E j)) (Xv E j) := XX E j
  -- (G G')² two ways
  have lhs : R.mul (R.mul (Gv j ψ) (Gv j ψ')) (R.mul (Gv j ψ) (Gv j ψ')) = R.mul (m0 E j (Pp E j)) (Xv E j) := by
    rw [hC]
    calc R.mul (R.mul (m0 E j e) (Xv E j)) (R.mul (m0 E j e) (Xv E j))
        = R.mul (R.mul (m0 E j e) (m0 E j e)) (R.mul (Xv E j) (Xv E j)) := by lib_ring
      _ = R.mul (m0 E j E.one) (R.mul (m0 E j (Pp E j)) (Xv E j)) := by rw [m0_mul, hee, hX]
      _ = R.mul (R.mul (m0 E j E.one) (m0 E j (Pp E j))) (Xv E j) := by lib_ring
      _ = R.mul (m0 E j (Pp E j)) (Xv E j) := by rw [m0_mul, show E.mul E.one (Pp E j) = Pp E j by lib_ring]
  have rhs : R.mul (R.mul (Gv j ψ) (Gv j ψ')) (R.mul (Gv j ψ) (Gv j ψ')) =
      R.mul (m0 E j (E.mul (J2 E j ψ ψ) (J2 E j ψ' ψ'))) (Xv E j) := by
    calc R.mul (R.mul (Gv j ψ) (Gv j ψ')) (R.mul (Gv j ψ) (Gv j ψ'))
        = R.mul (R.mul (Gv j ψ) (Gv j ψ)) (R.mul (Gv j ψ') (Gv j ψ')) := by lib_ring
      _ = R.mul (R.mul (m0 E j (J2 E j ψ ψ)) (Gv j ψ2)) (R.mul (m0 E j (J2 E j ψ' ψ')) (Gv j (fun x => ψ2 (iv j x)))) := by rw [hA, hB]
      _ = R.mul (R.mul (m0 E j (J2 E j ψ ψ)) (m0 E j (J2 E j ψ' ψ'))) (R.mul (Gv j ψ2) (Gv j (fun x => ψ2 (iv j x)))) := by lib_ring
      _ = R.mul (m0 E j (E.mul (J2 E j ψ ψ) (J2 E j ψ' ψ'))) (R.mul (m0 E j E.one) (Xv E j)) := by rw [m0_mul, hD, hee]
      _ = R.mul (R.mul (m0 E j (E.mul (J2 E j ψ ψ) (J2 E j ψ' ψ'))) (m0 E j E.one)) (Xv E j) := by lib_ring
      _ = _ := by rw [m0_mul, show E.mul (E.mul (J2 E j ψ ψ) (J2 E j ψ' ψ')) E.one = E.mul (J2 E j ψ ψ) (J2 E j ψ' ψ') by lib_ring]
  -- ζ⁰ coefficient: P·(P − 1) = J J'·(P − 1)
  have h00 : gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j (Pp E j)) (Xv E j)) (ring (j + 1 + 1)).zero =
      gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j (E.mul (J2 E j ψ ψ) (J2 E j ψ' ψ'))) (Xv E j)) (ring (j + 1 + 1)).zero :=
    congrArg (fun u => gt E (j + 1 + 1) u (ring (j + 1 + 1)).zero) (lhs.symm.trans rhs)
  rw [gt_mono0, gt_mono0, gt_X] at h00
  have hd : delta E (ring (j + 1 + 1)).zero (ring (j + 1 + 1)).zero = E.one := by
    unfold delta; rw [ite_pos' _ _ rfl]
  rw [hd] at h00
  apply Eq.symm
  apply hcan
  calc E.mul (Pp E j) (E.add (Pp E j) (E.neg E.one))
      = E.mul (Pp E j) (E.add (E.mul (Pp E j) E.one) (E.neg E.one)) := by lib_ring
    _ = E.mul (E.mul (J2 E j ψ ψ) (J2 E j ψ' ψ')) (E.add (E.mul (Pp E j) E.one) (E.neg E.one)) := h00
    _ = E.mul (E.mul (J2 E j ψ ψ) (J2 E j ψ' ψ')) (E.add (Pp E j) (E.neg E.one)) := by lib_ring

end CharSumGen

#print axioms CharSumGen.pw_oneJ
#print axioms CharSumGen.m0_mul
#print axioms CharSumGen.jac_norm
