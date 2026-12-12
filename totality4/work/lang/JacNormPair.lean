/-
  lang/JacNormPair — T49/T54: **J(χ, μ)·J(χ̄, μ̄) = p for two characters** (χ, μ, χμ nontrivial), generalising JacNormN (χ = μ).
  G(χ)G(μ) = J(χ, μ) G(χμ) (jacobi_gauss), G(χ)G(χ̄) = χ̄(−1) X (gauss_norm), X² = pX; compute (G_χ G_χ̄)(G_μ G_μ̄) both ways,
  read the ζ⁰ coefficient and cancel p − 1 and the unit χ̄(−1)μ̄(−1).
    e_sq        χ(ι(−1))² = 1
    jac_norm2   J(χ, μ) J(χ∘ι, μ∘ι) = p
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.JacNormN

namespace CharSumGen

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {S : Type} (E : CRing S) (j : Nat)

theorem e_sq (ψ : Zp (j + 1 + 1) → S) (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y))
    (h1 : ψ (ring (j + 1 + 1)).one = E.one) :
    E.mul (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) = E.one := by
  rw [← hm, ← iv_mulmul, show (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)
    ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) = (ring (j + 1 + 1)).one by lib_ring]
  show ψ (pw (ring (j + 1 + 1)) (ring (j + 1 + 1)).one (j + 1)) = _
  rw [pw_oneJ, h1]

/-- **J(χ, μ) J(χ∘ι, μ∘ι) = p.** -/
theorem jac_norm2 (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (χ μ : Zp (j + 1 + 1) → S)
    (hmχ : ∀ x y, χ ((ring (j + 1 + 1)).mul x y) = E.mul (χ x) (χ y)) (h1χ : χ (ring (j + 1 + 1)).one = E.one)
    (h0χ : χ (ring (j + 1 + 1)).zero = E.zero) (hsχ : sumK E χ (LL j) = E.zero)
    (hmμ : ∀ x y, μ ((ring (j + 1 + 1)).mul x y) = E.mul (μ x) (μ y)) (h1μ : μ (ring (j + 1 + 1)).one = E.one)
    (h0μ : μ (ring (j + 1 + 1)).zero = E.zero) (hsμ : sumK E μ (LL j) = E.zero)
    (hsν : sumK E (fun a => E.mul (χ a) (μ a)) (LL j) = E.zero)
    (hsν' : sumK E (fun a => E.mul (χ (iv j a)) (μ (iv j a))) (LL j) = E.zero)
    (hcan : ∀ a b, E.mul a (E.add (Pp E j) (E.neg E.one)) = E.mul b (E.add (Pp E j) (E.neg E.one)) → a = b) :
    E.mul (J2 E j χ μ) (J2 E j (fun x => χ (iv j x)) (fun x => μ (iv j x))) = Pp E j := by
  let R := gring E (j + 1 + 1)
  let χ' : Zp (j + 1 + 1) → S := fun x => χ (iv j x)
  let μ' : Zp (j + 1 + 1) → S := fun x => μ (iv j x)
  let ν : Zp (j + 1 + 1) → S := fun x => E.mul (χ x) (μ x)
  let eχ : S := χ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))
  let eμ : S := μ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))
  have hmχ' : ∀ x y, χ' ((ring (j + 1 + 1)).mul x y) = E.mul (χ' x) (χ' y) := fun x y => by
    show χ (iv j ((ring (j + 1 + 1)).mul x y)) = _; rw [iv_mulmul, hmχ]
  have hmμ' : ∀ x y, μ' ((ring (j + 1 + 1)).mul x y) = E.mul (μ' x) (μ' y) := fun x y => by
    show μ (iv j ((ring (j + 1 + 1)).mul x y)) = _; rw [iv_mulmul, hmμ]
  have h0χ' : χ' (ring (j + 1 + 1)).zero = E.zero := by show χ (iv j _) = _; rw [iv_zero, h0χ]
  have hmν : ∀ x y, ν ((ring (j + 1 + 1)).mul x y) = E.mul (ν x) (ν y) := fun x y => by
    show E.mul (χ _) (μ _) = E.mul (E.mul (χ x) (μ x)) (E.mul (χ y) (μ y)); rw [hmχ, hmμ]; lib_ring
  have h1ν : ν (ring (j + 1 + 1)).one = E.one := by show E.mul (χ _) (μ _) = _; rw [h1χ, h1μ]; lib_ring
  have h0ν : ν (ring (j + 1 + 1)).zero = E.zero := by show E.mul (χ _) (μ _) = _; rw [h0χ]; lib_ring
  have heχ : E.mul eχ eχ = E.one := e_sq E j χ hmχ h1χ
  have heμ : E.mul eμ eμ = E.one := e_sq E j μ hmμ h1μ
  have hA : R.mul (Gv j χ) (Gv j μ) = R.mul (m0 E j (J2 E j χ μ)) (Gv j ν) := ext E (j + 1 + 1) _ _ (fun c => by
    show gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j χ) (Gv j μ)) c = gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j _) (Gv j ν)) c
    rw [jacobi_gauss E j hpr χ μ hmχ hmμ h0χ hsν c, gt_mono0]
    unfold Gv; rw [gt_tb])
  have hB : R.mul (Gv j χ') (Gv j μ') = R.mul (m0 E j (J2 E j χ' μ')) (Gv j (fun x => ν (iv j x))) :=
    ext E (j + 1 + 1) _ _ (fun c => by
      show gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j χ') (Gv j μ')) c = gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j _) (Gv j _)) c
      rw [jacobi_gauss E j hpr χ' μ' hmχ' hmμ' h0χ' hsν' c, gt_mono0]
      unfold Gv; rw [gt_tb])
  have hCχ : R.mul (Gv j χ) (Gv j χ') = R.mul (m0 E j eχ) (Xv E j) := ext E (j + 1 + 1) _ _ (fun c => by
    show gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j χ) (Gv j (fun x => χ (iv j x)))) c = gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j eχ) (Xv E j)) c
    rw [gauss_norm E j hpr χ hmχ h1χ h0χ hsχ c, gt_mono0])
  have hCμ : R.mul (Gv j μ) (Gv j μ') = R.mul (m0 E j eμ) (Xv E j) := ext E (j + 1 + 1) _ _ (fun c => by
    show gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j μ) (Gv j (fun x => μ (iv j x)))) c = gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j eμ) (Xv E j)) c
    rw [gauss_norm E j hpr μ hmμ h1μ h0μ hsμ c, gt_mono0])
  have hD : R.mul (Gv j ν) (Gv j (fun x => ν (iv j x))) = R.mul (m0 E j (E.mul eχ eμ)) (Xv E j) := ext E (j + 1 + 1) _ _ (fun c => by
    show gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j ν) (Gv j (fun x => ν (iv j x)))) c = gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j _) (Xv E j)) c
    rw [gauss_norm E j hpr ν hmν h1ν h0ν hsν c, gt_mono0])
  have hX : R.mul (Xv E j) (Xv E j) = R.mul (m0 E j (Pp E j)) (Xv E j) := XX E j
  have lhs : R.mul (R.mul (Gv j χ) (Gv j χ')) (R.mul (Gv j μ) (Gv j μ')) =
      R.mul (m0 E j (E.mul (E.mul eχ eμ) (Pp E j))) (Xv E j) := by
    rw [hCχ, hCμ]
    calc R.mul (R.mul (m0 E j eχ) (Xv E j)) (R.mul (m0 E j eμ) (Xv E j))
        = R.mul (R.mul (m0 E j eχ) (m0 E j eμ)) (R.mul (Xv E j) (Xv E j)) := by lib_ring
      _ = R.mul (m0 E j (E.mul eχ eμ)) (R.mul (m0 E j (Pp E j)) (Xv E j)) := by rw [m0_mul, hX]
      _ = R.mul (R.mul (m0 E j (E.mul eχ eμ)) (m0 E j (Pp E j))) (Xv E j) := by lib_ring
      _ = _ := by rw [m0_mul]
  have rhs : R.mul (R.mul (Gv j χ) (Gv j χ')) (R.mul (Gv j μ) (Gv j μ')) =
      R.mul (m0 E j (E.mul (E.mul (J2 E j χ μ) (J2 E j χ' μ')) (E.mul eχ eμ))) (Xv E j) := by
    calc R.mul (R.mul (Gv j χ) (Gv j χ')) (R.mul (Gv j μ) (Gv j μ'))
        = R.mul (R.mul (Gv j χ) (Gv j μ)) (R.mul (Gv j χ') (Gv j μ')) := by lib_ring
      _ = R.mul (R.mul (m0 E j (J2 E j χ μ)) (Gv j ν)) (R.mul (m0 E j (J2 E j χ' μ')) (Gv j (fun x => ν (iv j x)))) := by rw [hA, hB]
      _ = R.mul (R.mul (m0 E j (J2 E j χ μ)) (m0 E j (J2 E j χ' μ'))) (R.mul (Gv j ν) (Gv j (fun x => ν (iv j x)))) := by lib_ring
      _ = R.mul (m0 E j (E.mul (J2 E j χ μ) (J2 E j χ' μ'))) (R.mul (m0 E j (E.mul eχ eμ)) (Xv E j)) := by rw [m0_mul, hD]
      _ = R.mul (R.mul (m0 E j (E.mul (J2 E j χ μ) (J2 E j χ' μ'))) (m0 E j (E.mul eχ eμ))) (Xv E j) := by lib_ring
      _ = _ := by rw [m0_mul]
  have h00 : gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j (E.mul (E.mul eχ eμ) (Pp E j))) (Xv E j)) (ring (j + 1 + 1)).zero =
      gt E (j + 1 + 1) (gmul E (j + 1 + 1) (m0 E j (E.mul (E.mul (J2 E j χ μ) (J2 E j χ' μ')) (E.mul eχ eμ))) (Xv E j)) (ring (j + 1 + 1)).zero :=
    congrArg (fun u => gt E (j + 1 + 1) u (ring (j + 1 + 1)).zero) (lhs.symm.trans rhs)
  rw [gt_mono0, gt_mono0, gt_X] at h00
  have hd : delta E (ring (j + 1 + 1)).zero (ring (j + 1 + 1)).zero = E.one := by
    unfold delta; rw [ite_pos' _ _ rfl]
  rw [hd] at h00
  have hc : E.mul (E.mul eχ eμ) (Pp E j) = E.mul (E.mul (J2 E j χ μ) (J2 E j χ' μ')) (E.mul eχ eμ) := by
    apply hcan
    calc E.mul (E.mul (E.mul eχ eμ) (Pp E j)) (E.add (Pp E j) (E.neg E.one))
        = E.mul (E.mul (E.mul eχ eμ) (Pp E j)) (E.add (E.mul (Pp E j) E.one) (E.neg E.one)) := by lib_ring
      _ = E.mul (E.mul (E.mul (J2 E j χ μ) (J2 E j χ' μ')) (E.mul eχ eμ)) (E.add (E.mul (Pp E j) E.one) (E.neg E.one)) := h00
      _ = _ := by lib_ring
  calc E.mul (J2 E j χ μ) (J2 E j χ' μ')
      = E.mul (E.mul (E.mul (J2 E j χ μ) (J2 E j χ' μ')) (E.mul eχ eμ)) (E.mul eχ eμ) := by
        rw [show E.mul (E.mul (E.mul (J2 E j χ μ) (J2 E j χ' μ')) (E.mul eχ eμ)) (E.mul eχ eμ) =
          E.mul (E.mul (J2 E j χ μ) (J2 E j χ' μ')) (E.mul (E.mul eχ eχ) (E.mul eμ eμ)) by lib_ring, heχ, heμ]
        lib_ring
    _ = E.mul (E.mul (E.mul eχ eμ) (Pp E j)) (E.mul eχ eμ) := by rw [hc]
    _ = E.mul (Pp E j) (E.mul (E.mul eχ eχ) (E.mul eμ eμ)) := by lib_ring
    _ = Pp E j := by rw [heχ, heμ]; lib_ring

end CharSumGen

#print axioms CharSumGen.e_sq
#print axioms CharSumGen.jac_norm2
