/-
  lib/SymGal.lean — T46 shared library (G1750–G1754): Galois behaviour of residue symbols on ℤ[ζ_ℓ]
  (ℓ = n + 2 prime, K an integral domain containing w of order ℓ).

    red_conj_prod   Π_{a=1}^{ℓ−1} red_{w^a}(α) = castZ N(α)
    pF_pw           Π c_j^E = (Π c_j)^E
    sym_norm        Π_a red_{w^a}(α)^E = castZ(N α)^E
    sym_unit_prod   N(ε) = 1 ⇒ Π_a red_{w^a}(ε)^E = 1
    sym_conj        red_w(σ_a α)^E = red_{w^a}(α)^E
  (red_w ∘ σ_a = red_{w^a} is LibSigmaPhi.red_sig.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjProd

namespace LibSymGal
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibNormPhi LibConjProd LibVandEval LibHeckeHom

section Gen
variable {R : Type} (K : CRing R)

theorem pF_pw (E : Nat) : ∀ k (c : Nat → R), pF K (fun j => pw K (c j) E) k = pw K (pF K c k) E
  | 0, _ => (LibFermat.pw_one K E).symm
  | k + 1, c => by
    show K.mul (pw K (c 0) E) (pF K (fun i => pw K (c (i + 1)) E) k) = pw K (K.mul (c 0) (pF K (fun i => c (i + 1)) k)) E
    rw [pF_pw E k (fun i => c (i + 1)), LibEuler.mul_pw_r]
end Gen

variable (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) {R : Type} (K : CRing R) (hK : NoZD K)
  (h10 : K.one ≠ K.zero) (w : R) (hw : pw K w (n + 2) = K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw K w i ≠ K.one)

include hn hl hK h10 hw ho in
/-- **Π_a red_{w^a}(α) = castZ N(α).** -/
theorem red_conj_prod (A : TP Int n) :
    pF K (fun j => redP K n (pw K w (j + 1)) A) (n + 1) = castZ K (nP n A) := by
  have hw1 : w ≠ K.one := fun e => ho 1 (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos n)) (by
    show K.mul K.one w = K.one; rw [e]; lib_ring)
  rw [← red_cprod n hn hl K hK h10 w hw ho A, cprod, hom_pF (phiR n) K _ (redP_hom K hK n w hw hw1)]
  refine pF_ext K (n + 1) _ _ (fun j hj => ?_)
  obtain ⟨b, q, hab⟩ := inv_ell n hl (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
  exact (red_sig K hK n hn (j + 1) b q hab w hw hw1 (ho (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)) A).symm

include hn hl hK h10 hw ho in
/-- **Π_a red_{w^a}(α)^E = castZ(N α)^E.** -/
theorem sym_norm (E : Nat) (A : TP Int n) :
    pF K (fun j => pw K (redP K n (pw K w (j + 1)) A) E) (n + 1) = pw K (castZ K (nP n A)) E := by
  rw [pF_pw K E (n + 1) (fun j => redP K n (pw K w (j + 1)) A), red_conj_prod n hn hl K hK h10 w hw ho A]

include hn hl hK h10 hw ho in
/-- **N(ε) = 1 ⇒ Π_a red_{w^a}(ε)^E = 1.** -/
theorem sym_unit_prod (E : Nat) (A : TP Int n) (hN : nP n A = 1) :
    pF K (fun j => pw K (redP K n (pw K w (j + 1)) A) E) (n + 1) = K.one := by
  rw [sym_norm n hn hl K hK h10 w hw ho E A, hN, show castZ K 1 = K.one from (castZ_hom K).2.1]
  exact LibFermat.pw_one K E

include hn hK hw ho in
/-- **red_w(σ_a α)^E = red_{w^a}(α)^E.** -/
theorem sym_conj (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (ha0 : 0 < a) (ha : a < n + 2) (E : Nat) (A : TP Int n) :
    pw K (redP K n w (sig n a A)) E = pw K (redP K n (pw K w a) A) E := by
  have hw1 : w ≠ K.one := fun e => ho 1 (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos n)) (by
    show K.mul K.one w = K.one; rw [e]; lib_ring)
  rw [red_sig K hK n hn a b q hab w hw hw1 (ho a ha0 ha) A]

end LibSymGal

#print axioms LibSymGal.pF_pw
#print axioms LibSymGal.red_conj_prod
#print axioms LibSymGal.sym_norm
#print axioms LibSymGal.sym_unit_prod
#print axioms LibSymGal.sym_conj
