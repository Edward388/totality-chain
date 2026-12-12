/-
  lib/ConjProd.lean — T46 shared library (G1646): the norm of ℤ[ζ_ℓ] is the product of the Galois conjugates,
  N(A) = Π_{a=1}^{ℓ−1} σ_a(A) as elements of ℤ[ζ_ℓ] (ℓ = n + 2 prime, n ≥ 1).
  Route: X = Πσ_a A − N(A) reduces to 0 at every root ζ^(k+1) of every residue field of odd characteristic p ≠ ℓ
  (norm_prod_phi applied to the primitive root ζ^(k+1)); hence p ∣ Tr(X σ_{−1} X) for all such p, so Tr = 0 and X = 0 (TrPos).

    inv_ell        0 < a < ℓ ⇒ ∃ b q, a b = 1 + q ℓ
    ord_pow        ζ of order ℓ, a invertible mod ℓ ⇒ ζ^a has order ℓ
    hom_pF, pF_ext products under ring maps / pointwise equal factors
    cprod          Π_{j ≤ n} σ_{j+1}(A)
    red_cprod      red_w(Πσ A) = castZ N(A) for every primitive ℓ-th root w
    conj_prod      Π_{a=1}^{ℓ−1} σ_a(A) = N(A)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TrPos
import lib.NormProdPhi
import lib.TraceFF
import lib.IntZeroAllP
import lib.CRT

namespace LibConjProd
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibTracePhi LibNormPhi
  LibVandEval LibHeckeHom

theorem inv_ell (n : Nat) (hl : LibPrimePow.Prime (n + 2)) (a : Nat) (ha0 : 0 < a) (ha : a < n + 2) :
    ∃ b q, a * b = 1 + q * (n + 2) := by
  have hc : ∀ d, d ∣ a → d ∣ n + 2 → d = 1 := fun d h1 h2 => by
    cases hl.2 d h2 with
    | inl e => exact e
    | inr e =>
      rw [e] at h1
      obtain ⟨c, hc⟩ := h1
      cases c with
      | zero => rw [hc] at ha0; exact absurd ha0 (Nat.lt_irrefl 0)
      | succ c' =>
        have : n + 2 ≤ a := by rw [hc]; show n + 2 ≤ (n + 2) * c' + (n + 2); exact Nat.le_add_left _ _
        exact absurd (Nat.lt_of_lt_of_le ha this) (Nat.lt_irrefl _)
  have hpos : 0 < n + 2 := Nat.succ_pos (n + 1)
  obtain ⟨s, hs⟩ := LibCRT.inv_mod hpos hc
  rw [LibMod.md_of_lt hpos (show 1 < n + 2 from Nat.succ_lt_succ (Nat.succ_pos n))] at hs
  have hsp := LibMod.spec (n + 2) (a * s)
  rw [hs] at hsp
  generalize LibMod.dv (n + 2) (a * s) = q at hsp
  exact ⟨s, q, hsp.trans (by lib_nat)⟩

section Gen
variable {R : Type} (K : CRing R)

theorem ord_pow (n : Nat) (ζ : R) (hζ : pw K ζ (n + 2) = K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw K ζ i ≠ K.one)
    (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) : ∀ i, 0 < i → i < n + 2 → pw K (pw K ζ a) i ≠ K.one := fun i hi0 hi => by
  obtain ⟨Q, Rr, hQ, hR0, hR⟩ := LibTraceGal.not_dvd_ak n a b q i hab hi0 hi
  rw [← LibEuler.pw_mul_r, hQ, LibEuler.pw_add_r, Nat.mul_comm Q (n + 2), LibEuler.pw_mul_r, hζ, LibFermat.pw_one]
  rw [show K.mul K.one (pw K ζ Rr) = pw K ζ Rr by lib_ring]
  exact ho Rr hR0 hR

theorem hom_pF {S : Type} (L : CRing S) (φ : R → S) (hφ : IsHom K L φ) : ∀ k (c : Nat → R), φ (pF K c k) = pF L (fun j => φ (c j)) k
  | 0, _ => hφ.2.1
  | k + 1, c => by
    show φ (K.mul (c 0) (pF K (fun i => c (i + 1)) k)) = L.mul (φ (c 0)) (pF L (fun i => φ (c (i + 1))) k)
    rw [hφ.2.2.2, hom_pF L φ hφ k]

theorem pF_ext : ∀ k (c c' : Nat → R), (∀ j, j < k → c j = c' j) → pF K c k = pF K c' k
  | 0, _, _, _ => rfl
  | k + 1, c, c', h => by
    show K.mul (c 0) (pF K (fun i => c (i + 1)) k) = K.mul (c' 0) (pF K (fun i => c' (i + 1)) k)
    rw [h 0 (Nat.succ_pos k), pF_ext k _ _ (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]

end Gen

variable (n : Nat)

/-- Π_{a=1}^{ℓ−1} σ_a(A) -/
def cprod (A : TP Int n) : TP Int n := pF (phiR n) (fun j => sig n (j + 1) A) (n + 1)

theorem red_cprod (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) {R : Type} (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero)
    (w : R) (hw : pw K w (n + 2) = K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw K w i ≠ K.one) (A : TP Int n) :
    redP K n w (cprod n A) = castZ K (nP n A) := by
  have hw1 : w ≠ K.one := fun e => ho 1 (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos n)) (by
    show K.mul K.one w = K.one; rw [e]; lib_ring)
  rw [cprod, hom_pF (phiR n) K _ (redP_hom K hK n w hw hw1), LibNormProdPhi.norm_prod_phi K hK h10 n hn w hw ho A]
  refine pF_ext K (n + 1) _ _ (fun j hj => ?_)
  obtain ⟨b, q, hab⟩ := inv_ell n hl (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
  exact red_sig K hK n hn (j + 1) b q hab w hw hw1 (ho (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)) A

/-- **N(A) = Π_{a=1}^{ℓ−1} σ_a(A).** -/
theorem conj_prod (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n) :
    cprod n A = mono LibInt.intR n 0 (nP n A) := by
  let X := (phiR n).add (cprod n A) ((phiR n).neg (mono LibInt.intR n 0 (nP n A)))
  have hT : trP n ((phiR n).mul X (sig n (n + 1) X)) = 0 := by
    refine LibIntZeroAllP.zero_of_all _ (n + 2) (fun m hp hne => ?_)
    obtain ⟨T, G, hpG, ζ, hζ, ho, _⟩ := redP_ex m hp n hl (fun e => hne e.symm)
    have hX : ∀ k, k < n + 1 → redP G.K n (pw G.K ζ (k + 1)) X = G.K.zero := fun k hk => by
      obtain ⟨b, q, hab⟩ := inv_ell n hl (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk)
      have hw : pw G.K (pw G.K ζ (k + 1)) (n + 2) = G.K.one := by
        rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hζ]; exact LibFermat.pw_one G.K _
      have how := ord_pow G.K n ζ hζ ho (k + 1) b q hab
      have hw1 : pw G.K ζ (k + 1) ≠ G.K.one := ho (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk)
      have hh := redP_hom G.K G.nozd n _ hw hw1
      show redP G.K n _ ((phiR n).add _ ((phiR n).neg _)) = _
      rw [hh.2.2.1, LibFrobCyc.hom_neg (phiR n) G.K _ hh, red_cprod n hn hl G.K G.nozd G.one_ne _ hw how A]
      rw [show redP G.K n (pw G.K ζ (k + 1)) (mono LibInt.intR n 0 (nP n A)) = castZ G.K (nP n A) from
        LibNormDivP.evq_mono LibInt.intR G.K n (castZ G.K) (castZ_hom G.K) _ (nP n A)]
      generalize castZ G.K (nP n A) = u; lib_ring
    have hs := LibTraceFF.trace_sum_phi G.K G.nozd G.one_ne n hn ζ hζ ho ((phiR n).mul X (sig n (n + 1) X))
    have h0 : sum (toSemi G.K) (fun j => redP G.K n (pw G.K ζ (j + 1)) ((phiR n).mul X (sig n (n + 1) X))) (rng (n + 1)) = G.K.zero := by
      refine (sum_ext_mem (toSemi G.K) _ (fun _ => G.K.zero) (rng (n + 1)) (fun j hj => ?_)).trans (sum_zero (toSemi G.K) _)
      have hw1 : pw G.K ζ (j + 1) ≠ G.K.one := ho (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ (LibBinom.mem_rng hj))
      have hw : pw G.K (pw G.K ζ (j + 1)) (n + 2) = G.K.one := by
        rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hζ]; exact LibFermat.pw_one G.K _
      rw [(redP_hom G.K G.nozd n _ hw hw1).2.2.2, hX j (LibBinom.mem_rng hj)]
      generalize redP G.K n _ (sig n (n + 1) X) = u; lib_ring
    rw [h0] at hs
    obtain ⟨c, hc⟩ := LibIntDvdCast.castZ_zero_dvd G.K G.p1 G.hp G.hch G.one_ne _ hs
    rw [hpG] at hc
    exact ⟨c, hc⟩
  have hX0 := LibTrPos.tr_zero_imp n hn hl X hT
  have e : cprod n A = (phiR n).add X (mono LibInt.intR n 0 (nP n A)) := by
    show _ = (phiR n).add ((phiR n).add (cprod n A) ((phiR n).neg (mono LibInt.intR n 0 (nP n A)))) _
    generalize cprod n A = u; generalize mono LibInt.intR n 0 (nP n A) = v; lib_ring
  rw [e, hX0]; generalize mono LibInt.intR n 0 (nP n A) = v; lib_ring

end LibConjProd

#print axioms LibConjProd.inv_ell
#print axioms LibConjProd.ord_pow
#print axioms LibConjProd.hom_pF
#print axioms LibConjProd.pF_ext
#print axioms LibConjProd.red_cprod
#print axioms LibConjProd.conj_prod
