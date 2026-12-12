/-
  lib/SymRed.lean — T46 shared library (G1745–G1749): ℓ-th power residue symbols at primes of ℤ[ζ_ℓ] above p
  (p = k m + 1 prime, ℓ = n + 2 prime ≠ p), via the residue fields of LibPhiRed.redP_ex.

    ell_dvd_units   an element of order ℓ in a finite field forces ℓ ∣ |K^×|
    sym_red         ∃ residue field K, ζ_K of order ℓ, E with |K^×| = ℓE, red(ζ) = ζ_K, and
                    red α ≠ 0 ⇒ ∃ j < ℓ, red(α)^E = ζ_K^j
    sym_red_mul     red(αβ)^E = ζ_K^(i+j)
    sym_red_zeta    red(ζ)^E = ζ_K^(E mod ℓ)
    sym_red_rat     |K| = p^e, red(a)^E = 1 when a^E ≡ 1 (mod p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FieldSym
import lib.PhiRed
import lib.RatSym
import lib.VandEval
import lib.NormDivP

namespace LibSymRed
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibMod LibPhiRed LibHeckeHom

/-- **ℓ ∣ |K^×|.** -/
theorem ell_dvd_units {T : Type} (G : LibKumTower.FFData T) (n : Nat) (w : T) (hw : pw G.K w (n + 2) = G.K.one)
    (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one) :
    ∃ E, (LibKumUnits.erase G.dec G.K.zero G.els).length = (n + 2) * E := by
  letI := G.dec
  have hw0 : w ≠ G.K.zero := LibFieldSym.w_ne_zero G.K n w hw G.one_ne
  have hU := G.fer w (LibKumUnits.mem_erase G.dec G.K.zero hw0 (G.comp w))
  generalize (LibKumUnits.erase G.dec G.K.zero G.els).length = U at hU ⊢
  have hs := spec (n + 2) U
  have hr := md_lt (Nat.succ_pos (n + 1)) U
  generalize md (n + 2) U = r at hs hr
  generalize dv (n + 2) U = a at hs
  refine ⟨a, ?_⟩
  cases r with
  | zero => exact hs
  | succ r' =>
    exfalso
    rw [hs, LibEuler.pw_add_r, LibEuler.pw_mul_r, hw, LibFermat.pw_one] at hU
    exact ho (r' + 1) (Nat.succ_pos r') hr (by rw [← hU]; lib_ring)

/-- **Residue symbols at a prime above p.** -/
theorem sym_red (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2))
    (hne : n + 2 ≠ LibEulerCrit.k m + 1) :
    ∃ T : Type, ∃ G : LibKumTower.FFData T, G.p1 = LibEulerCrit.k m ∧ ∃ w : T, ∃ E : Nat,
      pw G.K w (n + 2) = G.K.one ∧ (∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one) ∧
      IsHom (phiR n) G.K (redP G.K n w) ∧ redP G.K n w (tt LibInt.intR n) = w ∧
      (LibKumUnits.erase G.dec G.K.zero G.els).length = (n + 2) * E ∧
      ∀ α : TP Int n, redP G.K n w α ≠ G.K.zero → ∃ j, j < n + 2 ∧ pw G.K (redP G.K n w α) E = pw G.K w j := by
  obtain ⟨T, G, hpG, w, hw, ho, hh⟩ := redP_ex m hp n hl hne
  obtain ⟨E, hE⟩ := ell_dvd_units G n w hw ho
  refine ⟨T, G, hpG, w, E, hw, ho, hh, ?_, hE, fun α hα => LibFieldSym.sym_field G n w hw ho E hE _ hα⟩
  exact LibVandEval.evq_t LibInt.intR G.K (castZ G.K) (castZ_hom G.K) n hn w

/-- **Multiplicativity.** -/
theorem sym_red_mul {T : Type} (K : CRing T) (n : Nat) (w : T) (hh : IsHom (phiR n) K (redP K n w)) (E i j : Nat)
    (α β : TP Int n) (hα : pw K (redP K n w α) E = pw K w i) (hβ : pw K (redP K n w β) E = pw K w j) :
    pw K (redP K n w ((phiR n).mul α β)) E = pw K w (i + j) := by
  rw [hh.2.2.2]; exact LibFieldSym.sym_mul_field K _ _ w E i j hα hβ

/-- **Symbol of ζ.** -/
theorem sym_red_zeta {T : Type} (K : CRing T) (n : Nat) (w : T) (hw : pw K w (n + 2) = K.one) (E : Nat) :
    pw K w E = pw K w (md (n + 2) E) := by
  conv => lhs; rw [spec (n + 2) E]
  rw [LibEuler.pw_add_r, LibEuler.pw_mul_r, hw, LibFermat.pw_one]; lib_ring

/-- **Rational integers: a^E ≡ 1 (mod p) ⇒ red(a)^E = 1.** -/
theorem sym_red_rat {T : Type} (G : LibKumTower.FFData T) (n : Nat) (w : T) (E : Nat) (a c : Int)
    (hc : pw LibInt.intR a E = LibInt.intR.add LibInt.intR.one (LibInt.intR.mul c (Int.ofNat (G.p1 + 1)))) :
    pw G.K (redP G.K n w (mono LibInt.intR n 0 a)) E = G.K.one := by
  have hz := castZ_hom G.K
  rw [show redP G.K n w (mono LibInt.intR n 0 a) = castZ G.K a from
      LibNormDivP.evq_mono LibInt.intR G.K n (castZ G.K) hz w a,
    ← LibFrobCyc.hom_pw LibInt.intR G.K _ hz, hc, hz.2.2.1, hz.2.2.2, hz.2.1,
    show castZ G.K (Int.ofNat (G.p1 + 1)) = castN G.K (G.p1 + 1) from rfl, G.hch]
  lib_ring

end LibSymRed

#print axioms LibSymRed.ell_dvd_units
#print axioms LibSymRed.sym_red
#print axioms LibSymRed.sym_red_mul
#print axioms LibSymRed.sym_red_zeta
#print axioms LibSymRed.sym_red_rat
