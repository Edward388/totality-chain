/-
  lib/SymFrob.lean — T46 shared library (G1780–G1784): Frobenius and exponent sums for residue symbols on ℤ[ζ_ℓ]
  (ℓ = n + 2, K of characteristic p = p1 + 1, w with w^ℓ = 1, w ≠ 1).

    frob_redP       red_w(σ_p α) = red_w(α)^p
    sym_frob        red_w(σ_p α)^E = (red_w(α)^E)^p
    sym_frob_exp    red_w(α)^E = w^j ⇒ red_w(σ_p α)^E = w^(jp)
    sN, pF_exp      Π_a w^(j_a) = w^(Σ j_a)
    sym_unit_sum    N ε = 1, red_{w^(a+1)}(ε)^E = w^(j_a) ⇒ ℓ ∣ Σ_a j_a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymGal
import lib.SymCrit
import lib.FrobCyc

namespace LibSymFrob
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibHeckeHom LibVandEval LibNormPhi

/-- **Frobenius: red(σ_p α) = red(α)^p.** -/
theorem frob_redP {R : Type} (K : CRing R) (hK : NoZD K) (n : Nat) (hn : 1 ≤ n) (p1 : Nat) (hp : LibZp.Prime1 p1)
    (hc : castN K (p1 + 1) = K.zero) (b q : Nat) (hab : (p1 + 1) * b = 1 + q * (n + 2))
    (w : R) (hw : pw K w (n + 2) = K.one) (h1 : w ≠ K.one) (α : TP Int n) :
    redP K n w (sig n (p1 + 1) α) = pw K (redP K n w α) (p1 + 1) := by
  have hh := redP_hom K hK n w hw h1
  refine LibFrobCyc.hom_ext LibInt.intR K n (phig n) (phig_supp n) hn (fun A => redP K n w (sig n (p1 + 1) A))
    (fun A => pw K (redP K n w A) (p1 + 1))
    (LibFrobCyc.hom_comp (phiR n) (phiR n) K _ _ (sig_hom n hn (p1 + 1) b q hab) hh)
    (LibFrobCyc.hom_comp (phiR n) K K _ _ hh (LibFrobCyc.frob_hom K p1 hp hc)) (fun c => ?_) ?_ α
  · show redP K n w (sig n (p1 + 1) (mono LibInt.intR n 0 c)) = pw K (redP K n w (mono LibInt.intR n 0 c)) (p1 + 1)
    rw [sig_c, LibFrobCyc.hom_castZ (phiR n) K _ hh,
      show redP K n w (mono LibInt.intR n 0 c) = castZ K c from LibNormDivP.evq_mono LibInt.intR K n (castZ K) (castZ_hom K) w c,
      LibFrobCastZ.castZ_frob K p1 hp hc]
  · show redP K n w (sig n (p1 + 1) (tt LibInt.intR n)) = pw K (redP K n w (tt LibInt.intR n)) (p1 + 1)
    rw [sig_t n hn (p1 + 1), LibFrobCyc.hom_pw (phiR n) K _ hh]

/-- **Symbol of σ_p α.** -/
theorem sym_frob {R : Type} (K : CRing R) (hK : NoZD K) (n : Nat) (hn : 1 ≤ n) (p1 : Nat) (hp : LibZp.Prime1 p1)
    (hc : castN K (p1 + 1) = K.zero) (b q : Nat) (hab : (p1 + 1) * b = 1 + q * (n + 2))
    (w : R) (hw : pw K w (n + 2) = K.one) (h1 : w ≠ K.one) (E : Nat) (α : TP Int n) :
    pw K (redP K n w (sig n (p1 + 1) α)) E = pw K (pw K (redP K n w α) E) (p1 + 1) := by
  rw [frob_redP K hK n hn p1 hp hc b q hab w hw h1 α, ← LibEuler.pw_mul_r, ← LibEuler.pw_mul_r, Nat.mul_comm]

theorem sym_frob_exp {R : Type} (K : CRing R) (hK : NoZD K) (n : Nat) (hn : 1 ≤ n) (p1 : Nat) (hp : LibZp.Prime1 p1)
    (hc : castN K (p1 + 1) = K.zero) (b q : Nat) (hab : (p1 + 1) * b = 1 + q * (n + 2))
    (w : R) (hw : pw K w (n + 2) = K.one) (h1 : w ≠ K.one) (E j : Nat) (α : TP Int n) (h : pw K (redP K n w α) E = pw K w j) :
    pw K (redP K n w (sig n (p1 + 1) α)) E = pw K w (j * (p1 + 1)) := by
  rw [sym_frob K hK n hn p1 hp hc b q hab w hw h1 E α, h, ← LibEuler.pw_mul_r]

/-- Σ_{a<k} j_a, in the shape of pF. -/
def sN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, j => j 0 + sN k (fun i => j (i + 1))

theorem pF_exp {R : Type} (K : CRing R) (w : R) : ∀ k (j : Nat → Nat), pF K (fun a => pw K w (j a)) k = pw K w (sN k j)
  | 0, _ => rfl
  | k + 1, j => by
    show K.mul (pw K w (j 0)) (pF K (fun a => pw K w (j (a + 1))) k) = pw K w (j 0 + sN k (fun i => j (i + 1)))
    rw [pF_exp K w k (fun i => j (i + 1)), LibEuler.pw_add_r]

/-- **N ε = 1 ⇒ ℓ ∣ Σ_a j_a.** -/
theorem sym_unit_sum (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) {T : Type} (G : LibKumTower.FFData T)
    (w : T) (hw : pw G.K w (n + 2) = G.K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one) (E : Nat)
    (A : TP Int n) (hN : nP n A = 1) (j : Nat → Nat)
    (hj : ∀ a, a < n + 1 → pw G.K (redP G.K n (pw G.K w (a + 1)) A) E = pw G.K w (j a)) :
    ∃ c, sN (n + 1) j = (n + 2) * c := by
  refine LibSymCrit.sym_exp_sum G n w hw ho _ ?_
  rw [← pF_exp G.K w (n + 1) j, ← LibSymGal.sym_unit_prod n hn hl G.K G.nozd G.one_ne w hw ho E A hN]
  exact LibConjProd.pF_ext G.K (n + 1) _ _ (fun a ha => (hj a ha).symm)

end LibSymFrob

#print axioms LibSymFrob.frob_redP
#print axioms LibSymFrob.sym_frob
#print axioms LibSymFrob.sym_frob_exp
#print axioms LibSymFrob.pF_exp
#print axioms LibSymFrob.sym_unit_sum
