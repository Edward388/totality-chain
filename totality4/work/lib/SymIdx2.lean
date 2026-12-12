/-
  lib/SymIdx2.lean — T46 shared library (G1800–G1804): rules for the symbol exponent function LibSymIdx.idx
  (finite field, |K^×| = ℓE, w of order ℓ, ℓ = n + 2).

    idx_pow         idx(x^k) = (k·idx x) mod ℓ
    idx_inv         x x′ = 1 ⇒ (idx x + idx x′) mod ℓ = 0
    idx_pow_ell     idx(y^ℓ) = 0
    idx_surj        ∀ j < ℓ, ∃ x ≠ 0, idx x = j
    pF_zero         a factor 0 makes the product 0
    idx_unit_sum    ℤ[ζ_ℓ]: N ε = 1 ⇒ ℓ ∣ Σ_a idx(red_{w^(a+1)} ε)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymIdx
import lib.SymFrob

namespace LibSymIdx2
open DetChain LibRing LibMod LibKumTower LibKumUnits LibSymIdx LibTPoly LibPhiRed LibVandEval

variable {T : Type} (G : FFData T) (n E : Nat) (w : T)
  (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E) (hw : pw G.K w (n + 2) = G.K.one)
  (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one)

include hU hw ho in
theorem idx_pow (x : T) (hx : x ≠ G.K.zero) (k : Nat) : idx G n E w (pw G.K x k) = md (n + 2) (idx G n E w x * k) := by
  obtain ⟨h1, e1⟩ := idx_spec G n E w hU hw ho x hx
  obtain ⟨h2, e2⟩ := idx_spec G n E w hU hw ho _ (LibSymSurj.pw_ne_zero G x hx k)
  have e := (LibSymExp.sym_pow_k G.K w x E _ k e1).trans (LibSymRed.sym_red_zeta G.K n w hw _)
  exact LibFieldSym.w_inj G.K G.nozd n w hw ho G.one_ne _ _ h2 (md_lt (Nat.succ_pos (n + 1)) _) (e2.symm.trans e)

include hU hw ho in
theorem idx_inv (x x' : T) (hxx : G.K.mul x x' = G.K.one) : md (n + 2) (idx G n E w x + idx G n E w x') = 0 := by
  have hx : x ≠ G.K.zero := fun h => G.one_ne (by rw [← hxx, h]; lib_ring)
  have hx' : x' ≠ G.K.zero := fun h => G.one_ne (by rw [← hxx, h]; lib_ring)
  rw [← idx_mul G n E w hU hw ho x x' hx hx', hxx]; exact idx_one G n E w hU hw ho

include hU hw ho in
theorem idx_pow_ell (y : T) (hy : y ≠ G.K.zero) : idx G n E w (pw G.K y (n + 2)) = 0 :=
  (idx_zero G n E w hU hw ho _ (LibSymSurj.pw_ne_zero G y hy _)).2 (LibSymCrit.sym_pow_ell G n E hU y hy)

include hU hw ho in
theorem idx_surj (j : Nat) (hj : j < n + 2) : ∃ x, x ≠ G.K.zero ∧ idx G n E w x = j := by
  obtain ⟨x, hx, e⟩ := LibSymSurj.sym_surj G n E hU w hw j
  obtain ⟨h1, e1⟩ := idx_spec G n E w hU hw ho x hx
  exact ⟨x, hx, LibFieldSym.w_inj G.K G.nozd n w hw ho G.one_ne _ _ h1 hj (e1.symm.trans e)⟩

theorem pF_zero {R : Type} (K : CRing R) : ∀ k (c : Nat → R) a, a < k → c a = K.zero → pF K c k = K.zero
  | 0, _, a, h, _ => absurd h (Nat.not_succ_le_zero a)
  | k + 1, c, 0, _, h => by
    show K.mul (c 0) (pF K (fun i => c (i + 1)) k) = K.zero
    rw [h]; generalize pF K (fun i => c (i + 1)) k = u; lib_ring
  | k + 1, c, a + 1, ha, h => by
    show K.mul (c 0) (pF K (fun i => c (i + 1)) k) = K.zero
    rw [pF_zero K k (fun i => c (i + 1)) a (Nat.lt_of_succ_lt_succ ha) h]; generalize c 0 = u; lib_ring

include hU hw ho in
/-- **Norm-one units: the symbol exponents at the conjugate primes sum to a multiple of ℓ.** -/
theorem idx_unit_sum (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n) (hN : LibNormPhi.nP n A = 1) :
    ∃ c, LibSymFrob.sN (n + 1) (fun a => idx G n E w (redP G.K n (pw G.K w (a + 1)) A)) = (n + 2) * c := by
  have hP := LibSymGal.red_conj_prod n hn hl G.K G.nozd G.one_ne w hw ho A
  rw [hN, show castZ G.K 1 = G.K.one from (LibHeckeHom.castZ_hom G.K).2.1] at hP
  refine LibSymFrob.sym_unit_sum n hn hl G w hw ho E A hN _ (fun a ha => ?_)
  have h0 : redP G.K n (pw G.K w (a + 1)) A ≠ G.K.zero := fun h =>
    G.one_ne (hP.symm.trans (pF_zero G.K (n + 1) _ a ha h))
  exact (idx_spec G n E w hU hw ho _ h0).2

end LibSymIdx2

#print axioms LibSymIdx2.idx_pow
#print axioms LibSymIdx2.idx_inv
#print axioms LibSymIdx2.idx_pow_ell
#print axioms LibSymIdx2.idx_surj
#print axioms LibSymIdx2.pF_zero
#print axioms LibSymIdx2.idx_unit_sum
