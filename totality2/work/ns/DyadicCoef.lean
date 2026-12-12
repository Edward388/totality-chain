/-
  ns/DyadicCoef.lean — T37 cycle 1175 (goal G762): mode-by-mode Cauchy with an explicit modulus for the step-halving
  solutions, over an ordered ring — the data of a constructive (Bishop-style) limit without real numbers.
    term_le     r ∈ l, all terms ≥ 0  ⇒  f r ≤ Σ_{l} f
    dyadic_from Q(x_{j+i+1} − x_{j+i}) ≤ C·(k₀hʲ)·hⁱ for all i  ⇒  Q(x_{j+J} − x_j) ≤ c_p·(C·(k₀hʲ)·c_r)
    coef_cauchy for every mode r ∈ l: μ_r·|x_{j+J,r} − x_{j,r}|² ≤ c_p·(C·(k₀hʲ)·c_r)
  With μ = νw (enstrophy weight, w_r ≥ 1) and h = 1/2: every Fourier coefficient of the step-halving sequence
  (StepCauchy) moves by at most 12·C·k₀·2^{−j}/ν after level j, uniformly in J and in the truncation.

  Lean 4 core plus ns/Dyadic.
-/
import ns.Dyadic

namespace DyadicCoef
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin ForceBound EnstDiff TimeLipN WCS EnstGronwall
  ForceBilin ForceDiff Dyadic

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem term_le (f : I → R) (hf : ∀ r, O.nn (f r)) : ∀ (l : List I) (r : I), r ∈ l → Le K O.toCone (f r) (lsum K f l)
  | [], _, h => nomatch h
  | x :: l, r, h => by
    cases h with
    | head => exact ⟨lsum K f l, lsum_nn K O.toCone _ hf l, rfl⟩
    | tail _ h' =>
      have ih := term_le f hf l r h'
      refine le_trans' K O.toCone _ _ _ ih ⟨f x, hf x, ?_⟩
      show K.add (lsum K f l) (f x) = K.add (f x) (lsum K f l)
      lib_ring

theorem pwr_add (h : R) (j : Nat) : ∀ i, pwr K h (j + i) = K.mul (pwr K h j) (pwr K h i)
  | 0 => by show pwr K h j = K.mul (pwr K h j) K.one; lib_ring
  | i + 1 => by
    show K.mul h (pwr K h (j + i)) = K.mul (pwr K h j) (K.mul h (pwr K h i))
    rw [pwr_add h j i]; lib_ring

theorem dyadic_from (l : List I) (μ : I → R) (hμ : ∀ r, O.nn (μ r)) (x : Nat → I → V3 R) (C k0 h p q cp cr : R)
    (hC : O.nn C) (hk0 : O.nn k0) (hh : O.nn h) (hp : O.nn p) (hq : O.nn q) (hcp : O.nn cp) (hcr : O.nn cr)
    (hpq : K.mul p q = K.one) (hgp : K.mul cp (K.add K.one (K.neg p)) = K.one)
    (hgr : K.mul cr (K.add K.one (K.neg (K.mul q h))) = K.one)
    (hd : ∀ i, Le K O.toCone (lsum K (fun r => K.mul (μ r) (dot3 K (dF K (x (i + 1)) (x i) r) (dF K (x (i + 1)) (x i) r))) l)
      (K.mul C (K.mul k0 (pwr K h i)))) (j J : Nat) :
    Le K O.toCone (lsum K (fun r => K.mul (μ r) (dot3 K (sub3 K (x (j + J) r) (x j r)) (sub3 K (x (j + J) r) (x j r)))) l)
      (K.mul cp (K.mul C (K.mul (K.mul k0 (pwr K h j)) cr))) := by
  have d := dyadic K O l μ hμ (fun i => x (j + i)) C (K.mul k0 (pwr K h j)) h p q cp cr hC
    (O.nn_mul _ _ hk0 (Dyadic.pwr_nn K O h hh j)) hh hp hq hcp hcr hpq hgp hgr (fun i => by
      have e := hd (j + i)
      rw [pwr_add K h j i] at e
      refine le_trans' K O.toCone _ _ _ e ⟨K.zero, O.nn_zero, ?_⟩
      lib_ring) J
  exact d

theorem coef_cauchy (l : List I) (μ : I → R) (hμ : ∀ r, O.nn (μ r)) (x : Nat → I → V3 R) (C k0 h p q cp cr : R)
    (hC : O.nn C) (hk0 : O.nn k0) (hh : O.nn h) (hp : O.nn p) (hq : O.nn q) (hcp : O.nn cp) (hcr : O.nn cr)
    (hpq : K.mul p q = K.one) (hgp : K.mul cp (K.add K.one (K.neg p)) = K.one)
    (hgr : K.mul cr (K.add K.one (K.neg (K.mul q h))) = K.one)
    (hd : ∀ i, Le K O.toCone (lsum K (fun r => K.mul (μ r) (dot3 K (dF K (x (i + 1)) (x i) r) (dF K (x (i + 1)) (x i) r))) l)
      (K.mul C (K.mul k0 (pwr K h i)))) (j J : Nat) (r : I) (hr : r ∈ l) :
    Le K O.toCone (K.mul (μ r) (dot3 K (sub3 K (x (j + J) r) (x j r)) (sub3 K (x (j + J) r) (x j r))))
      (K.mul cp (K.mul C (K.mul (K.mul k0 (pwr K h j)) cr))) :=
  le_trans' K O.toCone _ _ _
    (term_le K O (fun r => K.mul (μ r) (dot3 K (sub3 K (x (j + J) r) (x j r)) (sub3 K (x (j + J) r) (x j r))))
      (fun r => O.nn_mul _ _ (hμ r) (dot3_nn K O.toCone _)) l r hr)
    (dyadic_from K O l μ hμ x C k0 h p q cp cr hC hk0 hh hp hq hcp hcr hpq hgp hgr hd j J)

end Gen

end DyadicCoef

#print axioms DyadicCoef.term_le
#print axioms DyadicCoef.pwr_add
#print axioms DyadicCoef.dyadic_from
#print axioms DyadicCoef.coef_cauchy
