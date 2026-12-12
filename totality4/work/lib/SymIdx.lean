/-
  lib/SymIdx.lean — T46 shared library (G1795–G1799): the ℓ-th power residue symbol as an exponent function
  (K a commutative ring with decidable equality, w with w^ℓ = 1, ℓ = n + 2).

    fi y N          first j < N with y = w^j (N if none); fi_spec
    idx x           fi (x^E) ℓ — the symbol exponent, computable
    idx_spec        finite field, |K^×| = ℓE, x ≠ 0 ⇒ idx x < ℓ ∧ x^E = w^(idx x)
    idx_mul         idx(xy) = (idx x + idx y) mod ℓ
    idx_one         idx 1 = 0
    idx_zero        idx x = 0 ⇔ x^E = 1
    fp_ell_dvd      w ∈ 𝔽_p of order ℓ ⇒ ℓ ∣ p − 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymCrit
import lib.SymExp
import lib.RatSym
import lib.SymSurj

namespace LibSymIdx
open DetChain LibRing LibMod LibKumTower LibKumUnits

def sel : Bool → Nat → Nat → Nat
  | true, a, _ => a
  | false, _, b => b

section Gen
variable {R : Type} [DecidableEq R] (K : CRing R) (w : R)

/-- first j < N with y = w^j, else N -/
def fi (y : R) : Nat → Nat
  | 0 => 0
  | N + 1 => sel (decide (fi y N < N)) (fi y N) (sel (decide (y = pw K w N)) N (N + 1))

theorem fi_spec (y : R) : ∀ N, (fi K w y N < N ∧ y = pw K w (fi K w y N)) ∨ (fi K w y N = N ∧ ∀ j, j < N → y ≠ pw K w j)
  | 0 => Or.inr ⟨rfl, fun j hj => absurd hj (Nat.not_succ_le_zero j)⟩
  | N + 1 => by
    have u : fi K w y (N + 1) = sel (decide (fi K w y N < N)) (fi K w y N) (sel (decide (y = pw K w N)) N (N + 1)) := rfl
    cases h1 : decide (fi K w y N < N) with
    | true =>
      have hl := of_decide_eq_true h1
      have e : fi K w y (N + 1) = fi K w y N := by rw [u, h1]; rfl
      rw [e]
      cases fi_spec y N with
      | inl h => exact Or.inl ⟨Nat.lt_succ_of_lt h.1, h.2⟩
      | inr h => rw [h.1] at hl; exact absurd hl (Nat.lt_irrefl N)
    | false =>
      have hl := of_decide_eq_false h1
      have hn : ∀ j, j < N → y ≠ pw K w j := by
        cases fi_spec y N with
        | inl h => exact absurd h.1 hl
        | inr h => exact h.2
      cases h2 : decide (y = pw K w N) with
      | true =>
        have e : fi K w y (N + 1) = N := by rw [u, h1, h2]; rfl
        rw [e]; exact Or.inl ⟨Nat.lt_succ_self N, of_decide_eq_true h2⟩
      | false =>
        have e : fi K w y (N + 1) = N + 1 := by rw [u, h1, h2]; rfl
        rw [e]
        refine Or.inr ⟨rfl, fun j hj => ?_⟩
        cases Nat.lt_or_ge j N with
        | inl h => exact hn j h
        | inr h => rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) h]; exact of_decide_eq_false h2

theorem fi_found (y : R) (N j : Nat) (hj : j < N) (e : y = pw K w j) : fi K w y N < N ∧ y = pw K w (fi K w y N) := by
  cases fi_spec K w y N with
  | inl h => exact h
  | inr h => exact absurd e (h.2 j hj)

end Gen

variable {T : Type} (G : FFData T) (n E : Nat) (w : T)

/-- the symbol exponent -/
def idx (x : T) : Nat := @fi T G.dec G.K w (pw G.K x E) (n + 2)

variable (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E) (hw : pw G.K w (n + 2) = G.K.one)
  (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one)

include hU hw ho in
theorem idx_spec (x : T) (hx : x ≠ G.K.zero) : idx G n E w x < n + 2 ∧ pw G.K x E = pw G.K w (idx G n E w x) := by
  letI := G.dec
  obtain ⟨j, hj, e⟩ := LibFieldSym.field_roots G.K G.nozd n w hw ho G.one_ne _
    (by rw [← LibEuler.pw_mul_r, Nat.mul_comm, ← hU]; exact LibSymCrit.fer' G x hx)
  exact fi_found G.K w _ (n + 2) j hj e

include hU hw ho in
theorem idx_mul (x y : T) (hx : x ≠ G.K.zero) (hy : y ≠ G.K.zero) :
    idx G n E w (G.K.mul x y) = md (n + 2) (idx G n E w x + idx G n E w y) := by
  have hxy : G.K.mul x y ≠ G.K.zero := fun h => by
    cases G.nozd _ _ h with
    | inl h1 => exact hx h1
    | inr h2 => exact hy h2
  obtain ⟨h1, e1⟩ := idx_spec G n E w hU hw ho x hx
  obtain ⟨h2, e2⟩ := idx_spec G n E w hU hw ho y hy
  obtain ⟨h3, e3⟩ := idx_spec G n E w hU hw ho _ hxy
  have e := LibSymSurj.sym_prod_exp G n E w x y hw _ _ e1 e2
  exact LibFieldSym.w_inj G.K G.nozd n w hw ho G.one_ne _ _ h3 (md_lt (Nat.succ_pos (n + 1)) _) (e3.symm.trans e)

include hU hw ho in
theorem idx_one : idx G n E w G.K.one = 0 := by
  obtain ⟨h1, e1⟩ := idx_spec G n E w hU hw ho _ G.one_ne
  exact LibFieldSym.w_inj G.K G.nozd n w hw ho G.one_ne _ 0 h1 (Nat.succ_pos (n + 1))
    (e1.symm.trans (LibFermat.pw_one G.K E))

include hU hw ho in
theorem idx_zero (x : T) (hx : x ≠ G.K.zero) : idx G n E w x = 0 ↔ pw G.K x E = G.K.one := by
  obtain ⟨h1, e1⟩ := idx_spec G n E w hU hw ho x hx
  refine ⟨fun h => by rw [e1, h]; rfl, fun h => ?_⟩
  exact LibFieldSym.w_inj G.K G.nozd n w hw ho G.one_ne _ 0 h1 (Nat.succ_pos (n + 1)) (e1.symm.trans h)

/-- **An element of order ℓ in 𝔽_p forces ℓ ∣ p − 1.** -/
theorem fp_ell_dvd (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (v : ZN (LibEulerCrit.k m))
    (hv : pw (znR (LibEulerCrit.k m)) v (n + 2) = (znR (LibEulerCrit.k m)).one)
    (hvo : ∀ i, 0 < i → i < n + 2 → pw (znR (LibEulerCrit.k m)) v i ≠ (znR (LibEulerCrit.k m)).one) :
    ∃ c, LibEulerCrit.k m = (n + 2) * c := by
  have h10 : (znR (LibEulerCrit.k m)).one ≠ (znR (LibEulerCrit.k m)).zero := LibCubicCrit.one_ne_zero' m
  have hv0 : v ≠ (znR (LibEulerCrit.k m)).zero := LibFieldSym.w_ne_zero _ n v hv h10
  exact (LibSymExp.zeta_triv _ n v hv hvo _).1 (LibRatSym.fq_pow_q1 _ hp v hv0)

end LibSymIdx

#print axioms LibSymIdx.fi_spec
#print axioms LibSymIdx.fi_found
#print axioms LibSymIdx.idx_spec
#print axioms LibSymIdx.idx_mul
#print axioms LibSymIdx.idx_one
#print axioms LibSymIdx.idx_zero
#print axioms LibSymIdx.fp_ell_dvd
