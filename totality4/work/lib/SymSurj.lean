/-
  lib/SymSurj.lean — T46 shared library (G1760–G1764): the ℓ-th power residue symbol of a finite field is onto
  and adds exponents mod ℓ (LibKumTower.FFData, |K^×| = ℓE, ℓ = n + 2, w of order ℓ).

    gen_sym_ord     g primitive ⇒ g^E has order ℓ
    sym_surj        ∀ j, ∃ x ≠ 0, x^E = w^j
    sym_triv_gen    x ≠ 0: x^E = 1 ⇔ x = g^(ℓa)
    sym_inv_exp     x x′ = 1, x^E = w^i, i + i′ = ℓ ⇒ x′^E = w^i′
    pw_ne_zero      x ≠ 0 ⇒ x^i ≠ 0
    sym_prod_exp    x^E = w^i, y^E = w^j ⇒ (xy)^E = w^((i+j) mod ℓ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymCrit
import lib.SymRed

namespace LibSymSurj
open DetChain LibRing LibMod LibOrd LibKumTower LibKumUnits

variable {T : Type} (G : FFData T)

theorem pw_ne_zero (x : T) (hx : x ≠ G.K.zero) : ∀ i, pw G.K x i ≠ G.K.zero
  | 0 => G.one_ne
  | i + 1 => fun h => by
    cases G.nozd _ _ h with
    | inl h1 => exact pw_ne_zero x hx i h1
    | inr h2 => exact hx h2

variable (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E)

include hU in
/-- **g^E has order ℓ.** -/
theorem gen_sym_ord (g : T) (ho : IsOrd (LibSum.toSemi G.K) g (erase G.dec G.K.zero G.els).length) :
    pw G.K (pw G.K g E) (n + 2) = G.K.one ∧ ∀ i, 0 < i → i < n + 2 → pw G.K (pw G.K g E) i ≠ G.K.one := by
  letI := G.dec
  rw [hU] at ho
  have hE0 : 0 < E := by
    cases E with
    | zero => exact absurd ho.1 (Nat.lt_irrefl 0)
    | succ e => exact Nat.succ_pos e
  refine ⟨?_, fun i hi hil e => ?_⟩
  · rw [← LibEuler.pw_mul_r, Nat.mul_comm]; exact (LibPrimRoot.pw_eq G.K g _).symm.trans ho.2.1
  · rw [← LibEuler.pw_mul_r] at e
    have hlt : E * i < E * (n + 2) := by
      rw [Nat.mul_comm E i, Nat.mul_comm E (n + 2)]; exact LibEulerEll.lt_mul_r i (n + 2) hil E hE0
    have hpos : 0 < E * i := by
      cases i with
      | zero => exact absurd hi (Nat.lt_irrefl 0)
      | succ i' => exact Nat.lt_of_lt_of_le hE0 (Nat.le_add_left E (E * i'))
    rw [Nat.mul_comm E (n + 2)] at hlt
    exact ho.2.2 _ hpos hlt ((LibPrimRoot.pw_eq G.K g _).trans e)

include hU in
/-- **The symbol is onto.** -/
theorem sym_surj (w : T) (hw : pw G.K w (n + 2) = G.K.one) (j : Nat) :
    ∃ x, x ≠ G.K.zero ∧ pw G.K x E = pw G.K w j := by
  letI := G.dec
  obtain ⟨g, hg, ho, _⟩ := LibSymCrit.ff_prim_root G
  obtain ⟨h1, h2⟩ := gen_sym_ord G n E hU g ho
  have hwj : pw G.K (pw G.K w j) (n + 2) = G.K.one := by
    rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hw]; exact LibFermat.pw_one G.K j
  obtain ⟨j', _, e⟩ := LibFieldSym.field_roots G.K G.nozd n _ h1 h2 G.one_ne _ hwj
  refine ⟨pw G.K g j', pw_ne_zero G g hg j', ?_⟩
  rw [e, ← LibEuler.pw_mul_r, ← LibEuler.pw_mul_r, Nat.mul_comm]

include hU in
/-- **x^E = 1 ⇔ x = g^(ℓa).** -/
theorem sym_triv_gen (g : T) (hg : g ≠ G.K.zero) (ho : IsOrd (LibSum.toSemi G.K) g (erase G.dec G.K.zero G.els).length)
    (x : T) (hx : x ≠ G.K.zero) : pw G.K x E = G.K.one ↔ ∃ a, x = pw G.K g ((n + 2) * a) := by
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => ?_⟩
  · obtain ⟨y, hy⟩ := (LibSymCrit.sym_triv_crit G n E hU x hx).1 h
    have hy0 : y ≠ G.K.zero := fun h0 => hx (by
      rw [hy, h0]; show G.K.mul (pw G.K G.K.zero (n + 1)) G.K.zero = G.K.zero; generalize pw G.K G.K.zero (n + 1) = u; lib_ring)
    letI := G.dec
    have hall : ∀ z, z ≠ G.K.zero → z ∈ erase G.dec G.K.zero G.els := fun z hz => mem_erase G.dec G.K.zero hz (G.comp z)
    obtain ⟨a, _, ha⟩ := LibPrimGen.gen_all G.K G.nozd hg ho _ rfl hall y hy0
    exact ⟨a, by rw [hy, ← ha, ← LibEuler.pw_mul_r, Nat.mul_comm]⟩
  · rw [ha]
    exact (LibSymCrit.sym_triv_crit G n E hU _ (pw_ne_zero G g hg _)).2 ⟨pw G.K g a, by
      rw [← LibEuler.pw_mul_r G.K g a (n + 2), Nat.mul_comm]⟩

/-- **Symbol of an inverse.** -/
theorem sym_inv_exp (w x x' : T) (hw : pw G.K w (n + 2) = G.K.one) (hxx : G.K.mul x x' = G.K.one) (i i' : Nat)
    (hi : pw G.K x E = pw G.K w i) (hii : i + i' = n + 2) : pw G.K x' E = pw G.K w i' := by
  have h1 : G.K.mul (pw G.K w i) (pw G.K x' E) = G.K.one := by
    rw [← hi, ← LibEuler.mul_pw_r, hxx]; exact LibFermat.pw_one G.K E
  have h2 : G.K.mul (pw G.K w i) (pw G.K w i') = G.K.one := by rw [← LibEuler.pw_add_r, hii, hw]
  have : pw G.K x' E = G.K.mul (G.K.mul (pw G.K w i) (pw G.K w i')) (pw G.K x' E) := by rw [h2]; lib_ring
  rw [this, show G.K.mul (G.K.mul (pw G.K w i) (pw G.K w i')) (pw G.K x' E)
      = G.K.mul (G.K.mul (pw G.K w i) (pw G.K x' E)) (pw G.K w i') by lib_ring, h1]; lib_ring

/-- **Exponents add mod ℓ.** -/
theorem sym_prod_exp (w x y : T) (hw : pw G.K w (n + 2) = G.K.one) (i j : Nat) (hx : pw G.K x E = pw G.K w i)
    (hy : pw G.K y E = pw G.K w j) : pw G.K (G.K.mul x y) E = pw G.K w (md (n + 2) (i + j)) := by
  rw [LibFieldSym.sym_mul_field G.K x y w E i j hx hy]
  exact LibSymRed.sym_red_zeta G.K n w hw (i + j)

end LibSymSurj

#print axioms LibSymSurj.pw_ne_zero
#print axioms LibSymSurj.gen_sym_ord
#print axioms LibSymSurj.sym_surj
#print axioms LibSymSurj.sym_triv_gen
#print axioms LibSymSurj.sym_inv_exp
#print axioms LibSymSurj.sym_prod_exp
