/-
  hodge/PullUnif.lean — HODGE goal HC-T3c-3g3d (the pulled-back term is uniformly continuous on the simplex, with a
  modulus linear in e): if sigma.map and every derivative sigma.der b (b < d) are uniformly continuous on the
  simplex and the coefficient of the term tau is continuous on bounded sets, there are B, Cb >= 0 such that for every
  e > 0 some delta' > 0 works for all pairs of points: if t, t' are delta'-close then from some index on
      |pullTerm(t) - pullTerm(t')| <= 2 e pB + 2 Cb (2e) dB          (each real coordinate),
  with pB = pB B d, dB = dB B 1 d of hodge/GDet. From hodge/OkClose (derivatives), hodge/CoefClose (coefficient
  difference), hodge/CoefUnif (coefficient bound) and hodge/PullCloseR (the determinant expansion).
    pull_unif    the statement
  Lean 4 core plus hodge/PullCloseR, hodge/OkClose, hodge/CoefUnif. Proofs by hand.
-/
import hodge.PullCloseR
import hodge.OkClose
import hodge.CoefUnif

namespace PullUnif
open Open.HodgeF LibRat Open.RQ LibRing GBd GDet

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The pulled-back term is uniformly continuous on the simplex.** -/
theorem pull_unif (σ : SSimplex) (τ : FTerm) (Nn : Nat) (hd : τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hτ : ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 → w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    ∃ B Cb, ratPos.nn B ∧ ratPos.nn Cb ∧ ∀ e, PosQ e → ∃ δ', PosQ δ' ∧ ∀ t t', InSimplex σ.d t →
      InSimplex σ.d t' → CloseL t t' δ' → ∃ n0, ∀ n, n0 ≤ n →
        GBd (gsub (pullTerm σ τ t n) (pullTerm σ τ t' n))
          (A (A (M e (pB B σ.d)) (M e (pB B σ.d)))
            (A (M Cb (M (A e e) (dB B ratR.one σ.d))) (M Cb (M (A e e) (dB B ratR.one σ.d))))) := by
  obtain ⟨B, hB, hok⟩ := OkClose.ok_close σ Nn hder
  obtain ⟨Cb, hCb, hcb⟩ := CoefUnif.coef_bd σ τ Nn hm hτ
  refine ⟨B, Cb, hB, hCb, fun e he => ?_⟩
  have hen := CauchyBr.nn_of_posQ e he
  obtain ⟨d1, hd1, h1⟩ := hok e he
  obtain ⟨d2, hd2, h2⟩ := CoefClose.coef_close σ τ Nn hm hτ e he
  obtain ⟨c, hc, c1, c2⟩ := FinDelta.min_pos d1 d2 hd1 hd2
  refine ⟨c, hc, fun t t' ht ht' hcl => ?_⟩
  obtain ⟨n1, hn1⟩ := h1 t t' ht ht' (OkClose.close_mono t t' d1 c c1 hcl)
  obtain ⟨n2, hn2⟩ := h2 t t' ht ht' (OkClose.close_mono t t' d2 c c2 hcl)
  obtain ⟨n3, hn3⟩ := hcb t' ht'
  refine ⟨n1 + n2 + n3, fun n hn => ?_⟩
  have l1 : n1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_right n1 n2) (Nat.le_add_right (n1 + n2) n3)) hn
  have l2 : n2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_left n2 n1) (Nat.le_add_right (n1 + n2) n3)) hn
  have l3 : n3 ≤ n := Nat.le_trans (Nat.le_add_left n3 (n1 + n2)) hn
  exact PullCloseR.pull_close_r σ τ t t' n B (A e e) e Cb hB (ratPos.nn_add _ _ hen hen) hd
    (hn1 n l1) (hn2 n l2) (hn3 n l3)

end PullUnif

#print axioms PullUnif.pull_unif
