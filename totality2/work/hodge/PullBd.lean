/-
  hodge/PullBd.lean — HODGE goal HC-T3c-3g4e1 (the pulled-back term is uniformly bounded on the simplex): if
  sigma.map and every derivative sigma.der b (b < d) are uniformly continuous on the simplex and the coefficient of
  the term tau is continuous on bounded sets, there are B, Cb >= 0 such that at every point t of the simplex, from
  some index on,
      |pullTerm(t)| <= Cb pB + Cb pB          (each real coordinate, pB = pB B d of hodge/GDet).
  The determinant bound is hodge/GDet.det_bd at the pair (t, t) (closeness 0); the derivative bounds come from
  hodge/OkClose.ok_close at the pair (t, t), the coefficient bound from hodge/CoefUnif.coef_bd. These give the
  bounds hF, hG of hodge/RsumCloseC at the finitely many corner points (hodge/CornerSimp).
    close_self     CloseL t t delta for delta >= 0
    pull_bd_at     the bound at one point and one index
    pull_bd        the statement
  Lean 4 core plus hodge/PullUnif, hodge/TriangPt0. Proofs by hand.
-/
import hodge.PullUnif
import hodge.TriangPt0

namespace PullBd
open Open.HodgeF LibRat Open.RQ LibRing GBd GDet PullEv

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **A point is delta-close to itself (delta >= 0).** -/
theorem close_self (t : List Q) (δ : Q) (hδ : ratPos.nn δ) : CloseL t t δ := by
  intro i _
  apply QLe.le_of_nn_sub
  show ratPos.nn (subQ δ (absQ (addQ (nthD t i zeroQ) (negQ (nthD t i zeroQ)))))
  rw [TriangPt0.sub_self_q]
  exact PpLip.nn_eq (show subQ δ (absQ zeroQ) = δ by
    show A δ (N ratR.zero) = δ
    lib_ring) hδ

/-- **The bound at one point and one index.** -/
theorem pull_bd_at (σ : SSimplex) (τ : FTerm) (t : List Q) (n : Nat) (B Cb : Q) (hB : ratPos.nn B)
    (hd : τ.I.length + τ.J.length = σ.d)
    (h : ∀ j b, b < σ.d → Ok B ratR.zero (nthD (σ.der b t) j zeroC n) (nthD (σ.der b t) j zeroC n))
    (hc : GBd (τ.coef ((σ.map t).map (fun c => c n))) Cb) :
    GBd (pullTerm σ τ t n) (A (M Cb (pB B σ.d)) (M Cb (pB B σ.d))) := by
  have hl : (symRows σ τ).length = σ.d := (PullEv.len_rows σ τ).trans hd
  have hok : ∀ r, r ∈ symRows σ τ → ∀ x, x ∈ r → Ok B ratR.zero (eT σ t n x) (eT σ t n x) :=
    fun r hr x hx => PullCloseR.ok_eT_r σ t t n B ratR.zero h x (PullCloseR.sym_lt σ τ r hr x hx)
  have db := det_bd (eT σ t n) (eT σ t n) B ratR.zero hB ratPos.nn_zero σ.d (symRows σ τ) hl hok
  rw [pull_ev σ τ t n]
  exact gbd_mul _ _ _ _ hc db.1

/-- **The pulled-back term is uniformly bounded on the simplex (from some index on at each point).** -/
theorem pull_bd (σ : SSimplex) (τ : FTerm) (Nn : Nat) (hd : τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hτ : ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 → w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    ∃ B Cb, ratPos.nn B ∧ ratPos.nn Cb ∧ ∀ t, InSimplex σ.d t → ∃ n0, ∀ n, n0 ≤ n →
      GBd (pullTerm σ τ t n) (A (M Cb (pB B σ.d)) (M Cb (pB B σ.d))) := by
  obtain ⟨B, hB, hok⟩ := OkClose.ok_close σ Nn hder
  obtain ⟨Cb, hCb, hcb⟩ := CoefUnif.coef_bd σ τ Nn hm hτ
  refine ⟨B, Cb, hB, hCb, fun t ht => ?_⟩
  obtain ⟨δ', hδ', hcl⟩ := hok oneQ TriangWLPO.pos1
  obtain ⟨n1, hn1⟩ := hcl t t ht ht (close_self t δ' (CauchyBr.nn_of_posQ δ' hδ'))
  obtain ⟨n2, hn2⟩ := hcb t ht
  refine ⟨n1 + n2, fun n hn => ?_⟩
  have h1 : n1 ≤ n := Nat.le_trans (Nat.le_add_right n1 n2) hn
  have h2 : n2 ≤ n := Nat.le_trans (Nat.le_add_left n2 n1) hn
  exact pull_bd_at σ τ t n B Cb hB hd
    (fun j b hb => ⟨(hn1 n h1 j b hb).1, (hn1 n h1 j b hb).1, gbd_self _⟩) (hn2 n h2)

end PullBd

#print axioms PullBd.close_self
#print axioms PullBd.pull_bd_at
#print axioms PullBd.pull_bd
