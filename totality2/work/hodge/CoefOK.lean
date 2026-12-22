/-
  hodge/CoefOK.lean — HODGE goal HC-T3s-1 (the coefficient hypothesis of the Riemann-net chain, abstractly): the chain
  hodge/PullUnif .. hodge/NetTol uses the continuity of a coefficient only through two consequences, its value along
  the simplex is a Cauchy number at every point and it is uniformly continuous along the simplex. Both are the clause
      CoefOK sigma tau :  t -> [n -> f(sigma(t)_n)] is uniformly continuous on the simplex (UnifCont, one coordinate).
  ContCoef gives it (hodge/CoefUnif.coef_unif); a coefficient continuous only on shells gives it along a simplex that
  stays away from 0 (hodge/CoefOKS). The K versions of the chain (hodge/PullUnifK, ..., hodge/IntNetK) assume CoefOK.
    CoefOK            the clause
    of_cont           ContCoef (one term) gives CoefOK
    coef_cauchy_k     the coefficient sequence at a point is Cauchy
    coef_bd_k         one bound at all points, from some index on
    coef_close_sq_k   close points give close coefficients from some index on (squared form)
    coef_close_k      the same with GBd
  Lean 4 core plus hodge/CoefUnif. Proofs by hand.
-/
import hodge.CoefUnif

namespace CoefOK
open Open.HodgeF LibRat Open.RQ LibRing CoefClose CoefUnif

/-- The coefficient of tau along sigma is uniformly continuous on the simplex. -/
def CoefOK (σ : SSimplex) (τ : FTerm) : Prop := UnifCont σ.d 0 (fun t => [coefSeq σ τ t])

/-- **ContCoef for one term gives CoefOK.** -/
theorem of_cont (σ : SSimplex) (τ : FTerm) (Nn : Nat) (hm : UnifCont σ.d Nn σ.map)
    (hτ : ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 → w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) : CoefOK σ τ :=
  coef_unif σ τ Nn hm hτ

/-- **The coefficient sequence at a point of the simplex is Cauchy.** -/
theorem coef_cauchy_k (σ : SSimplex) (τ : FTerm) (hk : CoefOK σ τ) (t : List Q) (ht : InSimplex σ.d t) :
    CauchyC (coefSeq σ τ t) :=
  (hk.1 t ht).2 _ (List.Mem.head _)

/-- **One bound for the coefficient at all points, from some index on.** -/
theorem coef_bd_k (σ : SSimplex) (τ : FTerm) (hk : CoefOK σ τ) :
    ∃ Cb, ratPos.nn Cb ∧ ∀ t, InSimplex σ.d t → ∃ n0, ∀ n, n0 ≤ n →
      GBd.GBd (τ.coef ((σ.map t).map (fun c => c n))) Cb := by
  obtain ⟨Cb, hCb, hall⟩ := UnifBd.unif_bd σ.d 0 _ hk
  exact ⟨Cb, hCb, fun t ht => FinDelta.ev_gbd (coefSeq σ τ t) Cb hCb (hall t ht 0 (Nat.lt_succ_self 0))⟩

/-- **Close points give close coefficients from some index on (squared form).** -/
theorem coef_close_sq_k (σ : SSimplex) (τ : FTerm) (hk : CoefOK σ τ) :
    ∀ e, PosQ e → ∃ δ', PosQ δ' ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ' →
      ∃ n0, ∀ n, n0 ≤ n → leQ (gnorm2 (gsub (τ.coef ((σ.map t).map (fun c => c n)))
        (τ.coef ((σ.map t').map (fun c => c n))))) (mulQ e e) := fun e he => by
  have hh : PosQ (ratR.mul Bisect.c2 e) := UpPick.pos_mul2 _ _ c2_pos he
  obtain ⟨δ', hδ', h⟩ := hk.2 (ratR.mul Bisect.c2 e) hh
  refine ⟨δ', hδ', fun t t' ht ht' hc => ?_⟩
  obtain ⟨n0, hn0⟩ := (h t t' ht ht' hc).2 0 (Nat.lt_succ_self 0) (ratR.mul Bisect.c2 e) hh
  refine ⟨n0, fun n hn => ?_⟩
  have q := hn0 n hn
  rw [half_sum e] at q
  exact q

/-- **Close points give close coefficients from some index on.** -/
theorem coef_close_k (σ : SSimplex) (τ : FTerm) (hk : CoefOK σ τ) :
    ∀ e, PosQ e → ∃ δ', PosQ δ' ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ' →
      ∃ n0, ∀ n, n0 ≤ n → GBd.GBd (gsub (τ.coef ((σ.map t).map (fun c => c n)))
        (τ.coef ((σ.map t').map (fun c => c n)))) e := fun e he => by
  obtain ⟨δ', hδ', h⟩ := coef_close_sq_k σ τ hk e he
  exact ⟨δ', hδ', fun t t' ht ht' hc => match h t t' ht ht' hc with
    | ⟨n0, hn0⟩ => ⟨n0, fun n hn => GNormBd.gbd_of_norm _ e (CauchyBr.nn_of_posQ e he) (hn0 n hn)⟩⟩

end CoefOK

#print axioms CoefOK.CoefOK
#print axioms CoefOK.of_cont
#print axioms CoefOK.coef_cauchy_k
#print axioms CoefOK.coef_bd_k
#print axioms CoefOK.coef_close_sq_k
#print axioms CoefOK.coef_close_k
