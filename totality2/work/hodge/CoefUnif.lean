/-
  hodge/CoefUnif.lean — HODGE goal HC-T3c-3g3c2 (the coefficient along the simplex is uniformly continuous, hence
  uniformly bounded): for a term tau whose coefficient is continuous on bounded sets and a simplex whose map is
  uniformly continuous, the sequence n -> f(sigma(t)_n) is Cauchy at every point (coef_cauchy) and the map
  t -> [that sequence] is uniformly continuous on the simplex (coef_unif); hodge/UnifBd then gives one bound for all
  points from some index on (coef_bd: the hypothesis hc' of hodge/PullCloseR).
    coefSeq      the sequence n -> f(sigma(t)_n)
    sq_le_add    e^2 <= (e + eta)^2
    coef_cauchy, coef_unif, coef_bd
  Lean 4 core plus hodge/CoefClose, hodge/FinDelta. Proofs by hand.
-/
import hodge.CoefClose
import hodge.FinDelta

namespace CoefUnif
open Open.HodgeF LibRat Open.RQ LibRing GridBd CoefClose

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The sequence n -> f(sigma(t)_n). -/
def coefSeq (σ : SSimplex) (τ : FTerm) (t : List Q) : CR := fun n => τ.coef ((σ.map t).map (fun c => c n))

/-- **x <= e^2 gives x <= (e + eta)^2.** -/
theorem sq_le_add (x e η : Q) (he : ratPos.nn e) (hη : ratPos.nn η) (h : leQ x (mulQ e e)) :
    leQ x (mulQ (addQ e η) (addQ e η)) :=
  QLe.le_of_nn_sub (GNormBd.nn_eq _ (A (A (M e e) (N x)) (A (M (A e η) (A e η)) (N (M e e))))
    (by show A (M (A e η) (A e η)) (N x) = _; lib_ring)
    (ratPos.nn_add _ _ (QLe.nn_sub_of_le h) (sq_mono e (A e η) he
      (GNormBd.nn_eq _ η (by lib_ring) hη))))

/-- **The coefficient sequence at a point is Cauchy.** -/
theorem coef_cauchy (σ : SSimplex) (τ : FTerm) (Nn : Nat) (hm : UnifCont σ.d Nn σ.map)
    (hτ : ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 → w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e))
    (t : List Q) (ht : InSimplex σ.d t) : CauchyC (coefSeq σ τ t) := by
  intro e he
  obtain ⟨B, hB, hall⟩ := UnifBd.unif_bd σ.d Nn σ.map hm
  obtain ⟨δ0, hδ0, hcoef⟩ := hτ (A B ratR.one) e (pos_add1 B hB) he
  have hl : (σ.map t).length = Nn + 1 := (hm.1 t ht).1
  obtain ⟨n0, hn0⟩ := FinN.fin_N (fun i K => i < Nn + 1 → ∀ m n, K ≤ m → K ≤ n →
      leQ (gnorm2 (nthD (σ.map t) i zeroC m)) (mulQ (A B ratR.one) (A B ratR.one)) ∧
      leQ (gnorm2 (gsub (nthD (σ.map t) i zeroC m) (nthD (σ.map t) i zeroC n))) (mulQ δ0 δ0))
    (GridIdx.rng (Nn + 1)) (fun i _ => match Nat.decLt i (Nn + 1) with
      | isFalse hi => ⟨0, fun _ _ h => absurd h hi⟩
      | isTrue hi => by
        obtain ⟨K1, hK1⟩ := hall t ht i (by rw [hl]; exact hi)
        obtain ⟨K2, hK2⟩ := (hm.1 t ht).2 _ (nthD_mem zeroC (σ.map t) i (by rw [hl]; exact hi)) δ0 hδ0
        exact ⟨K1 + K2, fun K hK _ m n hmK hnK =>
          ⟨le_sq1 B _ hB (hK1 m (Nat.le_trans (Nat.le_add_right K1 K2) (Nat.le_trans hK hmK))),
           hK2 m n (Nat.le_trans (Nat.le_add_left K2 K1) (Nat.le_trans hK hmK))
             (Nat.le_trans (Nat.le_add_left K2 K1) (Nat.le_trans hK hnK))⟩⟩)
  refine ⟨n0, fun m n hmK hnK => hcoef _ _ ((len_map' m _).trans hl) ((len_map' n _).trans hl)
    (fun i hi => ?_) (fun i hi => ?_)⟩
  · rw [nthD_ev m]
    exact (hn0 i (GridIdx.mem_rng (Nn + 1) i (Nat.lt_succ_of_le hi)) n0 (Nat.le_refl n0) (Nat.lt_succ_of_le hi)
      m n hmK hnK).1
  · rw [nthD_ev m, nthD_ev n]
    exact (hn0 i (GridIdx.mem_rng (Nn + 1) i (Nat.lt_succ_of_le hi)) n0 (Nat.le_refl n0) (Nat.lt_succ_of_le hi)
      m n hmK hnK).2

theorem lt_one (i : Nat) (h : i < 1) : i = 0 :=
  match i, h with
  | 0, _ => rfl
  | k + 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero k)

/-- **t -> [coefficient sequence] is uniformly continuous on the simplex.** -/
theorem coef_unif (σ : SSimplex) (τ : FTerm) (Nn : Nat) (hm : UnifCont σ.d Nn σ.map)
    (hτ : ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 → w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    UnifCont σ.d 0 (fun t => [coefSeq σ τ t]) := by
  refine ⟨fun t ht => ⟨rfl, fun c hc => ?_⟩, fun e he => ?_⟩
  · cases hc with
    | head => exact coef_cauchy σ τ Nn hm hτ t ht
    | tail _ h => exact nomatch h
  · obtain ⟨δ', hδ', h⟩ := coef_close_sq σ τ Nn hm hτ e he
    refine ⟨δ', hδ', fun s t hs ht hc => ⟨rfl, fun i hi => ?_⟩⟩
    rw [lt_one i hi]
    intro η hη
    obtain ⟨n0, hn0⟩ := h s t hs ht hc
    exact ⟨n0, fun n hn => sq_le_add _ e η (CauchyBr.nn_of_posQ e he) (CauchyBr.nn_of_posQ η hη) (hn0 n hn)⟩

/-- **One bound for the coefficient at all points, from some index on.** -/
theorem coef_bd (σ : SSimplex) (τ : FTerm) (Nn : Nat) (hm : UnifCont σ.d Nn σ.map)
    (hτ : ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 → w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    ∃ Cb, ratPos.nn Cb ∧ ∀ t, InSimplex σ.d t → ∃ n0, ∀ n, n0 ≤ n →
      GBd.GBd (τ.coef ((σ.map t).map (fun c => c n))) Cb := by
  obtain ⟨Cb, hCb, hall⟩ := UnifBd.unif_bd σ.d 0 _ (coef_unif σ τ Nn hm hτ)
  exact ⟨Cb, hCb, fun t ht => FinDelta.ev_gbd (coefSeq σ τ t) Cb hCb (hall t ht 0 (Nat.lt_succ_self 0))⟩

end CoefUnif

#print axioms CoefUnif.coefSeq
#print axioms CoefUnif.sq_le_add
#print axioms CoefUnif.coef_cauchy
#print axioms CoefUnif.lt_one
#print axioms CoefUnif.coef_unif
#print axioms CoefUnif.coef_bd
