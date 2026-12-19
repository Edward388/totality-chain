/-
  hodge/FormMod.lean — HODGE goal HC-T3c-3g4e5 (a modulus of the pulled-back form, linear in e): every term tau
  whose coefficient and derivatives satisfy the hypotheses of hodge/PullUnif has a constant K_tau with
      for e > 0 there is delta > 0: points t, t' of the simplex at distance <= delta give pulled-back terms
      eventually within e K_tau                                                       (term_mod),
  and the pulled-back form (the left fold of its terms) has such a constant K (the sum of the K_tau, delta the
  smallest of the term moduli by hodge/FinDelta.min_pos; built along the list without a choice function)
                                                                                      (form_mod).
  This is the hypothesis hU of hodge/InnerW with W = e K.
    term_mod       one term
    form_mod_acc   the fold with an accumulator
    form_mod       the statement for pullForm
  Lean 4 core plus hodge/PullUnif, hodge/FormUnif, hodge/FinDelta. Proofs by hand.
-/
import hodge.PullUnif
import hodge.FormUnif
import hodge.FinDelta

namespace FormMod
open Open.HodgeF LibRat Open.RQ LibRing GBd GDet

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **One term has a modulus linear in e.** -/
theorem term_mod (σ : SSimplex) (τ : FTerm) (Nn : Nat) (hd : τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hτ : ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 → w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    ∃ K : Q, ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ →
      ∃ n0, ∀ n, n0 ≤ n → GBd (gsub (pullTerm σ τ t n) (pullTerm σ τ t' n)) (M e K) := by
  obtain ⟨B, Cb, _, _, h⟩ := PullUnif.pull_unif σ τ Nn hd hm hder hτ
  refine ⟨A (A (pB B σ.d) (pB B σ.d)) (A (M Cb (M (A ratR.one ratR.one) (dB B ratR.one σ.d)))
    (M Cb (M (A ratR.one ratR.one) (dB B ratR.one σ.d)))), fun e he => ?_⟩
  obtain ⟨δ, hδ, hc⟩ := h e he
  refine ⟨δ, hδ, fun t t' ht ht' hcl => ?_⟩
  obtain ⟨n0, hn⟩ := hc t t' ht ht' hcl
  refine ⟨n0, fun n hn0 => ?_⟩
  have g := hn n hn0
  have eq : A (A (M e (pB B σ.d)) (M e (pB B σ.d)))
      (A (M Cb (M (A e e) (dB B ratR.one σ.d))) (M Cb (M (A e e) (dB B ratR.one σ.d))))
      = M e (A (A (pB B σ.d) (pB B σ.d)) (A (M Cb (M (A ratR.one ratR.one) (dB B ratR.one σ.d)))
          (M Cb (M (A ratR.one ratR.one) (dB B ratR.one σ.d))))) := by
    generalize pB B σ.d = P
    generalize dB B ratR.one σ.d = D
    lib_ring
  rw [eq] at g
  exact g

/-- **The fold**: a start with a linear modulus and terms with linear moduli give a fold with one. -/
theorem form_mod_acc (σ : SSimplex) : ∀ (ω : List FTerm) (s : List Q → Nat → GQ) (K0 : Q),
    (∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ →
      ∃ n0, ∀ n, n0 ≤ n → GBd (gsub (s t n) (s t' n)) (M e K0)) →
    (∀ τ, τ ∈ ω → ∃ K : Q, ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ →
      ∃ n0, ∀ n, n0 ≤ n → GBd (gsub (pullTerm σ τ t n) (pullTerm σ τ t' n)) (M e K)) →
    ∃ K : Q, ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ →
      ∃ n0, ∀ n, n0 ≤ n →
      GBd (gsub (ω.foldl (fun s τ => gadd s (pullTerm σ τ t n)) (s t n))
        (ω.foldl (fun s τ => gadd s (pullTerm σ τ t' n)) (s t' n))) (M e K)
  | [], _, K0, hs, _ => ⟨K0, hs⟩
  | τ :: ω, s, K0, hs, hτ => by
    obtain ⟨Kt, hKt⟩ := hτ τ (List.Mem.head _)
    have hs' : ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ →
      ∃ n0, ∀ n, n0 ≤ n →
        GBd (gsub (gadd (s t n) (pullTerm σ τ t n)) (gadd (s t' n) (pullTerm σ τ t' n))) (M e (A K0 Kt)) := by
      intro e he
      obtain ⟨d1, hd1, h1⟩ := hs e he
      obtain ⟨d2, hd2, h2⟩ := hKt e he
      obtain ⟨c, hc, c1, c2⟩ := FinDelta.min_pos d1 d2 hd1 hd2
      refine ⟨c, hc, fun t t' ht ht' hcl => ?_⟩
      obtain ⟨n1, g1⟩ := h1 t t' ht ht' (OkClose.close_mono t t' d1 c c1 hcl)
      obtain ⟨n2, g2⟩ := h2 t t' ht ht' (OkClose.close_mono t t' d2 c c2 hcl)
      refine ⟨n1 + n2, fun n hn => ?_⟩
      have eq : M e (A K0 Kt) = A (M e K0) (M e Kt) := by lib_ring
      rw [eq, FormUnif.gsub_add2]
      exact gbd_add _ _ _ _ (g1 n (Nat.le_trans (Nat.le_add_right n1 n2) hn))
        (g2 n (Nat.le_trans (Nat.le_add_left n2 n1) hn))
    exact form_mod_acc σ ω (fun t n => gadd (s t n) (pullTerm σ τ t n)) (A K0 Kt) hs'
      (fun x hx => hτ x (List.Mem.tail _ hx))

/-- **The pulled-back form has a modulus linear in e.** -/
theorem form_mod (σ : SSimplex) (ω : Form)
    (hτ : ∀ τ, τ ∈ ω → ∃ K : Q, ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ →
      ∃ n0, ∀ n, n0 ≤ n → GBd (gsub (pullTerm σ τ t n) (pullTerm σ τ t' n)) (M e K)) :
    ∃ K : Q, ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ →
      ∃ n0, ∀ n, n0 ≤ n → GBd (gsub (pullForm σ ω t n) (pullForm σ ω t' n)) (M e K) :=
  form_mod_acc σ ω (fun _ _ => gzero) ratR.zero
    (fun e _ => ⟨oneQ, TriangWLPO.pos1, fun _ _ _ _ _ => ⟨0, fun _ _ => by
      have eq : M e ratR.zero = ratR.zero := by lib_ring
      rw [eq]
      exact FormUnif.gbd_zero0⟩⟩) hτ

end FormMod

#print axioms FormMod.term_mod
#print axioms FormMod.form_mod_acc
#print axioms FormMod.form_mod
