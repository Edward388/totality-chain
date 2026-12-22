/-
  hodge/FormBdK.lean — HODGE goal HC-T3c-3g4e2 (the pulled-back form is uniformly bounded on the simplex): if every
  term tau of the form omega has a bound c_tau such that at every point t of the simplex the pulled-back term is
  eventually (in the approximation index n) bounded by c_tau, then the pulled-back form (the left fold of the terms)
  has one bound L with the same property. The bound is built term by term along the list (no choice function), and
  the indices from the two sides of each step are added. With hodge/PullBdK this gives the bound for every form whose
  terms have continuous coefficients, as used by hodge/RsumCloseC (hF, hG).
    form_bd_acc   the fold statement with an accumulator
    form_bd       the statement for pullForm
    pull_form_bd  the statement from the hypotheses of hodge/PullBdK
  Lean 4 core plus hodge/PullBdK, hodge/CellCountC. Proofs by hand.
-/
import hodge.PullBdK
import hodge.CellCountC

namespace FormBdK
open Open.HodgeF LibRat Open.RQ LibRing GBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The fold statement**: a start bounded by L0 and terms bounded by c_tau give a bounded fold. -/
theorem form_bd_acc (σ : SSimplex) (P : List Q → Prop) : ∀ (ω : List FTerm) (s : List Q → Nat → GQ) (L0 : Q),
    (∀ t, P t → ∃ n0, ∀ n, n0 ≤ n → GBd (s t n) L0) →
    (∀ τ, τ ∈ ω → ∃ c : Q, ∀ t, P t → ∃ n0, ∀ n, n0 ≤ n → GBd (pullTerm σ τ t n) c) →
    ∃ L : Q, ∀ t, P t → ∃ n0, ∀ n, n0 ≤ n → GBd (ω.foldl (fun s τ => gadd s (pullTerm σ τ t n)) (s t n)) L
  | [], _, L0, hs, _ => ⟨L0, hs⟩
  | τ :: ω, s, L0, hs, hτ => by
    obtain ⟨c, hc⟩ := hτ τ (List.Mem.head _)
    have hs' : ∀ t, P t → ∃ n0, ∀ n, n0 ≤ n → GBd (gadd (s t n) (pullTerm σ τ t n)) (A L0 c) := fun t ht => by
      obtain ⟨n1, h1⟩ := hs t ht
      obtain ⟨n2, h2⟩ := hc t ht
      exact ⟨n1 + n2, fun n hn => gbd_add _ _ _ _ (h1 n (Nat.le_trans (Nat.le_add_right n1 n2) hn))
        (h2 n (Nat.le_trans (Nat.le_add_left n2 n1) hn))⟩
    exact form_bd_acc σ P ω (fun t n => gadd (s t n) (pullTerm σ τ t n)) (A L0 c) hs'
      (fun x hx => hτ x (List.Mem.tail _ hx))

/-- **The pulled-back form is eventually bounded by one L at every point.** -/
theorem form_bd (σ : SSimplex) (P : List Q → Prop) (ω : Form)
    (hτ : ∀ τ, τ ∈ ω → ∃ c : Q, ∀ t, P t → ∃ n0, ∀ n, n0 ≤ n → GBd (pullTerm σ τ t n) c) :
    ∃ L : Q, ∀ t, P t → ∃ n0, ∀ n, n0 ≤ n → GBd (pullForm σ ω t n) L :=
  form_bd_acc σ P ω (fun _ _ => gzero) ratR.zero
    (fun _ _ => ⟨0, fun _ _ => CellCountC.gbd_zero ratR.zero ratPos.nn_zero⟩) hτ

/-- **The bound for a form whose terms satisfy the hypotheses of hodge/PullBdK.** -/
theorem pull_form_bd (σ : SSimplex) (ω : Form) (Nn : Nat)
    (hd : ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hco : ∀ τ, τ ∈ ω → CoefOK.CoefOK σ τ) :
    ∃ L : Q, ∀ t, InSimplex σ.d t → ∃ n0, ∀ n, n0 ≤ n → GBd (pullForm σ ω t n) L :=
  form_bd σ (InSimplex σ.d) ω (fun τ hτ => by
    obtain ⟨B, Cb, _, _, h⟩ := PullBdK.pull_bd σ τ Nn (hd τ hτ) hm hder (hco τ hτ)
    exact ⟨_, h⟩)

end FormBdK

#print axioms FormBdK.form_bd_acc
#print axioms FormBdK.form_bd
#print axioms FormBdK.pull_form_bd
