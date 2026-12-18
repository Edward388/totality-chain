/-
  hodge/FormUnif.lean — HODGE goal HC-T3c-3g4a (a form at two points is close when every term is): if for every
  term tau of the form omega the pulled-back terms at t and t' differ by at most b tau (each real coordinate) from
  some index on, then the pulled-back forms differ by at most the sum of the b tau from some index on
  (pullForm is a left fold of gadd over the terms; hodge/FinN gives one index for the finitely many terms).
    gsub_add2    (s + a) - (s' + a') = (s - s') + (a - a')
    gbd_zero0    the zero vector is bounded by 0
    bsumT        the sum of the term bounds
    fold_bd      the fold statement
    form_close   the statement
  Lean 4 core plus hodge/FinN, hodge/GNormBd, stmt/hodgef/Simplex. Proofs by hand.
-/
import hodge.FinN
import hodge.GNormBd
import stmt.hodgef.Simplex

namespace FormUnif
open Open.HodgeF LibRat Open.RQ LibRing GBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem gsub_add2 (x y u v : GQ) : gsub (gadd x u) (gadd y v) = gadd (gsub x y) (gsub u v) := by
  cases x with
  | mk x1 x2 =>
  cases y with
  | mk y1 y2 =>
  cases u with
  | mk u1 u2 =>
  cases v with
  | mk v1 v2 =>
  have e1 : A (A x1 u1) (N (A y1 v1)) = A (A x1 (N y1)) (A u1 (N v1)) := by lib_ring
  have e2 : A (A x2 u2) (N (A y2 v2)) = A (A x2 (N y2)) (A u2 (N v2)) := by lib_ring
  show (A (A x1 u1) (N (A y1 v1)), A (A x2 u2) (N (A y2 v2))) = (A (A x1 (N y1)) (A u1 (N v1)), A (A x2 (N y2)) (A u2 (N v2)))
  rw [e1, e2]

theorem gbd_zero0 : GBd (gsub gzero gzero) ratR.zero :=
  ⟨⟨GNormBd.nn_eq _ ratR.zero (by show A ratR.zero (N (A ratR.zero (N ratR.zero))) = ratR.zero; lib_ring) ratPos.nn_zero,
    GNormBd.nn_eq _ ratR.zero (by show A ratR.zero (A ratR.zero (N ratR.zero)) = ratR.zero; lib_ring) ratPos.nn_zero⟩,
   ⟨GNormBd.nn_eq _ ratR.zero (by show A ratR.zero (N (A ratR.zero (N ratR.zero))) = ratR.zero; lib_ring) ratPos.nn_zero,
    GNormBd.nn_eq _ ratR.zero (by show A ratR.zero (A ratR.zero (N ratR.zero)) = ratR.zero; lib_ring) ratPos.nn_zero⟩⟩

/-- The sum of the term bounds, accumulated from L. -/
def bsumT (b : FTerm → Q) : Q → List FTerm → Q
  | L, [] => L
  | L, τ :: ω => bsumT b (A L (b τ)) ω

theorem fold_bd (f f' : FTerm → GQ) (b : FTerm → Q) :
    ∀ (ω : List FTerm) (s s' : GQ) (L : Q), (∀ τ, τ ∈ ω → GBd (gsub (f τ) (f' τ)) (b τ)) → GBd (gsub s s') L →
      GBd (gsub (ω.foldl (fun s τ => gadd s (f τ)) s) (ω.foldl (fun s τ => gadd s (f' τ)) s')) (bsumT b L ω)
  | [], _, _, _, _, h => h
  | τ :: ω, s, s', L, hb, h => by
    show GBd (gsub (ω.foldl (fun s τ => gadd s (f τ)) (gadd s (f τ)))
      (ω.foldl (fun s τ => gadd s (f' τ)) (gadd s' (f' τ)))) (bsumT b (A L (b τ)) ω)
    apply fold_bd f f' b ω _ _ _ (fun x hx => hb x (List.Mem.tail _ hx))
    rw [gsub_add2]
    exact gbd_add _ _ _ _ h (hb τ (List.Mem.head _))

/-- **A form at two points is close when every term is.** -/
theorem form_close (σ : SSimplex) (ω : Form) (t t' : List Q) (b : FTerm → Q)
    (h : ∀ τ, τ ∈ ω → ∃ n0, ∀ n, n0 ≤ n → GBd (gsub (pullTerm σ τ t n) (pullTerm σ τ t' n)) (b τ)) :
    ∃ n0, ∀ n, n0 ≤ n → GBd (gsub (pullForm σ ω t n) (pullForm σ ω t' n)) (bsumT b ratR.zero ω) := by
  obtain ⟨n0, hn0⟩ := FinN.fin_N (fun τ n => GBd (gsub (pullTerm σ τ t n) (pullTerm σ τ t' n)) (b τ)) ω h
  exact ⟨n0, fun n hn => fold_bd (fun τ => pullTerm σ τ t n) (fun τ => pullTerm σ τ t' n) b ω gzero gzero ratR.zero
    (fun τ hτ => hn0 τ hτ n hn) gbd_zero0⟩

end FormUnif

#print axioms FormUnif.gsub_add2
#print axioms FormUnif.gbd_zero0
#print axioms FormUnif.bsumT
#print axioms FormUnif.fold_bd
#print axioms FormUnif.form_close
