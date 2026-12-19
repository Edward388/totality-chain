/-
  hodge/GridBd.lean — HODGE goal HC-T3c-3g2f (one bound at the finitely many grid points): if every value f t at a
  point of the simplex is a vector of N + 1 Cauchy sequences, there is one B >= 0 such that at every grid point
  gridPt s js (js in tuples K d) that lies in the simplex, every coordinate sequence is eventually bounded by B
  (|z n|^2 <= B^2 for n large; the index depends on the point). B is the sum of the bounds of hodge/CauchyBd over the
  coordinates and the grid points; the points outside the simplex are skipped by hodge/SimplexDec.
    fin_B        one bound for a finite list (sum of the bounds), for a property monotone in B
    sq_mono      0 <= B <= B' gives B^2 <= B'^2
    nthD_mem     an entry of a list
    EvBd, ev_mono, vec_bd   eventual bounds of the coordinates of one vector
    grid_bd      the statement
  Lean 4 core plus hodge/CauchyBd, hodge/GridVec, hodge/GridIdx, hodge/SimplexDec. Proofs by hand.
-/
import hodge.CauchyBd
import hodge.GridVec
import hodge.GridIdx
import hodge.SimplexDec

namespace GridBd
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

/-- **One bound for a finite list.** -/
theorem fin_B {α : Type} (P : α → Q → Prop)
    (mono : ∀ x B B', ratPos.nn B → ratPos.nn (A B' (N B)) → P x B → P x B') :
    ∀ l : List α, (∀ x, x ∈ l → ∃ B, ratPos.nn B ∧ P x B) → ∃ B, ratPos.nn B ∧ ∀ x, x ∈ l → P x B
  | [], _ => ⟨ratR.zero, ratPos.nn_zero, fun _ h => nomatch h⟩
  | y :: ys, h => by
    obtain ⟨B1, hB1, p1⟩ := h y (List.Mem.head _)
    obtain ⟨B2, hB2, p2⟩ := fin_B P mono ys (fun x hx => h x (List.Mem.tail _ hx))
    refine ⟨A B1 B2, ratPos.nn_add _ _ hB1 hB2, fun x hx => ?_⟩
    cases hx with
    | head => exact mono y B1 (A B1 B2) hB1 (nn_eq _ B2 (by lib_ring) hB2) p1
    | tail _ h' => exact mono x B2 (A B1 B2) hB2 (nn_eq _ B1 (by lib_ring) hB1) (p2 x h')

/-- **0 <= B <= B' gives B^2 <= B'^2.** -/
theorem sq_mono (B B' : Q) (hB : ratPos.nn B) (h : ratPos.nn (A B' (N B))) :
    ratPos.nn (A (M B' B') (N (M B B))) :=
  nn_eq _ (M (A B' (N B)) (A (A B' (N B)) (A B B))) (by lib_ring)
    (ratPos.nn_mul _ _ h (ratPos.nn_add _ _ h (ratPos.nn_add _ _ hB hB)))

theorem nthD_mem {α : Type} (d : α) : ∀ (l : List α) (i : Nat), i < l.length → nthD l i d ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: l, i + 1, h => List.Mem.tail _ (nthD_mem d l i (Nat.lt_of_succ_lt_succ h))

/-- The sequence z is eventually bounded by B. -/
def EvBd (z : CR) (B : Q) : Prop := ∃ K, ∀ n, K ≤ n → ratPos.nn (A (M B B) (N (gnorm2 (z n))))

theorem ev_mono (z : CR) (B B' : Q) (hB : ratPos.nn B) (h : ratPos.nn (A B' (N B))) (hz : EvBd z B) : EvBd z B' := by
  obtain ⟨K, hK⟩ := hz
  exact ⟨K, fun n hn => nn_eq _ (A (A (M B' B') (N (M B B))) (A (M B B) (N (gnorm2 (z n)))))
    (by generalize gnorm2 (z n) = g; lib_ring) (ratPos.nn_add _ _ (sq_mono B B' hB h) (hK n hn))⟩

/-- **The coordinates of one vector of Cauchy sequences are eventually bounded by one B.** -/
theorem vec_bd (v : CVec) (hv : ∀ c, c ∈ v → CauchyC c) :
    ∃ B, ratPos.nn B ∧ ∀ i, i < v.length → EvBd (nthD v i zeroC) B := by
  obtain ⟨B, hB, hall⟩ := fin_B (fun i B => i < v.length → EvBd (nthD v i zeroC) B)
    (fun i B B' hB h p hi => ev_mono _ B B' hB h (p hi)) (GridIdx.rng v.length)
    (fun i _ => match Nat.decLt i v.length with
      | isTrue hi =>
        match CauchyBd.cauchy_bd (nthD v i zeroC) (hv _ (nthD_mem zeroC v i hi)) with
        | ⟨B, hB, K, hK⟩ => ⟨B, hB, fun _ => ⟨K, hK⟩⟩
      | isFalse hi => ⟨ratR.zero, ratPos.nn_zero, fun h => absurd h hi⟩)
  exact ⟨B, hB, fun i hi => hall i (GridIdx.mem_rng v.length i hi) hi⟩

/-- **One bound at all grid points of the simplex.** -/
theorem grid_bd (d K : Nat) (s : Q) (f : List Q → CVec) (hf : ∀ t, InSimplex d t → ∀ c, c ∈ f t → CauchyC c) :
    ∃ B, ratPos.nn B ∧ ∀ js, js ∈ GridIdx.tuples K d → InSimplex d (GridVec.gridPt s js) →
      ∀ i, i < (f (GridVec.gridPt s js)).length → EvBd (nthD (f (GridVec.gridPt s js)) i zeroC) B :=
  fin_B (fun js B => InSimplex d (GridVec.gridPt s js) →
      ∀ i, i < (f (GridVec.gridPt s js)).length → EvBd (nthD (f (GridVec.gridPt s js)) i zeroC) B)
    (fun _ B B' hB h p hs i hi => ev_mono _ B B' hB h (p hs i hi)) (GridIdx.tuples K d)
    (fun js _ => match SimplexDec.decSimplex d (GridVec.gridPt s js) with
      | isTrue hs =>
        match vec_bd (f (GridVec.gridPt s js)) (hf _ hs) with
        | ⟨B, hB, hall⟩ => ⟨B, hB, fun _ => hall⟩
      | isFalse hs => ⟨ratR.zero, ratPos.nn_zero, fun h => absurd h hs⟩)

end GridBd

#print axioms GridBd.nn_eq
#print axioms GridBd.fin_B
#print axioms GridBd.sq_mono
#print axioms GridBd.nthD_mem
#print axioms GridBd.EvBd
#print axioms GridBd.ev_mono
#print axioms GridBd.vec_bd
#print axioms GridBd.grid_bd
