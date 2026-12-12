/-
  lib/RankSpan.lean — T46 shared library (rank ≤ r certificates: every row in the ℚ-span of chosen rows):
    addL, scaleL, comboL      list vectors (padding by 0), comboL m [b₀, b₁, …] = Σ_j m_j b_j
    lin m v                   Σ_j m_j v_j (recursive)
    nthI_comboL               (comboL m bs)[k] = lin m (column k of bs)
    selRows A ri              the rows ri of A
    spanB A ri ds Ms ncols    Boolean: for every row i, d_i ≠ 0 and d_i·A[i][k] = (comboL M_i (selRows A ri))[k], k < ncols
    span_sound                spanB = true  ⇒  ∀ i < |A|, d_i ≠ 0 ∧ ∀ k < ncols, d_i·A[i][k] = lin M_i (A[ri_j][k])_j
  With LibMinorCert.sub_rows_indep (rows ri independent) this pins rank_ℚ A = |ri| by two finite checks (agent1 T21).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SmithCheck
import lib.MinorCert

namespace LibRankSpan
open LibSmithCheck LibMinorCert

def addL : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => y :: ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

def scaleL (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: scaleL c xs

def comboL : List Int → List (List Int) → List Int
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | m :: ms, b :: bs => addL (scaleL m b) (comboL ms bs)

def lin : List Int → List Int → Int
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | m :: ms, v :: vs => m * v + lin ms vs

def colK (bs : List (List Int)) (k : Nat) : List Int := bs.map (fun b => nthI b k)

theorem nthI_nil (k : Nat) : nthI [] k = 0 := by cases k <;> rfl

theorem zadd (a : Int) : 0 + a = a := by
  cases a with
  | ofNat n => show Int.ofNat (0 + n) = Int.ofNat n; rw [Nat.zero_add]
  | negSucc n => rfl

theorem nthI_addL : ∀ (x y : List Int) (k : Nat), nthI (addL x y) k = nthI x k + nthI y k
  | [], [], k => by rw [nthI_nil]; rfl
  | [], y :: ys, k => by show nthI (y :: ys) k = nthI [] k + nthI (y :: ys) k; rw [nthI_nil]; exact (zadd _).symm
  | x :: xs, [], k => by show nthI (x :: xs) k = nthI (x :: xs) k + nthI [] k; rw [nthI_nil]; exact (Int.add_zero _).symm
  | x :: xs, y :: ys, 0 => rfl
  | x :: xs, y :: ys, k + 1 => nthI_addL xs ys k

theorem nthI_scaleL (c : Int) : ∀ (x : List Int) (k : Nat), nthI (scaleL c x) k = c * nthI x k
  | [], k => by rw [nthI_nil]; show nthI [] k = c * 0; rw [nthI_nil]; exact (Int.mul_zero c).symm
  | x :: xs, 0 => rfl
  | x :: xs, k + 1 => nthI_scaleL c xs k

/-- **Entries of a combination.** -/
theorem nthI_comboL : ∀ (m : List Int) (bs : List (List Int)) (k : Nat), nthI (comboL m bs) k = lin m (colK bs k)
  | [], [], k => nthI_nil k
  | [], _ :: _, k => nthI_nil k
  | _ :: _, [], k => nthI_nil k
  | m :: ms, b :: bs, k => by
    show nthI (addL (scaleL m b) (comboL ms bs)) k = m * nthI b k + lin ms (colK bs k)
    rw [nthI_addL, nthI_scaleL, nthI_comboL ms bs k]

def selRows (A : List (List Int)) (ri : List Nat) : List (List Int) := ri.map (fun i => nthR A i)

def nthLI : List (List Int) → Nat → List Int := nthR

def spanB (A : List (List Int)) (ri : List Nat) (ds : List Int) (Ms : List (List Int)) (ncols : Nat) : Bool :=
  allLt (fun i => !(eqB (nthI ds i) 0) &&
    allLt (fun k => eqB (nthI ds i * matL A i k) (nthI (comboL (nthR Ms i) (selRows A ri)) k)) ncols) A.length

/-- **Soundness: every row of A is a ℚ-combination of the rows ri.** -/
theorem span_sound (A : List (List Int)) (ri : List Nat) (ds : List Int) (Ms : List (List Int)) (ncols : Nat)
    (h : spanB A ri ds Ms ncols = true) : ∀ i, i < A.length →
    nthI ds i ≠ 0 ∧ ∀ k, k < ncols → nthI ds i * matL A i k = lin (nthR Ms i) (colK (selRows A ri) k) := by
  intro i hi
  obtain ⟨h1, h2⟩ := and_split (allLt_spec _ A.length h i hi)
  refine ⟨ne_of_not_eqB h1, fun k hk => ?_⟩
  rw [← nthI_comboL]
  exact of_eqB (allLt_spec _ ncols h2 k hk)

/-- Example: [[1,2],[2,4],[0,1]] — rows 0, 2 span: 1·row1 = 2·row0 + 0·row2. -/
def exA : List (List Int) := [[1, 2], [2, 4], [0, 1]]

theorem ex_span : spanB exA [0, 2] [1, 1, 1] [[1, 0], [2, 0], [0, 1]] 2 = true := by decide

end LibRankSpan

#print axioms LibRankSpan.nthI_nil
#print axioms LibRankSpan.zadd
#print axioms LibRankSpan.nthI_addL
#print axioms LibRankSpan.nthI_scaleL
#print axioms LibRankSpan.nthI_comboL
#print axioms LibRankSpan.span_sound
#print axioms LibRankSpan.ex_span
