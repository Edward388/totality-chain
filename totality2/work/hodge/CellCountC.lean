/-
  hodge/CellCountC.lean — HODGE goal HC-T3c-3g4b (the grid comparison with bounds on the corners only): the count
  bound CellCount.total_cnt asked |F x| <= B and |G x| <= B at every list x. The fine and coarse Riemann sums only
  read F on corners d (k m) and G on corners d k, so it is enough to ask the bounds there:
  F and G are replaced by their cut-offs F' = F on the corners (0 elsewhere), which have the same sums, the same
  inner-cell differences (the lifted inner points are corners, CornerLift.lift_mem), and are bounded everywhere.
    cpred, cutC          the corner test and the cut-off
    cutC_mem, cutC_bd    the cut-off agrees on corners and is bounded everywhere
    total_cnt_c          the statement
  Lean 4 core plus hodge/CellCount, hodge/GNormBd. Proofs by hand.
-/
import hodge.CellCount
import hodge.GNormBd

namespace CellCountC
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerSum CubeList CornerLift CubeRegroup CornerCube FineSplit GBd
  CellDiff CellTotal CornerCnt CellCount

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The zero of GQ is bounded by any L >= 0. -/
theorem gbd_zero (L : Q) (hL : ratPos.nn L) : GBd gzero L :=
  ⟨⟨GNormBd.nn_eq _ L (by show A L (N ratR.zero) = L; lib_ring) hL,
    GNormBd.nn_eq _ L (by show A L ratR.zero = L; lib_ring) hL⟩,
   ⟨GNormBd.nn_eq _ L (by show A L (N ratR.zero) = L; lib_ring) hL,
    GNormBd.nn_eq _ L (by show A L ratR.zero = L; lib_ring) hL⟩⟩

/-- The first test: length d. -/
def lpred (d : Nat) (x : List Nat) : Bool := decide (x.length = d)

/-- The second test: sum + d <= n. -/
def spred (d n : Nat) (x : List Nat) : Bool := decide (sumN x + d ≤ n)

/-- F cut off outside the corners d n. -/
def cutC (d n : Nat) (F : List Nat → GQ) : List Nat → GQ := CornerCube.cut (lpred d) (CornerCube.cut (spred d n) F)

/-- **On a corner the cut-off is F.** -/
theorem cutC_mem (d n : Nat) (F : List Nat → GQ) (x : List Nat) (hx : x ∈ corners d n) : cutC d n F x = F x := by
  obtain ⟨hl, hs⟩ := CornerMem.corners_mem d n x hx
  show CornerCube.cut (lpred d) (CornerCube.cut (spred d n) F) x = F x
  rw [CornerCube.cut_t (lpred d) _ x (dec_t hl), CornerCube.cut_t (spred d n) F x (dec_t hs)]

/-- **The cut-off is bounded everywhere when F is bounded on the corners.** -/
theorem cutC_bd (d n : Nat) (F : List Nat → GQ) (B : Q) (hB : ratPos.nn B)
    (hF : ∀ x, x ∈ corners d n → GBd (F x) B) (x : List Nat) : GBd (cutC d n F x) B := by
  show GBd (CornerCube.cut (lpred d) (CornerCube.cut (spred d n) F) x) B
  cases h1 : lpred d x with
  | false =>
    rw [CornerCube.cut_f (lpred d) _ x h1]
    exact gbd_zero B hB
  | true =>
    rw [CornerCube.cut_t (lpred d) _ x h1]
    cases h2 : spred d n x with
    | false =>
      rw [CornerCube.cut_f (spred d n) F x h2]
      exact gbd_zero B hB
    | true =>
      rw [CornerCube.cut_t (spred d n) F x h2]
      exact hF x (CornerMem.corners_of d n x (of_dec h1) (of_dec h2))

/-- **The grid comparison with the count, with the bounds asked on the corners only.** -/
theorem total_cnt_c (d k m : Nat) (hm : 0 < m) (F G : List Nat → GQ) (w B : Q) (hB : ratPos.nn B)
    (hw : ∀ c, c ∈ cube d (k + 1) → sumN c + d ≤ k → ∀ j, j ∈ cube d m → GBd (gsub (F (liftC m c j)) (G c)) w)
    (hF : ∀ x, x ∈ corners d (k * m) → GBd (F x) B) (hG : ∀ x, x ∈ corners d k → GBd (G x) B) :
    ∃ nb : Nat, bin d k + nb = bin d (k + d) ∧
      GBd (gsub (gsumL F (corners d (k * m))) (gsc (castN ratR (m ^ d)) (gsumL G (corners d k))))
        (A (M (castN ratR (bin d k)) (M (castN ratR (m ^ d)) w)) (M (castN ratR nb) (M (castN ratR (m ^ d)) (A B B)))) := by
  have hw' : ∀ c, c ∈ cube d (k + 1) → sumN c + d ≤ k → ∀ j, j ∈ cube d m →
      GBd (gsub (cutC d (k * m) F (liftC m c j)) (cutC d k G c)) w := by
    intro c hc hs j hj
    have hcl := (cube_mem d (k + 1) c hc).1
    have hcc : c ∈ corners d k := CornerMem.corners_of d k c hcl hs
    have hjm := cube_mem d m j hj
    rw [cutC_mem d (k * m) F (liftC m c j) (lift_mem d k m c j hcc hjm.1 hjm.2), cutC_mem d k G c hcc]
    exact hw c hc hs j hj
  obtain ⟨nb, hnb, t⟩ := total_cnt d k m hm (cutC d (k * m) F) (cutC d k G) w B hB hw'
    (cutC_bd d (k * m) F B hB hF) (cutC_bd d k G B hB hG)
  refine ⟨nb, hnb, ?_⟩
  rw [gsum_congr_mem (cutC d (k * m) F) F (corners d (k * m)) (fun x hx => cutC_mem d (k * m) F x hx),
    gsum_congr_mem (cutC d k G) G (corners d k) (fun x hx => cutC_mem d k G x hx)] at t
  exact t

end CellCountC

#print axioms CellCountC.gbd_zero
#print axioms CellCountC.lpred
#print axioms CellCountC.spred
#print axioms CellCountC.cutC
#print axioms CellCountC.cutC_mem
#print axioms CellCountC.cutC_bd
#print axioms CellCountC.total_cnt_c
