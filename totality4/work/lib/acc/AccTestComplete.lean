/-
  lib/acc/AccTestComplete.lean — T46 shared library, P vs NP cell 4 (A3-EW), completeness of the interpolation test:
  if the table is a polynomial P in k variables of degree ≤ d in each variable and k d ≤ D, then every interpolation
  test with D + 1 distinct nodes passes (test_complete): on the line b + t h the table is the univariate restriction
  restr P b h (ev_restr, lineK_aff) with at most k d + 1 ≤ D + 1 coefficients, so the Lagrange combination at the
  nodes gives its value (line_comb). So the honest table has no failing test (fail_zero). For a multilinear table
  (d = 1) D = k suffices.
    lineK_aff, map_pair_fst, map_map', corr_exact, test_complete, fail_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConcatCnt

namespace LibAccTestComplete
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccAffBij LibAccSZMulti LibAccMultiLine
open LibAccAxisPoly LibAccIdTest LibAccGridVote LibAccRowFail LibAccMPLin LibAccMarkov

variable {R : Type} (F : FFData R)

theorem lineK_aff (t : R) : ∀ (b h : List R), lineK F.K h.length b h t = aff F b t h
  | _, [] => rfl
  | b, _ :: h => congrArg (_ :: ·) (lineK_aff t b.tail h)

theorem map_pair_fst : ∀ ts : List R, (ts.map (fun t => (t, t))).map Prod.fst = ts
  | [] => rfl
  | t :: ts => congrArg (t :: ·) (map_pair_fst ts)

theorem map_map' {X Y Z : Type} (φ : X → Y) (ψ : Y → Z) : ∀ l : List X, (l.map φ).map ψ = l.map (fun x => ψ (φ x))
  | [] => rfl
  | x :: l => congrArg (ψ (φ x) :: ·) (map_map' φ ψ l)

/-- The Lagrange combination is exact on a polynomial of degree ≤ D. -/
theorem corr_exact (D : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (g : R → R) (p : List R)
    (hp : p.length ≤ D + 1) (hg : ∀ a, g a = ev F.K p a) (t0 : R) : corrV F ts g t0 ts = g t0 := by
  rw [corrV_sumR]
  have e := line_comb F D ts hd hn g p hp hg (ts.map (fun t => (t, t))) (map_pair_fst ts) t0
  rw [map_map'] at e
  exact e

/-- **Completeness: a low-degree table passes every interpolation test.** -/
theorem test_complete (D d k : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (P : MP R k)
    (hP : DegLe d k P) (hdeg : k * d ≤ D) (b h : List R) (hh : h.length = k) (s : R) :
    testOK F ts (evM F.K k P) b h s = true := by
  have hl : ∀ t, lineK F.K k b h t = aff F b t h := by subst hh; exact fun t => lineK_aff F t b h
  have hq : (restr F.K k P b h).length ≤ D + 1 := Nat.le_trans (len_restr F.K d k P b h hP) (Nat.succ_le_succ hdeg)
  have hg : ∀ t, evM F.K k P (aff F b t h) = ev F.K (restr F.K k P b h) t := fun t => by
    rw [ev_restr, hl]
  have ce := corr_exact F D ts hd hn (fun t => evM F.K k P (aff F b t h)) _ hq hg s
  unfold testOK
  cases F.dec (evM F.K k P (aff F b s h)) (corrV F ts (fun u => evM F.K k P (aff F b u h)) s ts) with
  | isTrue _ => rfl
  | isFalse ne => exact absurd ce.symm ne

/-- **The honest table has no failing test.** -/
theorem fail_zero (D d k : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (P : MP R k)
    (hP : DegLe d k P) (hdeg : k * d ≤ D) :
    sumN (fun p : List R × R => failB F ts (evM F.K k P) k p.1 p.2) (pairsL F.els (polysL F.els k)) = 0 := by
  have z : ∀ p : List R × R, p ∈ pairsL F.els (polysL F.els k) → failB F ts (evM F.K k P) k p.1 p.2 = 0 := fun p hp => by
    unfold failB
    rw [cntB_congr_mem _ (fun _ => false) _ (fun b _ => by
      rw [test_complete F D d k ts hd hn P hP hdeg b p.1 (len_polysL_mem F.els k p.1 (mem_pairsL_fst _ p _ hp)) p.2]; rfl)]
    exact LibAccLineDecode.cnt_false _
  rw [LibAccVoteCount.sumN_congr_mem _ (fun _ => 0) _ z]
  exact LibAccLowParam.sumN_zero _

end LibAccTestComplete

#print axioms LibAccTestComplete.lineK_aff
#print axioms LibAccTestComplete.map_pair_fst
#print axioms LibAccTestComplete.map_map'
#print axioms LibAccTestComplete.corr_exact
#print axioms LibAccTestComplete.test_complete
#print axioms LibAccTestComplete.fail_zero
