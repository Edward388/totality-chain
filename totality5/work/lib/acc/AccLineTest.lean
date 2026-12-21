/-
  lib/acc/AccLineTest.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3a): the
  point-line test and its votes. The proof has a table f of point values and a table Lt of line polynomials indexed
  by (base point, direction). The test picks a point y, a direction b and a parameter t, reads Lt at the line through
  y with base y − t b and checks that its value at t is f y. The votes at y are these line values over all (b, t);
  failAt y counts the votes against f y, and the total failures of the test are the sum of failAt over all points.
  So line_test_count: V times the number of points where f y lacks a strict majority of its votes is at most twice
  the number of failing test choices (V = number of (b, t) pairs).
    pairsBT, votesAt, cntNe, cntV_cntNe, len_votesAt, failAt, line_test_count
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMajVote

namespace LibAccLineTest
open DetChain LibRing LibPoly LibAccMultiLine LibAccMajVote

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- All (direction, parameter) pairs. -/
def pairsBT {D : Type} (ts : List R) : List D → List (D × R)
  | [] => []
  | b :: bs => ts.map (fun t => (b, t)) ++ pairsBT ts bs

/-- The votes at y: the line through y with base y − t b, read at t. -/
def votesAt (k : Nat) (Lt : List R → List R → List R) (y : List R) (ps : List (List R × R)) : List R :=
  ps.map (fun p => ev K (Lt (lineK K k y p.1 (K.neg p.2)) p.1) p.2)

def cntNe (v : R) : List R → Nat
  | [] => 0
  | w :: ws => (match decEq w v with | isTrue _ => 0 | isFalse _ => 1) + cntNe v ws

theorem cntV_cntNe (v : R) : ∀ ws : List R, cntV v ws + cntNe v ws = ws.length
  | [] => rfl
  | w :: ws => by
    have ih := cntV_cntNe v ws
    show (match decEq w v with | isTrue _ => 1 | isFalse _ => 0) + cntV v ws +
      ((match decEq w v with | isTrue _ => 0 | isFalse _ => 1) + cntNe v ws) = ws.length + 1
    cases decEq w v with
    | isTrue _ =>
      show 1 + cntV v ws + (0 + cntNe v ws) = ws.length + 1
      rw [← ih]; lib_nat
    | isFalse _ =>
      show 0 + cntV v ws + (1 + cntNe v ws) = ws.length + 1
      rw [← ih]; lib_nat

omit [DecidableEq R] in
theorem len_map' {A B : Type} (g : A → B) : ∀ l : List A, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_map' g l)

omit [DecidableEq R] in
theorem len_votesAt (k : Nat) (Lt : List R → List R → List R) (y : List R) (ps : List (List R × R)) :
    (votesAt K k Lt y ps).length = ps.length := len_map' _ ps

/-- Votes at y against the table value f y (= failing test choices with point y). -/
def failAt (k : Nat) (f : List R → R) (Lt : List R → List R → List R) (ps : List (List R × R)) (y : List R) : Nat :=
  cntNe (f y) (votesAt K k Lt y ps)

/-- **Point-line test: few failures leave few points without a majority.** -/
theorem line_test_count (k : Nat) (f : List R → R) (Lt : List R → List R → List R) (ps : List (List R × R))
    (pts : List (List R)) :
    ps.length * cntB (fun y => !(Nat.blt ps.length (2 * cntV (f y) (votesAt K k Lt y ps)))) pts ≤
      2 * sumN (failAt K k f Lt ps) pts :=
  bad_count ps.length (fun y => cntV (f y) (votesAt K k Lt y ps)) (failAt K k f Lt ps) pts
    (fun y _ => by
      show cntV (f y) (votesAt K k Lt y ps) + cntNe (f y) (votesAt K k Lt y ps) = ps.length
      rw [cntV_cntNe, len_votesAt])

end LibAccLineTest

#print axioms LibAccLineTest.cntV_cntNe
#print axioms LibAccLineTest.len_map'
#print axioms LibAccLineTest.len_votesAt
#print axioms LibAccLineTest.line_test_count
