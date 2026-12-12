/-
  lib/MinorCert.lean — T46 shared library (rank ≥ r certificates for integer matrices given as row lists):
    nthN, subL A ri ci          the submatrix of A on rows ri and columns ci (row lists, as LibSmithCheck.matL reads them)
    sub_entry                   matL (subL A ri ci) a b = matL A ri[a] ci[b]   (a < |ri|, b < |ci|)
    rows_indep_cert             a Smith certificate (smithB, nonzero diagonal) for P  ⇒  rows of P independent over ℤ
    sub_rows_indep              the same for the selected rows of A restricted to the selected columns:
                                Σ_a c_a A[ri[a]][ci[b]] = 0 for all b < r  ⇒  c = 0
  (agent1 T21: rank_ℚ of the Bianchi relation matrices from below.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SmithCheck
import lib.MinorIndep

namespace LibMinorCert
open DetChain LibRing LibSum LibSemi LibMat LibDet LibInt LibSmithDet LibSmithCheck LibMinorIndep

def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, j + 1 => nthN xs j

def subRow (r : List Int) (ci : List Nat) : List Int := ci.map (fun j => nthI r j)

def subL (A : List (List Int)) (ri ci : List Nat) : List (List Int) := ri.map (fun i => subRow (nthR A i) ci)

theorem nthI_sub (r : List Int) : ∀ (ci : List Nat) (b : Nat), b < ci.length →
    nthI (subRow r ci) b = nthI r (nthN ci b)
  | [], b, h => absurd h (Nat.not_lt_zero b)
  | _ :: _, 0, _ => rfl
  | _ :: cs, b + 1, h => nthI_sub r cs b (Nat.lt_of_succ_lt_succ h)

theorem nthR_sub (A : List (List Int)) (ci : List Nat) : ∀ (ri : List Nat) (a : Nat), a < ri.length →
    nthR (subL A ri ci) a = subRow (nthR A (nthN ri a)) ci
  | [], a, h => absurd h (Nat.not_lt_zero a)
  | _ :: _, 0, _ => rfl
  | _ :: rs, a + 1, h => nthR_sub A ci rs a (Nat.lt_of_succ_lt_succ h)

/-- **Entries of the submatrix.** -/
theorem sub_entry (A : List (List Int)) (ri ci : List Nat) (a b : Nat) (ha : a < ri.length) (hb : b < ci.length) :
    matL (subL A ri ci) a b = matL A (nthN ri a) (nthN ci b) := by
  show nthI (nthR (subL A ri ci) a) b = nthI (nthR A (nthN ri a)) (nthN ci b)
  rw [nthR_sub A ci ri a ha]
  exact nthI_sub _ ci b hb

/-- **A Smith certificate with nonzero diagonal makes the rows of P independent.** -/
theorem rows_indep_cert (n : Nat) (U U' P V V' W D : List (List Int)) (h : smithB n U U' P V V' W D = true)
    (hd : diagNZ D n = true) (c : Nat → Int)
    (hrel : ∀ k, k < n → sum (toSemi intR) (fun i => intR.mul (c i) (matL P i k)) (rng n) = intR.zero) :
    ∀ j, j < n → c j = intR.zero :=
  rows_indep intR int_noZD n (matL P) c (smith_check_ne n U U' P V V' W D h hd) hrel

/-- **Selected rows of A, restricted to selected columns, are independent (rank A ≥ r).** -/
theorem sub_rows_indep (A : List (List Int)) (ri ci : List Nat) (r : Nat) (hr : ri.length = r) (hc : ci.length = r)
    (U U' V V' W D : List (List Int)) (h : smithB r U U' (subL A ri ci) V V' W D = true)
    (hd : diagNZ D r = true) (c : Nat → Int)
    (hrel : ∀ b, b < r → sum (toSemi intR) (fun a => intR.mul (c a) (matL A (nthN ri a) (nthN ci b))) (rng r) = intR.zero) :
    ∀ j, j < r → c j = intR.zero := by
  apply rows_indep_cert r U U' (subL A ri ci) V V' W D h hd c
  intro k hk
  rw [sum_ext_mem (toSemi intR) _ (fun a => intR.mul (c a) (matL A (nthN ri a) (nthN ci k))) (rng r) (fun a ha => by
    have ha' : a < ri.length := by rw [hr]; exact LibBinom.mem_rng ha
    have hk' : k < ci.length := by rw [hc]; exact hk
    show intR.mul (c a) (matL (subL A ri ci) a k) = intR.mul (c a) (matL A (nthN ri a) (nthN ci k))
    rw [sub_entry A ri ci a k ha' hk'])]
  exact hrel k hk

/-- Example: rows 0, 2 and columns 0, 2 of a 3 × 3 integer matrix give the minor [[2,0],[0,3]]. -/
def exA : List (List Int) := [[2, 1, 0], [1, 1, 0], [0, 0, 3]]

theorem ex_sub : subL exA [0, 2] [0, 2] = [[2, 0], [0, 3]] := rfl

theorem ex_smith : smithB 2 [[1, 0], [0, 1]] [[1, 0], [0, 1]] (subL exA [0, 2] [0, 2]) [[1, 0], [0, 1]] [[1, 0], [0, 1]]
    [[2, 0], [0, 3]] [[2, 0], [0, 3]] = true := by decide

theorem ex_indep (c : Nat → Int)
    (hrel : ∀ b, b < 2 → sum (toSemi intR) (fun a => intR.mul (c a) (matL exA (nthN [0, 2] a) (nthN [0, 2] b))) (rng 2) = intR.zero) :
    ∀ j, j < 2 → c j = intR.zero :=
  sub_rows_indep exA [0, 2] [0, 2] 2 rfl rfl _ _ _ _ _ _ ex_smith (by decide) c hrel

end LibMinorCert

#print axioms LibMinorCert.nthI_sub
#print axioms LibMinorCert.nthR_sub
#print axioms LibMinorCert.sub_entry
#print axioms LibMinorCert.rows_indep_cert
#print axioms LibMinorCert.sub_rows_indep
#print axioms LibMinorCert.ex_sub
#print axioms LibMinorCert.ex_smith
#print axioms LibMinorCert.ex_indep
