/-
  ym/MatEval — T45C-g7a step 6: values of polynomial matrices and of polynomials of them.
    coord_lt       the coordinate variables of the entries (i, j < N) lie below 2N²
    qMul_ext       the product of rational matrices depends only on the entries with indices < N
    atM_ext        equal values of the entries (i, j < N) of A, A′ give equal values of p(A), p(A′)
    ev_cmVar       the entries of the matrix of variables at o: values ρ (o + 2(iN+j)), ρ (o + 2(iN+j) + 1)
  Lean 4 core only, no axioms.
-/
import ym.VarDec

namespace MatEval

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg

theorem coord_lt1 (N i j : Nat) (hi : i < N) (hj : j < N) : 2 * (i * N + j) + 1 < 2 * N * N := by
  obtain ⟨a, ha⟩ := LibNatSub.le_ex (show j + 1 ≤ N from hj)
  obtain ⟨b, hb⟩ := LibNatSub.le_ex (show i + 1 ≤ N from hi)
  have s1 : 2 * (i * N + j) + 1 + 1 ≤ 2 * (i * N + (j + 1 + a)) := by lib_nat_le
  have s2 : 2 * (i * N + N) ≤ 2 * ((i + 1 + b) * N) := by lib_nat_le
  have s3 : 2 * (N * N) ≤ 2 * N * N := by lib_nat_le
  rw [← ha] at s1
  rw [← hb] at s2
  exact Nat.le_trans s1 (Nat.le_trans s2 s3)

theorem coord_lt0 (N i j : Nat) (hi : i < N) (hj : j < N) : 2 * (i * N + j) < 2 * N * N :=
  Nat.lt_trans (Nat.lt_succ_self _) (coord_lt1 N i j hi hj)

theorem pair_eq {a b : Q × Q} (h1 : a.1 = b.1) (h2 : a.2 = b.2) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

/-- **the product depends only on the entries below N** -/
theorem qMul_ext (N : Nat) (A A' B B' : CQ) (hA : ∀ i k, i < N → k < N → A i k = A' i k)
    (hB : ∀ k j, k < N → j < N → B k j = B' k j) (i j : Nat) (hi : i < N) (hj : j < N) :
    qMul N A B i j = qMul N A' B' i j := by
  show (sQ N _, sQ N _) = (sQ N _, sQ N _)
  rw [sQ_ext_lt N (fun k => ratR.add (ratR.mul (A i k).1 (B k j).1) (ratR.neg (ratR.mul (A i k).2 (B k j).2)))
      (fun k => ratR.add (ratR.mul (A' i k).1 (B' k j).1) (ratR.neg (ratR.mul (A' i k).2 (B' k j).2)))
      (fun k hk => by rw [hA i k hi hk, hB k j hk hj]),
    sQ_ext_lt N (fun k => ratR.add (ratR.mul (A i k).1 (B k j).2) (ratR.mul (A i k).2 (B k j).1))
      (fun k => ratR.add (ratR.mul (A' i k).1 (B' k j).2) (ratR.mul (A' i k).2 (B' k j).1))
      (fun k hk => by rw [hA i k hi hk, hB k j hk hj])]
  all_goals rfl

/-- **equal entry values give equal values of p(A)** -/
theorem atM_ext (N : Nat) (A A' : CM) (ρ ρ' : Nat → Q)
    (h : ∀ i j, i < N → j < N → evCM ρ A i j = evCM ρ' A' i j) (p : MP) :
    evP ρ (atM N A p) = evP ρ' (atM N A' p) := by
  show evP ρ (subst (sMat N A) p) = evP ρ' (subst (sMat N A') p)
  rw [evP_subst, evP_subst]
  exact HaarGenI.evP_ext (fun v => SMatLook.look_ext N A A' ρ ρ'
    (fun i j hi hj => ⟨congrArg Prod.fst (h i j hi hj), congrArg Prod.snd (h i j hi hj)⟩) v) p

/-- the entries of the matrix of variables at o -/
theorem ev_cmVar (ρ : Nat → Q) (N o i j : Nat) :
    evCM ρ (cmVar N o) i j = (ρ (o + 2 * (i * N + j)), ρ (o + 2 * (i * N + j) + 1)) := by
  show (evP ρ (mpV _), evP ρ (mpV _)) = _
  rw [evP_V, evP_V]

end MatEval

#print axioms MatEval.coord_lt1
#print axioms MatEval.coord_lt0
#print axioms MatEval.pair_eq
#print axioms MatEval.qMul_ext
#print axioms MatEval.atM_ext
#print axioms MatEval.ev_cmVar
