/-
  lib/acc/AccCodeCost.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, C2b): output lengths and lookup
  counts of the code-level functions of AccFieldBits / AccSeedCode (the statements 5 wires to CompF).
    len_app, len_bits', len_flat, len_mulLine, len_addLine, len_vecC, len_vecsC    output lengths
    tri                     tri n = 0 + 1 + … + (n − 1);  tri_le: tri n ≤ n·n
    pwCc, castCc, trcCc, idxCc, coefCc   the same computations returning (value, number of table lookups or
                            comparisons);  pwCc_spec, castCc_spec, trcCc_spec, idxCc_spec, coefCc_spec: the value is the
                            plain function and the count is n, n, e·(p1+2), tri n and cost_coef k E i
    cost_coef k E i = i + 1 + E·(k+2) + tri (k+1);  cost_vec, vecCost_spec: the lookups of vecC
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedCode

namespace LibAccCodeCost
open LibKumTower LibAccFieldTable LibAccFieldBits LibAccSeedCode

theorem len_app {A : Type} : ∀ (a b : List A), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = (a.length + 1) + b.length
    rw [len_app a b]
    lib_nat

theorem len_flat (W : Nat) (h : Nat → Nat) : ∀ n s, (flatL W h s n).length = n * W
  | 0, _ => (Nat.zero_mul W).symm
  | n + 1, s => by
    show (bitsW W (h s) ++ flatL W h (s + 1) n).length = (n + 1) * W
    rw [len_app, len_bits, len_flat W h n (s + 1)]
    lib_nat

section Field
variable {R : Type} (F : FFData R)

theorem len_mulLine (W : Nat) : (mulLine F W).length = F.els.length * F.els.length * W := len_flat W _ _ 0
theorem len_addLine (W : Nat) : (addLine F W).length = F.els.length * F.els.length * W := len_flat W _ _ 0

theorem len_vecC (k E x y : Nat) : ∀ i n, (vecC F k E x y i n).length = n
  | _, 0 => rfl
  | i, n + 1 => congrArg (· + 1) (len_vecC k E x y (i + 1) n)

theorem len_vecsC (k E n : Nat) : ∀ τ : List (Nat × Nat), (vecsC F k E n τ).length = τ.length
  | [] => rfl
  | _ :: τ => congrArg (· + 1) (len_vecsC k E n τ)

/-- powers with the lookup count. -/
def pwCc (i : Nat) : Nat → Nat × Nat
  | 0 => (oneC F, 0)
  | n + 1 => (mulI F (pwCc i n).1 i, (pwCc i n).2 + 1)

theorem pwCc_spec (i : Nat) : ∀ n, pwCc F i n = (pwC F i n, n)
  | 0 => rfl
  | n + 1 => by
    show (mulI F (pwCc F i n).1 i, (pwCc F i n).2 + 1) = (mulI F (pwC F i n) i, n + 1)
    rw [pwCc_spec i n]

/-- n · 1 with the lookup count. -/
def castCc : Nat → Nat × Nat
  | 0 => (zeroC F, 0)
  | n + 1 => (addI F (oneC F) (castCc n).1, (castCc n).2 + 1)

theorem castCc_spec : ∀ n, castCc F n = (castC F n, n)
  | 0 => rfl
  | n + 1 => by
    show (addI F (oneC F) (castCc F n).1, (castCc F n).2 + 1) = (addI F (oneC F) (castC F n), n + 1)
    rw [castCc_spec n]

/-- the trace with the lookup count. -/
def trcCc (p1 c : Nat) : Nat → Nat × Nat
  | 0 => (zeroC F, 0)
  | e + 1 => (addI F c (pwC F (trcCc p1 c e).1 (p1 + 1)), (trcCc p1 c e).2 + (p1 + 1) + 1)

theorem trcCc_spec (p1 c : Nat) : ∀ e, trcCc F p1 c e = (trcC F p1 c e, e * (p1 + 2))
  | 0 => by
    show (zeroC F, 0) = (zeroC F, 0 * (p1 + 2))
    rw [Nat.zero_mul]
  | e + 1 => by
    show (addI F c (pwC F (trcCc F p1 c e).1 (p1 + 1)), (trcCc F p1 c e).2 + (p1 + 1) + 1) =
      (addI F c (pwC F (trcC F p1 c e) (p1 + 1)), (e + 1) * (p1 + 2))
    rw [trcCc_spec p1 c e]
    show (_, e * (p1 + 2) + (p1 + 1) + 1) = (_, (e + 1) * (p1 + 2))
    rw [show e * (p1 + 2) + (p1 + 1) + 1 = (e + 1) * (p1 + 2) by lib_nat]

end Field

/-- 0 + 1 + … + (n − 1). -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

theorem tri_le : ∀ n, tri n ≤ n * n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show tri n + n ≤ (n + 1) * (n + 1)
    exact Nat.le_trans (Nat.add_le_add_right (tri_le n) n)
      (Nat.le_trans (Nat.le_add_right _ (n + 1)) (Nat.le_of_eq (by lib_nat)))

section Field2
variable {R : Type} (F : FFData R)

/-- the residue search with the count: at step n, n lookups for castC n and one comparison. -/
def idxCc (t : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => (cond (Nat.beq (castC F n) t) n (idxCc t n).1, (idxCc t n).2 + n + 1)

/-- tri n plus n comparisons. -/
def triC (n : Nat) : Nat := tri n + n

theorem idxCc_spec (t : Nat) : ∀ n, idxCc F t n = (idxC F t n, triC n)
  | 0 => rfl
  | n + 1 => by
    show (cond (Nat.beq (castC F n) t) n (idxCc F t n).1, (idxCc F t n).2 + n + 1) =
      (cond (Nat.beq (castC F n) t) n (idxC F t n), tri n + n + (n + 1))
    rw [idxCc_spec t n]
    show (_, tri n + n + n + 1) = (_, tri n + n + (n + 1))
    rw [show tri n + n + n + 1 = tri n + n + (n + 1) by lib_nat]

/-- lookups of one coefficient. -/
def cost_coef (k E i : Nat) : Nat := i + 1 + E * (k + 2) + triC (k + 1)

/-- one coefficient with the count. -/
def coefCc (k E x y i : Nat) : Nat × Nat :=
  ((idxCc F (trcCc F k (mulI F y (pwCc F x i).1) E).1 (k + 1)).1,
   (pwCc F x i).2 + 1 + (trcCc F k (mulI F y (pwCc F x i).1) E).2 +
     (idxCc F (trcCc F k (mulI F y (pwCc F x i).1) E).1 (k + 1)).2)

theorem coefCc_spec (k E x y i : Nat) : coefCc F k E x y i = (coefC F k E x y i, cost_coef k E i) := by
  unfold coefCc
  rw [pwCc_spec, trcCc_spec, idxCc_spec]
  rfl

/-- lookups of vecC i n. -/
def cost_vec (k E : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 => cost_coef k E i + cost_vec k E (i + 1) n

/-- the vector with the count. -/
def vecCc (k E x y : Nat) : Nat → Nat → List Nat × Nat
  | _, 0 => ([], 0)
  | i, n + 1 => ((coefCc F k E x y i).1 :: (vecCc k E x y (i + 1) n).1, (coefCc F k E x y i).2 + (vecCc k E x y (i + 1) n).2)

theorem vecCost_spec (k E x y : Nat) : ∀ i n, vecCc F k E x y i n = (vecC F k E x y i n, cost_vec k E i n)
  | _, 0 => rfl
  | i, n + 1 => by
    show ((coefCc F k E x y i).1 :: (vecCc F k E x y (i + 1) n).1, (coefCc F k E x y i).2 + (vecCc F k E x y (i + 1) n).2) =
      (coefC F k E x y i :: vecC F k E x y (i + 1) n, cost_coef k E i + cost_vec k E (i + 1) n)
    rw [coefCc_spec, vecCost_spec k E x y (i + 1) n]

end Field2

end LibAccCodeCost

#print axioms LibAccCodeCost.len_app
#print axioms LibAccCodeCost.len_flat
#print axioms LibAccCodeCost.len_mulLine
#print axioms LibAccCodeCost.len_addLine
#print axioms LibAccCodeCost.len_vecC
#print axioms LibAccCodeCost.len_vecsC
#print axioms LibAccCodeCost.pwCc_spec
#print axioms LibAccCodeCost.castCc_spec
#print axioms LibAccCodeCost.trcCc_spec
#print axioms LibAccCodeCost.tri_le
#print axioms LibAccCodeCost.idxCc_spec
#print axioms LibAccCodeCost.coefCc_spec
#print axioms LibAccCodeCost.vecCost_spec
