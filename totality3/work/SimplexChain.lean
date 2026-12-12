/-
  SimplexChain.lean
  Counting the faces of the boundary of a simplex (link 54).

  Lean 4 core plus FTAChain, FrobChain (Pascal binomial `C`, `sumTo`) and
  DefectChain (`even_eq_odd`). Proofs are hand-written terms and plain
  rewriting; no omega / simp / ring / decide / norm_num / linarith.
  Concrete numbers are checked with `rfl`.

  ∂Δ^m has `faces m k = C (m+1) (k+1)` faces of dimension k, for k < m.
  The Euler characteristic χ = Σ_k (-1)^k faces m k is written without signs
  as `chiEven m = chiOdd m + 2 * par (m + 1)`, i.e. χ = 1 + (-1)^(m+1).

  Proved here:
    par_dbl, par_dbl1, par_cases   parity weight
    sum_tail_zero                   vanishing tail terms
    evenSum_w, oddSum_w             DefectChain's halves as weighted sums
    w_succ, v_succ                  peel off the i = 0 and i = m+1 terms
    add_right_cancel'               a + k = b + k → a = b
    euler_char                      every m: χ(∂Δ^m) = 1 + (-1)^(m+1)
    euler_odd, euler_even           χ = 2 for odd m, χ = 0 for even m ≥ 2
    fvec5, chi5                     ∂Δ^5: (6,15,20,15,6), χ = 2
    C_succ_self, cofaces_eq         k < m: a k-face lies in m - k facets
    triangle5                       a triangle of ∂Δ^5 lies in 3 four-simplices
-/
import DefectChain

namespace SimplexChain
open FTAChain FrobChain DefectChain

/-! ## Faces -/

/-- Number of k-faces of ∂Δ^m (choose k+1 of the m+1 vertices). -/
def faces (m k : Nat) : Nat := C (m + 1) (k + 1)

/-- Parity weight: `par k = 1` for even k, `0` for odd k. -/
def par : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => par n

/-- Σ over even dimensions k < m. -/
def chiEven (m : Nat) : Nat := sumTo m (fun k => par k * faces m k)

/-- Σ over odd dimensions k < m. -/
def chiOdd (m : Nat) : Nat := sumTo m (fun k => par (k + 1) * faces m k)

theorem par_dbl : ∀ j : Nat, par (j + j) = 1
  | 0 => rfl
  | j + 1 => by
    rw [← Nat.add_assoc (j + 1) j 1, Nat.add_right_comm j 1 j]
    show par (j + j) = 1
    exact par_dbl j

theorem par_dbl1 : ∀ j : Nat, par (j + j + 1) = 0
  | 0 => rfl
  | j + 1 => by
    rw [← Nat.add_assoc (j + 1) j 1, Nat.add_right_comm j 1 j]
    show par (j + j + 1) = 0
    exact par_dbl1 j

theorem par_cases : ∀ m : Nat, (par m = 1 ∧ par (m + 1) = 0) ∨ (par m = 0 ∧ par (m + 1) = 1)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | 1 => Or.inr ⟨rfl, rfl⟩
  | m + 2 => par_cases m

/-! ## Weighted binomial sums -/

theorem sum_tail_zero (n : Nat) (g : Nat → Nat) (h : ∀ j, g (n + j) = 0) :
    ∀ k : Nat, sumTo (n + k) g = sumTo n g
  | 0 => rfl
  | k + 1 => by
    show sumTo (n + k) g + g (n + k) = sumTo n g
    rw [sum_tail_zero n g h k, h k, Nat.add_zero]

/-- `Σ_{i ≤ l} par i * C l i`. -/
def W (l : Nat) : Nat := sumTo (l + 1) (fun i => par i * C l i)

/-- `Σ_{i ≤ l} par (i+1) * C l i`. -/
def V (l : Nat) : Nat := sumTo (l + 1) (fun i => par (i + 1) * C l i)

theorem tail_C (l : Nat) (w : Nat → Nat) (j : Nat) : w (l + 1 + j) * C l (l + 1 + j) = 0 := by
  rw [Nat.add_right_comm l 1 j, C_gt l j, Nat.mul_zero]

theorem evenSum_w (l : Nat) : evenSum l = W l := by
  show sumTo (l + 1) (fun j => C l (j + j)) = W l
  have e : sumTo (l + 1) (fun j => C l (j + j))
      = sumTo (l + 1) (fun j => par (j + j) * C l (j + j) + par (j + j + 1) * C l (j + j + 1)) :=
    sum_ext _ _ _ (fun j _ => by rw [par_dbl, par_dbl1, Nat.one_mul, Nat.zero_mul, Nat.add_zero])
  rw [e, ← sum_pairs (fun i => par i * C l i) (l + 1)]
  exact sum_tail_zero (l + 1) _ (tail_C l par) (l + 1)

theorem oddSum_w (l : Nat) : oddSum l = V l := by
  show sumTo (l + 1) (fun j => C l (j + j + 1)) = V l
  have e : sumTo (l + 1) (fun j => C l (j + j + 1))
      = sumTo (l + 1)
          (fun j => par (j + j + 1) * C l (j + j) + par (j + j + 1 + 1) * C l (j + j + 1)) :=
    sum_ext _ _ _ (fun j _ => by
      rw [par_dbl1]
      show C l (j + j + 1) = 0 * C l (j + j) + par (j + j) * C l (j + j + 1)
      rw [par_dbl, Nat.one_mul, Nat.zero_mul, nzero_add])
  rw [e, ← sum_pairs (fun i => par (i + 1) * C l i) (l + 1)]
  exact sum_tail_zero (l + 1) _ (tail_C l (fun i => par (i + 1))) (l + 1)

theorem w_succ (m : Nat) : W (m + 1) = 1 + (chiOdd m + par (m + 1)) := by
  show sumTo (m + 1 + 1) (fun i => par i * C (m + 1) i) = _
  rw [sum_shift]
  show 1 * 1 + (chiOdd m + par (m + 1) * C (m + 1) (m + 1)) = _
  rw [C_self, Nat.mul_one (par (m + 1))]

theorem v_succ (m : Nat) : V (m + 1) = chiEven m + par m := by
  show sumTo (m + 1 + 1) (fun i => par (i + 1) * C (m + 1) i) = _
  rw [sum_shift]
  show 0 * 1 + (chiEven m + par m * C (m + 1) (m + 1)) = _
  rw [C_self, Nat.mul_one (par m)]
  exact nzero_add _

/-! ## The Euler characteristic -/

/-- Right cancellation, by hand (the core lemma uses `propext`). -/
theorem add_right_cancel' {a b : Nat} : ∀ k : Nat, a + k = b + k → a = b
  | 0, h => h
  | k + 1, h => add_right_cancel' k (succ_inj' h)

/-- **χ(∂Δ^m) = 1 + (-1)^(m+1)**, written in natural numbers:
    the even-dimensional count equals the odd-dimensional count plus
    `2` if m is odd and plus `0` if m is even. -/
theorem euler_char (m : Nat) : chiEven m = chiOdd m + 2 * par (m + 1) := by
  have h0 : evenSum (m + 1) = oddSum (m + 1) :=
    even_eq_odd (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  have h : 1 + (chiOdd m + par (m + 1)) = chiEven m + par m :=
    (w_succ m).symm.trans ((evenSum_w _).symm.trans (h0.trans ((oddSum_w _).trans (v_succ m))))
  cases par_cases m with
  | inl hp =>
    have h1 : 1 + (chiOdd m + 0) = chiEven m + 1 :=
      (congrArg (fun t => 1 + (chiOdd m + t)) hp.2).symm.trans
        (h.trans (congrArg (fun t => chiEven m + t) hp.1))
    rw [hp.2]
    exact (add_right_cancel' 1 ((Nat.add_comm 1 (chiOdd m)).symm.trans h1)).symm
  | inr hp =>
    have h1 : 1 + (chiOdd m + 1) = chiEven m + 0 :=
      (congrArg (fun t => 1 + (chiOdd m + t)) hp.2).symm.trans
        (h.trans (congrArg (fun t => chiEven m + t) hp.1))
    rw [hp.2]
    exact h1.symm.trans (Nat.add_comm 1 (chiOdd m + 1))

/-- Odd m = 2n+1: χ(∂Δ^m) = 2. -/
theorem euler_odd (n : Nat) : chiEven (n + n + 1) = chiOdd (n + n + 1) + 2 := by
  rw [euler_char, Nat.add_assoc (n + n) 1 1]
  show chiOdd (n + n + 1) + 2 * par (n + n) = _
  rw [par_dbl]

/-- Even m = 2n+2 ≥ 2: χ(∂Δ^m) = 0. -/
theorem euler_even (n : Nat) : chiEven (n + n + 2) = chiOdd (n + n + 2) := by
  rw [euler_char]
  show chiOdd (n + n + 2) + 2 * par (n + n + 1) = _
  rw [par_dbl1]
  rfl

/-! ## ∂Δ^5 -/

def fvec (m : Nat) : List Nat := (List.range m).map (faces m)

theorem fvec5 : fvec 5 = [6, 15, 20, 15, 6] := rfl

theorem chi5 : chiEven 5 = 32 ∧ chiOdd 5 = 30 ∧ chiEven 5 = chiOdd 5 + 2 := ⟨rfl, rfl, rfl⟩

/-! ## Facets through a face -/

/-- Number of (m-1)-faces of ∂Δ^m containing a fixed k-face:
    choose the missing m-1-k vertices among the other m-k. -/
def cofaces (m k : Nat) : Nat := C (m - k) (m - k - 1)

theorem C_succ_self : ∀ n : Nat, C (n + 1) n = n + 1
  | 0 => rfl
  | n + 1 => by
    show C (n + 1) n + C (n + 1) (n + 1) = n + 1 + 1
    rw [C_succ_self n, C_self]

/-- **k < m: a k-face of ∂Δ^m lies in exactly m - k facets.** -/
theorem cofaces_eq (m k : Nat) (h : k < m) : cofaces m k = m - k := by
  show C (m - k) (m - k - 1) = m - k
  rw [← sub_succ_add m k h]
  exact C_succ_self (m - (k + 1))

/-- A triangle of ∂Δ^5 lies in 3 four-simplices. -/
theorem triangle5 : cofaces 5 2 = 3 ∧ faces 5 2 = 20 := ⟨rfl, rfl⟩

end SimplexChain

#print axioms SimplexChain.par_dbl
#print axioms SimplexChain.par_dbl1
#print axioms SimplexChain.par_cases
#print axioms SimplexChain.sum_tail_zero
#print axioms SimplexChain.tail_C
#print axioms SimplexChain.evenSum_w
#print axioms SimplexChain.oddSum_w
#print axioms SimplexChain.w_succ
#print axioms SimplexChain.v_succ
#print axioms SimplexChain.add_right_cancel'
#print axioms SimplexChain.euler_char
#print axioms SimplexChain.euler_odd
#print axioms SimplexChain.euler_even
#print axioms SimplexChain.fvec5
#print axioms SimplexChain.chi5
#print axioms SimplexChain.C_succ_self
#print axioms SimplexChain.cofaces_eq
#print axioms SimplexChain.triangle5
