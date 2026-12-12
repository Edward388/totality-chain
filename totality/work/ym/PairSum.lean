/-
  ym/PairSum — T27, cycle 69 (link degree, step 4): direction pairs through a direction.
    prs d          all pairs (μ, ν), μ < ν < d  (prs (d+1) = prs d ++ [(μ, d) : μ < d])
    sumP           sums over pair lists
    pair_cnt       Σ_{(μ,ν) ∈ prs d} ([μ = λ] + [ν = λ]) + 1 = d for λ < d  (and = 0 for d ≤ λ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.PlaqThrough

namespace PairSum

open YMChain LatList LoopCert

def prs : Nat → List (Nat × Nat)
  | 0 => []
  | d + 1 => prs d ++ (upto d).map (fun μ => (μ, d))

def sumP (f : Nat × Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | x :: l => f x + sumP f l

theorem sumP_append (f : Nat × Nat → Nat) : ∀ a b, sumP f (a ++ b) = sumP f a + sumP f b
  | [], b => (Nat.zero_add _).symm
  | x :: a, b => by
    show f x + sumP f (a ++ b) = (f x + sumP f a) + sumP f b
    rw [sumP_append f a b, Nat.add_assoc]

def ib (b : Bool) : Nat := if b = true then 1 else 0

def g (lam : Nat) (p : Nat × Nat) : Nat := ib (p.1 == lam) + ib (p.2 == lam)

theorem sum_new (lam d : Nat) : ∀ m, sumP (g lam) ((upto m).map (fun μ => (μ, d))) = cntL (fun μ => μ == lam) (upto m) + m * ib (d == lam)
  | 0 => by show 0 = 0 + 0 * ib (d == lam); rw [Nat.zero_mul]
  | m + 1 => by
    show sumP (g lam) ((upto m ++ [m]).map (fun μ => (μ, d))) = cntL (fun μ => μ == lam) (upto m ++ [m]) + (m + 1) * ib (d == lam)
    rw [map_app, sumP_append, sum_new lam d m, cntL_append]
    show cntL (fun μ => μ == lam) (upto m) + m * ib (d == lam) + ((ib (m == lam) + ib (d == lam)) + 0) =
      cntL (fun μ => μ == lam) (upto m) + ((if (m == lam) = true then 1 else 0) + 0) + (m + 1) * ib (d == lam)
    generalize cntL (fun μ => μ == lam) (upto m) = a
    generalize ib (d == lam) = c
    show a + m * c + ((ib (m == lam) + c) + 0) = a + (ib (m == lam) + 0) + (m + 1) * c
    generalize ib (m == lam) = e
    lib_nat
where
  map_app {A B : Type} (f : A → B) : ∀ a b : List A, (a ++ b).map f = a.map f ++ b.map f
    | [], _ => rfl
    | x :: a, b => congrArg (List.cons (f x)) (map_app f a b)

theorem ib_ne (a b : Nat) (h : a ≠ b) : ib (a == b) = 0 := by
  show (if (a == b) = true then 1 else 0) = 0
  rw [show (a == b) = false from Bool.of_not_eq_true (fun e => h (Box3Area.beq_nat a b e))]; rfl

theorem ib_eq (a : Nat) : ib (a == a) = 1 := by
  show (if (a == a) = true then 1 else 0) = 1
  rw [SparseDot.beq_self]; rfl

/-- **Σ over pairs μ < ν < d of ([μ = λ] + [ν = λ]): d − 1 for λ < d, 0 for λ ≥ d.** -/
theorem pair_cnt (lam : Nat) : ∀ d, (lam + 1 ≤ d → sumP (g lam) (prs d) + 1 = d) ∧ (d ≤ lam → sumP (g lam) (prs d) = 0)
  | 0 => ⟨(fun h => nomatch h), (fun _ => rfl)⟩
  | d + 1 => by
    have ih := pair_cnt lam d
    have e : sumP (g lam) (prs (d + 1)) = sumP (g lam) (prs d) + (cntL (fun μ => μ == lam) (upto d) + d * ib (d == lam)) := by
      show sumP (g lam) (prs d ++ (upto d).map (fun μ => (μ, d))) = _
      rw [sumP_append, sum_new]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [e]
      rcases AnimalSum.le_succ_cases (lam + 1) d h with e1 | e1
      · have hl : lam = d := Nat.succ.inj e1
        rw [ih.2 (by rw [hl]; exact Nat.le_refl d), hl, cnt_upto_zero d d (Nat.le_refl d), ib_eq]
        show 0 + (0 + d * 1) + 1 = d + 1
        rw [Nat.zero_add, Nat.zero_add, Nat.mul_one]
      · rw [cnt_upto_eq lam d e1, ib_ne d lam (fun c => Nat.lt_irrefl lam (by rw [c] at e1; exact e1)), Nat.mul_zero]
        have := ih.1 e1
        generalize sumP (g lam) (prs d) = X at this ⊢
        rw [← this]
    · rw [e, ih.2 (Nat.le_of_succ_le h), cnt_upto_zero lam d (Nat.le_of_succ_le h),
        ib_ne d lam (fun c => Nat.lt_irrefl lam (by rw [← c] at h ⊢; exact h)), Nat.mul_zero]

end PairSum

#print axioms PairSum.prs
#print axioms PairSum.sumP
#print axioms PairSum.sumP_append
#print axioms PairSum.ib
#print axioms PairSum.g
#print axioms PairSum.sum_new
#print axioms PairSum.ib_ne
#print axioms PairSum.ib_eq
#print axioms PairSum.pair_cnt
