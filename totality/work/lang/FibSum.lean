/-
  lang/FibSum — T48, cycle 722: **the 2-to-1 fibre sum for X = x + c/x** (OPEN 256a-split, step (ii-a)).
  In 𝔽_p (p = 2m + 3 prime), c ≠ 0, 2h = 1, for every g : 𝔽_p → ℤ:
    key        [(2x − X)² = X² − 4c] = [x ≠ 0] · [X = x + c/x]
    fib_sum    Σ_{x ≠ 0} g(x + c/x) = Σ_X g(X) · (1 + χ(X² − 4c))
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.SqCount
import lang.CharSumGen
import lang.G4Gen

namespace FibSum

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount

variable (m : Nat)

theorem four_cancel (h a : Zp (2 * m + 1 + 1))
    (hh : (K m).add h h = (K m).one) (ha : (K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) a = (K m).zero) :
    a = (K m).zero := by
  have e : a = (K m).mul ((K m).mul h h) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) a) := by
    calc a = (K m).mul ((K m).mul ((K m).add h h) ((K m).add h h)) a := by rw [hh]; lib_ring
      _ = _ := by lib_ring
  rw [e, ha]; lib_ring

/-- [(2x − X)² = X² − 4c] ⇔ x ≠ 0 ∧ X = x + c/x. -/
theorem key (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h c : Zp (2 * m + 1 + 1))
    (hh : (K m).add h h = (K m).one) (hc : c ≠ (K m).zero) (x X : Zp (2 * m + 1 + 1)) :
    delta LibInt.intR ((K m).mul ((K m).add ((K m).add x x) ((K m).neg X)) ((K m).add ((K m).add x x) ((K m).neg X)))
        ((K m).add ((K m).mul X X) ((K m).neg ((K m).add ((K m).add c c) ((K m).add c c))))
      = if x = (K m).zero then 0 else delta LibInt.intR X ((K m).add x ((K m).mul c (CharSumGen.iv (2 * m) x))) := by
  by_cases hx : x = (K m).zero
  · rw [ite_pos' _ _ hx]
    unfold delta
    refine ite_neg' _ _ (fun e => hc ?_)
    apply four_cancel m h c hh
    have e2 : (K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) c =
        (K m).add ((K m).mul ((K m).add ((K m).add x x) ((K m).neg X)) ((K m).add ((K m).add x x) ((K m).neg X)))
          ((K m).neg ((K m).add ((K m).mul X X) ((K m).neg ((K m).add ((K m).add c c) ((K m).add c c))))) := by
      rw [hx]; lib_ring
    rw [e2, e]; lib_ring
  · rw [ite_neg' _ _ hx]
    have hw := CharSumGen.iv_mul (2 * m) hpr x hx
    generalize CharSumGen.iv (2 * m) x = w at hw ⊢
    unfold delta
    by_cases hX : X = (K m).add x ((K m).mul c w)
    · rw [ite_pos' _ _ hX, ite_pos' _ _ (by
        rw [hX]
        calc _ = (K m).add ((K m).mul ((K m).add x ((K m).mul c w)) ((K m).add x ((K m).mul c w)))
                ((K m).add ((K m).neg ((K m).add ((K m).add c c) ((K m).add c c)))
                  ((K m).mul ((K m).add ((K m).add c c) ((K m).add c c)) ((K m).add (K m).one ((K m).neg ((K m).mul w x))))) := by lib_ring
          _ = _ := by rw [hw]; lib_ring)]
    · rw [ite_neg' _ _ hX, ite_neg' _ _ (fun e => hX ?_)]
      have e4 : (K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one))
          ((K m).mul x ((K m).add ((K m).add x ((K m).neg X)) ((K m).mul c w))) = (K m).zero := by
        calc _ = (K m).add ((K m).add ((K m).mul ((K m).add ((K m).add x x) ((K m).neg X)) ((K m).add ((K m).add x x) ((K m).neg X)))
                  ((K m).neg ((K m).add ((K m).mul X X) ((K m).neg ((K m).add ((K m).add c c) ((K m).add c c))))))
                ((K m).mul ((K m).add ((K m).add c c) ((K m).add c c)) ((K m).add ((K m).mul w x) ((K m).neg (K m).one))) := by lib_ring
          _ = (K m).zero := by rw [e, hw]; lib_ring
      have e5 := four_cancel m h _ hh e4
      rcases G4Gen.mul_eq_zero m hpr _ _ e5 with e6 | e6
      · exact absurd e6 hx
      · calc X = (K m).add ((K m).add x ((K m).mul c w)) ((K m).neg ((K m).add ((K m).add x ((K m).neg X)) ((K m).mul c w))) := by lib_ring
          _ = _ := by rw [e6]; lib_ring

/-- **Σ_{x ≠ 0} g(x + c/x) = Σ_X g(X)(1 + χ(X² − 4c)).** -/
theorem fib_sum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h c : Zp (2 * m + 1 + 1))
    (hh : (K m).add h h = (K m).one) (hc : c ≠ (K m).zero) (g : Zp (2 * m + 1 + 1) → Int) :
    sumK LibInt.intR (fun x => if x = (K m).zero then 0 else g ((K m).add x ((K m).mul c (CharSumGen.iv (2 * m) x)))) (ConicSum.L m)
      = sumK LibInt.intR (fun X => g X * (1 + chi m ((K m).add ((K m).mul X X) ((K m).neg ((K m).add ((K m).add c c) ((K m).add c c)))))) (ConicSum.L m) := by
  have hcomp : Complete LibInt.intR (ConicSum.L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  -- 1 + χ(D) = Σ_u [u² = D] = Σ_x [(2x − X)² = D]
  have h1 : ∀ X, g X * (1 + chi m ((K m).add ((K m).mul X X) ((K m).neg ((K m).add ((K m).add c c) ((K m).add c c)))))
      = sumK LibInt.intR (fun x => LibInt.intR.mul (g X) (if x = (K m).zero then 0 else delta LibInt.intR X ((K m).add x ((K m).mul c (CharSumGen.iv (2 * m) x))))) (ConicSum.L m) := fun X => by
    rw [← sq_count m hpr]
    rw [← reindex LibInt.intR _ hcomp (fun x => (K m).add ((K m).add x x) ((K m).neg X)) (fun u => (K m).mul h ((K m).add u X))
      (fun x => by
        calc (K m).mul h ((K m).add ((K m).add ((K m).add x x) ((K m).neg X)) X) = (K m).mul ((K m).add h h) x := by lib_ring
          _ = x := by rw [hh]; lib_ring)
      (fun u => by
        calc (K m).add ((K m).add ((K m).mul h ((K m).add u X)) ((K m).mul h ((K m).add u X))) ((K m).neg X)
            = (K m).add ((K m).mul ((K m).add h h) ((K m).add u X)) ((K m).neg X) := by lib_ring
          _ = u := by rw [hh]; lib_ring)]
    show LibInt.intR.mul (g X) _ = _
    rw [mul_sumK]
    exact sumK_ext LibInt.intR _ _ (fun x => by rw [key m hpr h c hh hc x X]) _
  rw [sumK_ext LibInt.intR _ _ h1, sumK_swap]
  refine sumK_ext LibInt.intR _ _ (fun x => ?_) _
  by_cases hx : x = (K m).zero
  · rw [ite_pos' _ _ hx]
    rw [sumK_ext LibInt.intR _ (fun _ => LibInt.intR.zero) (fun X => by rw [ite_pos' _ _ hx]; show LibInt.intR.mul (g X) LibInt.intR.zero = LibInt.intR.zero; exact DetChain.mul_zero LibInt.intR _)]
    exact (zsum0 _).symm
  · rw [ite_neg' _ _ hx]
    rw [sumK_ext LibInt.intR _ (fun X => LibInt.intR.mul (delta LibInt.intR X ((K m).add x ((K m).mul c (CharSumGen.iv (2 * m) x)))) (g X))
      (fun X => by rw [ite_neg' _ _ hx]; exact LibInt.intR.mul_comm _ _)]
    exact (pick LibInt.intR _ hcomp g _).symm

end FibSum

#print axioms FibSum.four_cancel
#print axioms FibSum.key
#print axioms FibSum.fib_sum
