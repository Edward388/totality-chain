/-
  ym/BTail1 — T45, G56e-4b4c (1): size of the alternating binomial truncation (x = 1 − y ≥ 0):
      |1 − Tr(y, n, k)| ≤ (1 + x)ⁿ − 1 ≤ n·x·(1 + x)ⁿ          (every order k)
  from D(n+1, k+1) = D(n, k+1) + x·(1 − D(n, k)), D = 1 − Tr.  Used for the far tail of the telescoping sum, where
  4ex is not small.  Lean 4 core only, no axioms.
-/
import ym.BonfK
import ym.BDom

namespace BTail1

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_ge1 (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) : ∀ n, O.le K.one (pwR K (K.add K.one x) n)
  | 0 => O.le_refl _
  | n + 1 => by
    have ih := pw_ge1 h1 x hx n
    have p0 : O.le K.zero (pwR K (K.add K.one x) n) := O.le_trans _ _ _ h1 ih
    have t := O.add_le_add _ _ _ _ ih (O.mul_nonneg _ _ p0 hx)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
    · show K.one = K.add K.one K.zero
      lib_ring
    · show _ = K.mul (pwR K (K.add K.one x) n) (K.add K.one x)
      generalize pwR K (K.add K.one x) n = p; lib_ring

theorem step_bounds (h1 : O.le K.zero K.one) (x B d1 d0 : R) (hx : O.le K.zero x)
    (a1 : O.le (K.neg B) d1) (a2 : O.le d1 B) (b1 : O.le (K.neg B) d0) (b2 : O.le d0 B) :
    O.le (K.neg (K.add B (K.mul x (K.add K.one B)))) (K.add d1 (K.mul x (K.add K.one (K.neg d0)))) ∧
    O.le (K.add d1 (K.mul x (K.add K.one (K.neg d0)))) (K.add B (K.mul x (K.add K.one B))) := by
  have two : O.le K.zero (K.add K.one K.one) := HeatGoodL.add_nn K O _ _ h1 h1
  constructor
  · apply DiagCIg.le_of_sub K O
    refine BDom.nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (BDom.subNN K O _ _ a1)
      (O.mul_nonneg _ _ hx (HeatGoodL.add_nn K O _ _ (BDom.subNN K O _ _ b2) two)))
    lib_ring
  · apply DiagCIg.le_of_sub K O
    refine BDom.nn_of_eq K O _ _ ?_ (HeatGoodL.add_nn K O _ _ (BDom.subNN K O _ _ a2)
      (O.mul_nonneg _ _ hx (BDom.subNN K O _ _ b1)))
    lib_ring

/-- −B ≤ 1 − Tr ≤ B with B = (1 + x)ⁿ − 1 -/
theorem trD (h1 : O.le K.zero K.one) (y : R) (hx : O.le K.zero (K.add K.one (K.neg y))) : ∀ n k,
    O.le (K.neg (K.add (pwR K (K.add K.one (K.add K.one (K.neg y))) n) (K.neg K.one))) (K.add K.one (K.neg (BonfK.Tr K y n k))) ∧
    O.le (K.add K.one (K.neg (BonfK.Tr K y n k))) (K.add (pwR K (K.add K.one (K.add K.one (K.neg y))) n) (K.neg K.one))
  | 0, k => by
    have e : K.add K.one (K.neg (BonfK.Tr K y 0 k)) = K.zero := by
      show K.add K.one (K.neg K.one) = K.zero; lib_ring
    have e2 : K.add (pwR K (K.add K.one (K.add K.one (K.neg y))) 0) (K.neg K.one) = K.zero := by
      show K.add K.one (K.neg K.one) = K.zero; lib_ring
    rw [e, e2]
    have e3 : K.neg K.zero = K.zero := by lib_ring
    rw [e3]; exact ⟨O.le_refl _, O.le_refl _⟩
  | n + 1, 0 => by
    have e : K.add K.one (K.neg (BonfK.Tr K y (n + 1) 0)) = K.zero := by
      rw [BonfK.tr_zero]; lib_ring
    rw [e]
    have hB := BDom.subNN K O _ _ (pw_ge1 K O h1 _ hx (n + 1))
    refine ⟨?_, hB⟩
    have s := O.add_le_add _ _ _ _ hB (O.le_refl (K.neg (K.add (pwR K (K.add K.one (K.add K.one (K.neg y))) (n + 1)) (K.neg K.one))))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · generalize pwR K (K.add K.one (K.add K.one (K.neg y))) (n + 1) = p; lib_ring
    · generalize pwR K (K.add K.one (K.add K.one (K.neg y))) (n + 1) = p; lib_ring
  | n + 1, k + 1 => by
    have a := trD h1 y hx n (k + 1)
    have b := trD h1 y hx n k
    have eD : K.add K.one (K.neg (BonfK.Tr K y (n + 1) (k + 1))) =
        K.add (K.add K.one (K.neg (BonfK.Tr K y n (k + 1))))
          (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg (K.add K.one (K.neg (BonfK.Tr K y n k)))))) := by
      rw [BonfK.tr_succ]; generalize BonfK.Tr K y n (k + 1) = u; generalize BonfK.Tr K y n k = v; lib_ring
    have eB : K.add (pwR K (K.add K.one (K.add K.one (K.neg y))) (n + 1)) (K.neg K.one) =
        K.add (K.add (pwR K (K.add K.one (K.add K.one (K.neg y))) n) (K.neg K.one))
          (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.add (pwR K (K.add K.one (K.add K.one (K.neg y))) n) (K.neg K.one)))) := by
      show K.add (K.mul (pwR K (K.add K.one (K.add K.one (K.neg y))) n) (K.add K.one (K.add K.one (K.neg y)))) (K.neg K.one) = _
      generalize pwR K (K.add K.one (K.add K.one (K.neg y))) n = p; generalize K.add K.one (K.neg y) = x; lib_ring
    rw [eD, eB]
    exact step_bounds K O h1 _ _ _ _ hx a.1 a.2 b.1 b.2

/-- (1 + x)ⁿ − 1 ≤ n·x·(1 + x)ⁿ -/
theorem pw_sub (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) : ∀ n,
    O.le (K.add (pwR K (K.add K.one x) n) (K.neg K.one)) (K.mul (K.mul (cN K n) x) (pwR K (K.add K.one x) n))
  | 0 => N0Close.le_eq K O _ _ (by show K.add K.one (K.neg K.one) = K.mul (K.mul K.zero x) K.one; lib_ring)
  | n + 1 => by
    have ih := pw_sub h1 x hx n
    have g := pw_ge1 K O h1 x hx n
    have p0 : O.le K.zero (pwR K (K.add K.one x) n) := O.le_trans _ _ _ h1 g
    -- (1+x)P − 1 = (P − 1)(1+x) + x ≤ n x P (1+x) + x P (1+x)
    have t1 := O.mul_le_mul_right _ _ _ ih (HeatGoodL.add_nn K O _ _ h1 hx)
    have t2 : O.le x (K.mul x (K.mul (pwR K (K.add K.one x) n) (K.add K.one x))) := by
      apply DiagCIg.le_of_sub K O
      refine BDom.nn_of_eq K O _ _ ?_ (O.mul_nonneg _ _ hx (HeatGoodL.add_nn K O _ _ (BDom.subNN K O _ _ g)
        (O.mul_nonneg _ _ p0 hx)))
      generalize pwR K (K.add K.one x) n = p; lib_ring
    have s := O.add_le_add _ _ _ _ t1 t2
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · show K.add (K.mul (pwR K (K.add K.one x) n) (K.add K.one x)) (K.neg K.one) = _
      generalize pwR K (K.add K.one x) n = p; lib_ring
    · show _ = K.mul (K.mul (K.add K.one (cN K n)) x) (K.mul (pwR K (K.add K.one x) n) (K.add K.one x))
      generalize pwR K (K.add K.one x) n = p; generalize cN K n = m; lib_ring

/-- **1 − Tr(y, n, k) ≤ n·x·(1 + x)ⁿ** -/
theorem trD_up (h1 : O.le K.zero K.one) (y : R) (hx : O.le K.zero (K.add K.one (K.neg y))) (n k : Nat) :
    O.le (K.add K.one (K.neg (BonfK.Tr K y n k)))
      (K.mul (K.mul (cN K n) (K.add K.one (K.neg y))) (pwR K (K.add K.one (K.add K.one (K.neg y))) n)) :=
  O.le_trans _ _ _ (trD K O h1 y hx n k).2 (pw_sub K O h1 _ hx n)

end BTail1

#print axioms BTail1.pw_ge1
#print axioms BTail1.step_bounds
#print axioms BTail1.trD
#print axioms BTail1.pw_sub
#print axioms BTail1.trD_up
