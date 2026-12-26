/-
  ym/WilsonStrict — T45, MK-start: consecutive Wilson coefficients decrease by a factor below one that does not depend on the index.
  A reference of heat type lies above the Wilson list below a level S as soon as A_{m+1} ≤ θ A_m with one θ < 1 for all m < S,
  A_m = c_m/(m+1).  For small m the bound t/(m+2) is above one, so the decrease comes from the recurrence and the Turan inequality:
    tail_nat    4 Y^(N+1) ≤ N! (N+1)! for N = 8Y + j
    trunc_small the last term of the truncated sum is negligible: 4t (A_{m+2}(N+1) − A_{m+2}(N)) ≤ A_{m+1}(N+1)
    half_gap    2t A_{m+1} ≤ 2t A_{m+2} + (m+3) A_{m+1}
    strict      (4t+1) A_{m+1} ≤ 4t A_m
    strict_T    **(4T+1) A_{m+1} ≤ 4T A_m for every m**, t ≤ T, every truncation from 8Y + 1 on, t² ≤ Y
  Lean 4 core only, no axioms.
-/
import ym.WilsonFar
import ym.WilsonGoodAll

namespace WilsonStrict

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp WilsonTuranF

theorem fact_mul (a : Nat) : ∀ b, fact a * fact b ≤ fact (a + b)
  | 0 => Nat.le_of_eq (Nat.mul_one _)
  | b + 1 => by
    show fact a * (fact b * (b + 1)) ≤ fact (a + b) * (a + b + 1)
    rw [show fact a * (fact b * (b + 1)) = fact a * fact b * (b + 1) by
      generalize fact a = u
      generalize fact b = v
      lib_nat]
    exact Nat.mul_le_mul (fact_mul a b) (Nat.succ_le_succ (Nat.le_add_left b a))

theorem pw_exp (b m n : Nat) (hb : 1 ≤ b) : b ^ m ≤ b ^ (m + n) := by
  rw [WilsonGoodAll.pw_add b m n]
  have h : 1 ^ n ≤ b ^ n := WilsonGoodAll.pw_base 1 b hb n
  have o : ∀ k, 1 ^ k = 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => show 1 ^ k * 1 = 1; rw [ih]
  rw [o n] at h
  have w := Nat.mul_le_mul (Nat.le_refl (b ^ m)) h
  rw [Nat.mul_one] at w
  exact w

theorem tail_nat (Y j : Nat) (hY : 1 ≤ Y) : 4 * Y ^ (8 * Y + j + 1) ≤ fact (8 * Y + j) * fact (8 * Y + j + 1) := by
  have b1 : 1 ≤ 4 * Y := Nat.mul_le_mul (show 1 ≤ 4 by decide) hY
  have g := fun i => Nat.le_trans (WilsonGoodAll.pw_base (4 * Y) (4 * Y + 1) (Nat.le_succ _) i) (WilsonGoodAll.fact_ge (4 * Y) i)
  have g1 := g (4 * Y + j)
  have g2 := g (4 * Y + j + 1)
  rw [show 4 * Y + (4 * Y + j) = 8 * Y + j by lib_nat] at g1
  rw [show 4 * Y + (4 * Y + j + 1) = 8 * Y + j + 1 by lib_nat] at g2
  refine Nat.le_trans ?_ (Nat.mul_le_mul g1 g2)
  rw [← WilsonGoodAll.pw_add]
  have e : 4 * Y + j + (4 * Y + j + 1) = 8 * Y + j + 1 + j := by lib_nat
  rw [e]
  refine Nat.le_trans ?_ (pw_exp (4 * Y) (8 * Y + j + 1) j b1)
  have y4 : Y ≤ 4 * Y := by
    have a := Nat.mul_le_mul (show 1 ≤ 4 by decide) (Nat.le_refl Y)
    rw [Nat.one_mul] at a
    exact a
  have p := Nat.mul_le_mul (WilsonGoodAll.pw_base Y (4 * Y) y4 (8 * Y + j)) (Nat.le_refl (4 * Y))
  show 4 * (Y ^ (8 * Y + j) * Y) ≤ (4 * Y) ^ (8 * Y + j) * (4 * Y)
  rw [show 4 * (Y ^ (8 * Y + j) * Y) = Y ^ (8 * Y + j) * (4 * Y) by
    generalize Y ^ (8 * Y + j) = u
    lib_nat]
  exact p

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem cN_pw (Y : Nat) : ∀ n, cN K (Y ^ n) = pwR K (cN K Y) n
  | 0 => cN_one K
  | n + 1 => by
    show cN K (Y ^ n * Y) = K.mul (pwR K (cN K Y) n) (cN K Y)
    rw [SU2CharExp.cN_mul, cN_pw Y n]

/-- the sum is at least its first term -/
theorem A_first (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m : Nat) : ∀ N,
    O.le (K.mul (pwR K t m) (α K O F m 0)) (A K O F t m (N + 1))
  | 0 => by
    refine TripleE.le_of_eq' K O _ _ ?_
    unfold A
    rw [ev_pL]
    show _ = K.mul (pwR K t m) (K.add K.zero (K.mul (α K O F m 0) K.one))
    lib_ring
  | N + 1 => O.le_trans _ _ _ (A_first h1 h10 t ht0 m N) (WilsonLow.A_up K O F h1 h10 t ht0 m (N + 1))

/-- **the last term of the truncated sum is negligible** -/
theorem trunc_small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (Y j m : Nat) (hY : 1 ≤ Y)
    (hy : O.le (K.mul t t) (cN K Y)) :
    O.le (K.mul (K.mul (cN K 4) t) (A K O F t (m + 2) (8 * Y + j + 1)))
      (K.add (K.mul (K.mul (cN K 4) t) (A K O F t (m + 2) (8 * Y + j))) (A K O F t (m + 1) (8 * Y + j + 1))) := by
  have f := A_first K O F h1 h10 t ht0 (m + 1) (8 * Y + j)
  have y0 := O.mul_nonneg _ _ ht0 ht0
  have pm := SU2Strong4D.pw_mono K O h1 (K.mul t t) (cN K Y) y0 hy (8 * Y + j + 1)
  have D1 := fpos K O h1 h10 (8 * Y + j) (m + 2 + (8 * Y + j) + 1)
  have D0 := fpos K O h1 h10 0 (m + 1 + 0 + 1)
  have i1 := WilsonLow.alpha_nn K O F h1 h10 (m + 2) (8 * Y + j)
  have i0 := WilsonLow.alpha_nn K O F h1 h10 (m + 1) 0
  have n1 : 4 * Y ^ (8 * Y + j + 1) * (fact 0 * fact (m + 1 + 0 + 1)) ≤ fact (8 * Y + j) * fact (m + 2 + (8 * Y + j) + 1) := by
    have a := Nat.mul_le_mul (tail_nat Y j hY) (Nat.le_refl (fact (m + 2)))
    have b := Nat.mul_le_mul (Nat.le_refl (fact (8 * Y + j))) (fact_mul (m + 2) (8 * Y + j + 1))
    have z : fact 0 * fact (m + 1 + 0 + 1) = fact (m + 2) := Nat.one_mul _
    rw [z]
    refine Nat.le_trans a (Nat.le_trans (Nat.le_of_eq ?_) b)
    generalize fact (8 * Y + j) = u
    generalize fact (8 * Y + j + 1) = v
    generalize fact (m + 2) = w
    lib_nat
  have n2 := cN_mono K O h1 _ _ n1
  rw [SU2CharExp.cN_mul K (4 * Y ^ (8 * Y + j + 1)), SU2CharExp.cN_mul K 4, cN_pw] at n2
  have e1 := F.mul_inv _ D1.2
  have e0 := F.mul_inv _ D0.2
  have tp := AreaLower.pw_nn K O t ht0 h1 (m + 1)
  have w1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ tp (O.mul_nonneg _ _ i1 i0)) (UVRec.to_sub K O _ _ n2)
  have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) tp) i1) (UVRec.to_sub K O _ _ pm)
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ w1 w2) (UVRec.to_sub K O _ _ f)) ?_
  have ex : A K O F t (m + 2) (8 * Y + j + 1)
      = K.add (A K O F t (m + 2) (8 * Y + j)) (K.mul (K.mul (pwR K t (m + 1)) t) (K.mul (α K O F (m + 2) (8 * Y + j)) (pwR K (K.mul t t) (8 * Y + j)))) := by
    unfold A
    rw [ev_pL, ev_pL]
    show K.mul (K.mul (pwR K t (m + 1)) t) (K.add (sumN K (fun k => K.mul (α K O F (m + 2) k) (pwR K (K.mul t t) k)) (8 * Y + j))
        (K.mul (α K O F (m + 2) (8 * Y + j)) (pwR K (K.mul t t) (8 * Y + j))))
      = K.add (K.mul (K.mul (pwR K t (m + 1)) t) (sumN K (fun k => K.mul (α K O F (m + 2) k) (pwR K (K.mul t t) k)) (8 * Y + j))) _
    generalize sumN K (fun k => K.mul (α K O F (m + 2) k) (pwR K (K.mul t t) k)) (8 * Y + j) = s
    lib_ring
  rw [ex]
  show _ = K.add (K.add (K.mul (K.mul (pwR K t (m + 1)) (K.mul (α K O F (m + 2) (8 * Y + j)) (α K O F (m + 1) 0))) _)
    (K.mul _ (K.add (K.mul (pwR K (cN K Y) (8 * Y + j)) (cN K Y)) (K.neg (K.mul (pwR K (K.mul t t) (8 * Y + j)) (K.mul t t)))))) _
  have e1' : K.mul (cN K (fact (8 * Y + j) * fact (m + 2 + (8 * Y + j) + 1))) (α K O F (m + 2) (8 * Y + j)) = K.one := e1
  have e0' : K.mul (cN K (fact 0 * fact (m + 1 + 0 + 1))) (α K O F (m + 1) 0) = K.one := e0
  have pY : pwR K (cN K Y) (8 * Y + j + 1) = K.mul (pwR K (cN K Y) (8 * Y + j)) (cN K Y) := rfl
  rw [pY]
  generalize cN K (fact (8 * Y + j) * fact (m + 2 + (8 * Y + j) + 1)) = d1 at e1' ⊢
  generalize cN K (fact 0 * fact (m + 1 + 0 + 1)) = d0 at e0' ⊢
  generalize α K O F (m + 2) (8 * Y + j) = a1 at e1' ⊢
  generalize α K O F (m + 1) 0 = a0 at e0' ⊢
  generalize A K O F t (m + 2) (8 * Y + j) = u
  generalize A K O F t (m + 1) (8 * Y + j + 1) = v
  generalize pwR K t (m + 1) = p
  generalize pwR K (K.mul t t) (8 * Y + j) = q
  generalize K.mul (pwR K (cN K Y) (8 * Y + j)) (cN K Y) = r
  generalize cN K 4 = c
  have s : K.mul (K.mul p (K.mul a1 a0)) (K.add d1 (K.neg (K.mul (K.mul c r) d0)))
      = K.add (K.mul (K.mul p a0) (K.mul d1 a1)) (K.neg (K.mul (K.mul (K.mul p a1) (K.mul c r)) (K.mul d0 a0))) := by lib_ring
  rw [s, e1', e0']
  lib_ring

/-- **from the recurrence and the Turan inequality** -/
theorem half_gap (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (m N : Nat)
    (ht : O.le (K.add t t) (cN K (N + 2))) :
    O.le (K.mul (K.mul (cN K 2) t) (A K O F t (m + 1) (N + 1)))
      (K.add (K.mul (K.mul (cN K 2) t) (A K O F t (m + 2) (N + 1))) (K.mul (cN K (m + 3)) (A K O F t (m + 1) (N + 1)))) := by
  have hrec := WilsonLow.A_rec K O F h1 h10 t (m + 1) N
  have tu := A_turan K O F h1 h10 t ht0 (m + 1) (N + 1)
  have up := WilsonLow.A_up K O F h1 h10 t ht0 (m + 3) N
  have an := WilsonANonT.A_anti_big K O F h1 h10 t ht0 (m + 1) N ht
  have n1 := WilsonFar.A_nn K O F h1 h10 t ht0 (m + 1) (N + 1)
  have n2 := WilsonFar.A_nn K O F h1 h10 t ht0 (m + 2) (N + 1)
  have ne1 : A K O F t (m + 1) (N + 1) ≠ K.zero := fun h => by
    have c := WilsonGood.c_ne K O F h1 h10 t ht0 htne (m + 1) N
    rw [cS_eq K O F h1 h10 t (m + 1) (N + 1), h, DetChain.mul_zero] at c
    exact c rfl
  have p : YMChain.Pos K O (K.add (A K O F t (m + 1) (N + 1)) (A K O F t (m + 2) (N + 1))) :=
    ⟨UVRec.nn_add K O _ _ n1 n2, fun h => ne1 (O.le_antisymm _ _ (by
      have g : O.le (A K O F t (m + 1) (N + 1)) (K.add (A K O F t (m + 1) (N + 1)) (A K O F t (m + 2) (N + 1))) :=
        UVRec.of_cert K O _ _ _ n2 (by lib_ring)
      rw [h] at g
      exact g) n1)⟩
  have w1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) ht0) (UVRec.to_sub K O _ _ tu)
  have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) ht0) n1) (UVRec.to_sub K O _ _ up)
  have w3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (m + 3)) n1) (UVRec.to_sub K O _ _ an)
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ p
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ w1 w2) w3) (TripleE.le_of_eq' K O _ _ ?_)
  have c2 : cN K 2 = K.add K.one K.one := by
    show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
    lib_ring
  show K.add (K.add (K.mul (K.mul (cN K 2) t) (K.add (K.mul (A K O F t (m + 2) (N + 1)) (A K O F t (m + 2) (N + 1)))
      (K.neg (K.mul (A K O F t (m + 1) (N + 1)) (A K O F t (m + 3) (N + 1))))))
    (K.mul (K.mul (K.mul (cN K 2) t) (A K O F t (m + 1) (N + 1))) (K.add (A K O F t (m + 3) (N + 1)) (K.neg (A K O F t (m + 3) N)))))
    (K.mul (K.mul (cN K (m + 3)) (A K O F t (m + 1) (N + 1))) (K.add (A K O F t (m + 1) (N + 1)) (K.neg (A K O F t (m + 2) (N + 1))))) = _
  rw [c2]
  generalize A K O F t (m + 3) (N + 1) = a3
  generalize A K O F t (m + 3) N = b3 at hrec ⊢
  generalize A K O F t (m + 2) (N + 1) = a2 at hrec ⊢
  generalize A K O F t (m + 1) (N + 1) = a1 at hrec ⊢
  generalize cN K (m + 3) = c at hrec ⊢
  have r : K.mul t b3 = K.add (K.mul t a1) (K.neg (K.mul c a2)) := by rw [hrec]; lib_ring
  have s : K.add (K.add (K.mul (K.mul (K.add K.one K.one) t) (K.add (K.mul a2 a2) (K.neg (K.mul a1 a3))))
      (K.mul (K.mul (K.mul (K.add K.one K.one) t) a1) (K.add a3 (K.neg b3)))) (K.mul (K.mul c a1) (K.add a1 (K.neg a2)))
      = K.add (K.add (K.mul (K.mul (K.add K.one K.one) t) (K.mul a2 a2)) (K.neg (K.mul (K.mul (K.add K.one K.one) a1) (K.mul t b3))))
        (K.mul (K.mul c a1) (K.add a1 (K.neg a2))) := by lib_ring
  rw [s, r]
  lib_ring

/-- **(4t+1) A_{m+1} ≤ 4t A_m** -/
theorem strict (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (Y j m : Nat)
    (hY : 1 ≤ Y) (hy : O.le (K.mul t t) (cN K Y)) (ht : O.le (K.add t t) (cN K (8 * Y + j + 2))) :
    O.le (K.mul (K.add (K.mul (cN K 4) t) K.one) (A K O F t (m + 1) (8 * Y + j + 1)))
      (K.mul (K.mul (cN K 4) t) (A K O F t m (8 * Y + j + 1))) := by
  have hrec := WilsonLow.A_rec K O F h1 h10 t m (8 * Y + j)
  have hg := half_gap K O F h1 h10 t ht0 htne m (8 * Y + j) ht
  have ts := trunc_small K O F h1 h10 t ht0 Y j m hY hy
  have n1 := WilsonFar.A_nn K O F h1 h10 t ht0 (m + 1) (8 * Y + j + 1)
  have w1 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (UVRec.to_sub K O _ _ hg)
  have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (B2Box.cN_nn K O h1 m)) n1
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ w1 (UVRec.to_sub K O _ _ ts)) w2) ?_
  have c2 : cN K 2 = K.add K.one K.one := by
    show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
    lib_ring
  have c4 : cN K 4 = K.add (K.add K.one K.one) (K.add K.one K.one) := by
    show K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))) = _
    lib_ring
  have m2 : cN K (m + 2) = K.add K.one (K.add K.one (cN K m)) := rfl
  have m3 : cN K (m + 3) = K.add K.one (K.add K.one (K.add K.one (cN K m))) := rfl
  rw [m3, c2, c4]
  rw [m2] at hrec
  generalize A K O F t (m + 2) (8 * Y + j + 1) = a2
  generalize A K O F t (m + 2) (8 * Y + j) = b2 at hrec ⊢
  generalize A K O F t (m + 1) (8 * Y + j + 1) = a1 at hrec ⊢
  generalize A K O F t m (8 * Y + j + 1) = a0 at hrec ⊢
  generalize cN K m = c at hrec ⊢
  have s : K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) t) a0
      = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul t a0) := by lib_ring
  rw [s, hrec]
  lib_ring

/-- **one factor below one for all indices** -/
theorem strict_T (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (T Y j m : Nat)
    (htT : O.le t (cN K T)) (hY : 1 ≤ Y) (hy : O.le (K.mul t t) (cN K Y)) (ht : O.le (K.add t t) (cN K (8 * Y + j + 2))) :
    O.le (K.mul (K.add (K.mul (cN K 4) (cN K T)) K.one) (A K O F t (m + 1) (8 * Y + j + 1)))
      (K.mul (K.mul (cN K 4) (cN K T)) (A K O F t m (8 * Y + j + 1))) := by
  have s := strict K O F h1 h10 t ht0 htne Y j m hY hy ht
  have n1 := WilsonFar.A_nn K O F h1 h10 t ht0 (m + 1) (8 * Y + j + 1)
  have w1 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 T) (UVRec.to_sub K O _ _ s)
  have w2 := O.mul_nonneg _ _ n1 (UVRec.to_sub K O _ _ htT)
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O t _ ⟨ht0, htne⟩
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ w1 w2) (TripleE.le_of_eq' K O _ _ ?_)
  generalize A K O F t (m + 1) (8 * Y + j + 1) = a1
  generalize A K O F t m (8 * Y + j + 1) = a0
  generalize cN K T = c
  generalize cN K 4 = d
  lib_ring

end WilsonStrict

#print axioms WilsonStrict.tail_nat
#print axioms WilsonStrict.trunc_small
#print axioms WilsonStrict.half_gap
#print axioms WilsonStrict.strict
#print axioms WilsonStrict.strict_T
