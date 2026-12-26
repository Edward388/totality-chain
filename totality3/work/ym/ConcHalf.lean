/-
  ym/ConcHalf — T45, MK-start: for a product of a v-good list, halving at one level gives halving at every later level.
  ym/RowLow.row_half asks that the list halves at every step beyond a level S.  By ym/AAll.a_all the product of a v-good list is
  log-concave after division by n + 1, so its ratios do not increase, and the condition reduces to a single inequality at S.
    lc_plain    (n+2)^2 c_n c_{n+2} ≤ (n+1)(n+3) c_{n+1}^2 gives c_n c_{n+2} ≤ c_{n+1}^2
    half_from   c ≥ 0, nonzero below its length and zero after it, log-concave, 2 c_{S+1} ≤ c_S: 2 c_{j+1} ≤ c_j for every j ≥ S
    prod_half   **the product X X of a v-good list X halves at every step beyond S as soon as it does at S**
    prod_tail   then its part above S is at most 2 (X X)_S
  Lean 4 core only, no axioms.
-/
import ym.AAll
import ym.WilsonHalf
import ym.CBLib

namespace ConcHalf

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem lc_plain (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) (a b c : R)
    (h : O.le (K.mul (cN K ((n + 2) * (n + 2))) (K.mul a c)) (K.mul (cN K ((n + 1) * (n + 3))) (K.mul b b))) :
    O.le (K.mul a c) (K.mul b b) := by
  have nat : (n + 2) * (n + 2) = (n + 1) * (n + 3) + 1 := by lib_nat
  have p : YMChain.Pos K O (cN K ((n + 2) * (n + 2))) := SU2CharExp.pos_of_ge_one K O h1 h10 _ (by
    rw [nat]; exact Nat.succ_le_succ (Nat.zero_le _))
  have s := CBLib.sq_nn K O b
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ p
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ h) s) (TripleE.le_of_eq' K O _ _ ?_)
  rw [nat, cN_add, SU2CharExp.cN_one]
  generalize cN K ((n + 1) * (n + 3)) = m
  lib_ring

theorem le_ex (S j : Nat) (h : S ≤ j) : ∃ i, j = S + i := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => exact ih.elim (fun i hi => ⟨i + 1, congrArg Nat.succ hi⟩)

theorem half_from (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c : Nat → R) (L S : Nat) (nn : ∀ j, O.le K.zero (c j))
    (ne : ∀ j, j < L → c j ≠ K.zero) (out : ∀ j, L ≤ j → c j = K.zero)
    (lc : ∀ n, O.le (K.mul (cN K ((n + 2) * (n + 2))) (K.mul (c n) (c (n + 2)))) (K.mul (cN K ((n + 1) * (n + 3))) (K.mul (c (n + 1)) (c (n + 1)))))
    (hS : O.le (K.mul (cN K 2) (c (S + 1))) (c S)) : ∀ i, O.le (K.mul (cN K 2) (c (S + i + 1))) (c (S + i))
  | 0 => hS
  | i + 1 => by
    have ih := half_from h1 h10 c L S nn ne out lc hS i
    show O.le (K.mul (cN K 2) (c (S + i + 2))) (c (S + i + 1))
    cases Nat.lt_or_ge (S + i + 1) L with
    | inl h =>
      have p : YMChain.Pos K O (c (S + i + 1)) := ⟨nn _, ne _ h⟩
      have l := lc_plain K O h1 h10 (S + i) _ _ _ (lc (S + i))
      have m := O.mul_nonneg _ _ (nn (S + i + 2)) (UVRec.to_sub K O _ _ ih)
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O _ _ p
      refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ l) m) (TripleE.le_of_eq' K O _ _ ?_)
      generalize c (S + i + 2) = x2
      generalize c (S + i + 1) = x1
      generalize c (S + i) = x0
      generalize cN K 2 = t
      lib_ring
    | inr h =>
      rw [out (S + i + 2) (Nat.le_succ_of_le h), DetChain.mul_zero]
      exact nn _

/-- **one ratio controls all later ones** -/
theorem prod_half (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hX : L1Full.Good K O X)
    (M : Nat) (lX : X.length = M + 2) (S : Nat)
    (hS : O.le (K.mul (cN K 2) (cgc K X X (S + 1))) (cgc K X X S)) (j : Nat) (hj : S ≤ j) :
    O.le (K.mul (cN K 2) (cgc K X X (j + 1))) (cgc K X X j) := by
  have g := L1Full.Good_prod K O X hX M lX F
  have e := L1Full.co_prodL K X M lX
  obtain ⟨i, hi⟩ := le_ex S j hj
  subst hi
  exact half_from K O h1 h10 (fun n => cgc K X X n) (L1Full.prodL K X M).length S
    (fun n => by have := g.1 n; rw [e] at this; exact this)
    (fun n hn => by have := g.2.1 n hn; rw [e] at this; exact this)
    (fun n hn => by have := HeatLR.co_out K _ n hn; rw [e] at this; exact this)
    (fun n => AAll.a_all K O X hX n) hS i

/-- **the part of the product above S** -/
theorem prod_tail (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hX : L1Full.Good K O X)
    (M : Nat) (lX : X.length = M + 2) (S d : Nat)
    (hS : O.le (K.mul (cN K 2) (cgc K X X (S + 1))) (cgc K X X S)) :
    O.le (QBinom.sumN K (fun i => cgc K X X (S + i)) d) (K.mul (cN K 2) (cgc K X X S)) := by
  have g := L1Full.Good_prod K O X hX M lX F
  have n := g.1 (S + d)
  rw [L1Full.co_prodL K X M lX] at n
  have a := WilsonHalf.halve_sum K O (fun n => cgc K X X n) S (fun j hj => prod_half K O F h1 h10 X hX M lX S hS j hj) d
  have b := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) n
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ a) b) ?_
  show _ = K.add (K.add (K.mul (cN K 2) (cgc K X X S)) (K.neg (K.add (QBinom.sumN K (fun i => cgc K X X (S + i)) d)
    (K.mul (cN K 2) (cgc K X X (S + d)))))) (K.mul (cN K 2) (cgc K X X (S + d)))
  generalize QBinom.sumN K (fun i => cgc K X X (S + i)) d = p
  generalize cgc K X X (S + d) = q
  generalize cgc K X X S = r
  generalize cN K 2 = c
  lib_ring

end ConcHalf

#print axioms ConcHalf.lc_plain
#print axioms ConcHalf.half_from
#print axioms ConcHalf.prod_half
#print axioms ConcHalf.prod_tail
