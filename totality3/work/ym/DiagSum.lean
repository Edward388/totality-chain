/-
  ym/DiagSum — T45, G78m 6f-A′-2f: the diagonal sum of the box step and its one sign change (20Q ≤ 19).
  For n = 2p (p = q + 1) and s = 2(2p + j + 1) (all p + 1 diagonals present, j ≥ 1), the box-step sum is
      DS q j = Td(A, B; 2p + j) + Σ_{e<p} Td(2A, B; 2e + j),     A = (2p+2)Q^{4p+3}, B = 2(2p+1)
  (diagonal c = p − e at y = s − 4c; this is au·A(s) − 2b·B(s) of OPEN_LEMMAS 6f-A′-2f).  With the common ratio
  F(s)/F(s − 2) of DiagStep (cross0 on c = 0, crossC on c ≥ 1) summed over the diagonals,
    sum_cross   a·g e ≤ b·f e for e < n ⇒ a·Σg ≤ b·Σf
    ds_cross    FF N · DS q (i+2) ≤ FF(N+1) · DS q (i+1),   N = 2(q+1) + (i+1)
    ds_step     DS q (i+1) ≤ 0 ⇒ DS q (i+2) ≤ 0               (0 < Q, 20Q ≤ 19)
    ds_stay     DS q (i+1) ≤ 0 ⇒ DS q (i+1+m) ≤ 0 for every m
  Lean 4 core only, no axioms.
-/
import ym.DiagStep

namespace DiagSum

open YMChain LinkIntegral SU2Char DiagStep

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Ap (Q : R) (p : Nat) : R := K.mul (cN K (2 * p + 2)) (pwR K Q (4 * p + 3))

def DS (Q : R) (q j : Nat) : R :=
  K.add (Td K Q (Ap K Q (q + 1)) (Bp K (q + 1)) (2 * (q + 1) + j))
    (QBinom.sumN K (fun e => Td K Q (Mp K Q (q + 1)) (Bp K (q + 1)) (2 * e + j)) (q + 1))

theorem sum_cross (a b : R) (f g : Nat → R) :
    ∀ n, (∀ e, e < n → O.le (K.mul a (g e)) (K.mul b (f e))) →
      O.le (K.mul a (QBinom.sumN K g n)) (K.mul b (QBinom.sumN K f n))
  | 0, _ => N0Close.le_eq K O _ _ (by show K.mul a K.zero = K.mul b K.zero; lib_ring)
  | n + 1, h => by
    have ih := sum_cross a b f g n (fun e he => h e (Nat.le.step he))
    have t := O.add_le_add _ _ _ _ ih (h n (Nat.le_refl (n + 1)))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
    · show K.mul a (K.add (QBinom.sumN K g n) (g n)) = K.add (K.mul a (QBinom.sumN K g n)) (K.mul a (g n))
      generalize QBinom.sumN K g n = x; generalize g n = y; lib_ring
    · show K.add (K.mul b (QBinom.sumN K f n)) (K.mul b (f n)) = K.mul b (K.add (QBinom.sumN K f n) (f n))
      generalize QBinom.sumN K f n = x; generalize f n = y; lib_ring

theorem ds_cross (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q i : Nat) :
    O.le (K.mul (FF K Q (2 * (q + 1) + (i + 1))) (DS K Q q (i + 2)))
      (K.mul (FF K Q (2 * (q + 1) + (i + 1) + 1)) (DS K Q q (i + 1))) := by
  have Anns : O.le K.zero (Ap K Q (q + 1)) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)
  have top := cross0 K O h1 Q (Ap K Q (q + 1)) (Bp K (q + 1)) hQ0 hQ1 Anns (2 * (q + 1) + (i + 1))
  have sm := sum_cross K O (FF K Q (2 * (q + 1) + (i + 1))) (FF K Q (2 * (q + 1) + (i + 1) + 1))
    (fun e => Td K Q (Mp K Q (q + 1)) (Bp K (q + 1)) (2 * e + (i + 1)))
    (fun e => Td K Q (Mp K Q (q + 1)) (Bp K (q + 1)) (2 * e + (i + 2))) (q + 1) (by
      intro e he
      obtain ⟨c, hc⟩ := Nat.le.dest (Nat.le_of_lt_succ he)
      subst hc
      have x := crossC K O h1 h10 Q hQ0 hQ1 h19 c (2 * e + i) e (2 * (e + c + 1) + (i + 1)) (by lib_nat)
      rw [show c + 1 + e = e + c + 1 by lib_nat] at x
      exact x)
  have t := O.add_le_add _ _ _ _ top sm
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
  · show K.mul (FF K Q (2 * (q + 1) + (i + 1)))
        (K.add (Td K Q (Ap K Q (q + 1)) (Bp K (q + 1)) (2 * (q + 1) + (i + 1) + 1))
          (QBinom.sumN K (fun e => Td K Q (Mp K Q (q + 1)) (Bp K (q + 1)) (2 * e + (i + 2))) (q + 1)))
      = K.add (K.mul (FF K Q (2 * (q + 1) + (i + 1))) (Td K Q (Ap K Q (q + 1)) (Bp K (q + 1)) (2 * (q + 1) + (i + 1) + 1)))
          (K.mul (FF K Q (2 * (q + 1) + (i + 1)))
            (QBinom.sumN K (fun e => Td K Q (Mp K Q (q + 1)) (Bp K (q + 1)) (2 * e + (i + 2))) (q + 1)))
    generalize FF K Q (2 * (q + 1) + (i + 1)) = a
    generalize Td K Q (Ap K Q (q + 1)) (Bp K (q + 1)) (2 * (q + 1) + (i + 1) + 1) = x
    generalize QBinom.sumN K (fun e => Td K Q (Mp K Q (q + 1)) (Bp K (q + 1)) (2 * e + (i + 2))) (q + 1) = y
    lib_ring
  · show K.add (K.mul (FF K Q (2 * (q + 1) + (i + 1) + 1)) (Td K Q (Ap K Q (q + 1)) (Bp K (q + 1)) (2 * (q + 1) + (i + 1))))
          (K.mul (FF K Q (2 * (q + 1) + (i + 1) + 1))
            (QBinom.sumN K (fun e => Td K Q (Mp K Q (q + 1)) (Bp K (q + 1)) (2 * e + (i + 1))) (q + 1)))
      = K.mul (FF K Q (2 * (q + 1) + (i + 1) + 1))
        (K.add (Td K Q (Ap K Q (q + 1)) (Bp K (q + 1)) (2 * (q + 1) + (i + 1)))
          (QBinom.sumN K (fun e => Td K Q (Mp K Q (q + 1)) (Bp K (q + 1)) (2 * e + (i + 1))) (q + 1)))
    generalize FF K Q (2 * (q + 1) + (i + 1) + 1) = a
    generalize Td K Q (Ap K Q (q + 1)) (Bp K (q + 1)) (2 * (q + 1) + (i + 1)) = x
    generalize QBinom.sumN K (fun e => Td K Q (Mp K Q (q + 1)) (Bp K (q + 1)) (2 * e + (i + 1))) (q + 1) = y
    lib_ring

theorem ff_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (k : Nat) : FF K Q (k + 1) ≠ K.zero := by
  have c1 := N0CellD.one_le_cN K O h1 (2 * (k + 1)) (by lib_nat_le)
  intro e
  exact HeatGood.pw_ne K O h1 Q hQ0 hQne h10 (2 * (k + 1) * (k + 1))
    (O.pos_mul_eq_zero _ _ (O.le_trans _ _ _ h1 c1) (N0CellD.ne_of_one_le K O h1 h10 _ c1) e)

theorem ds_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q i : Nat)
    (h : O.le (DS K Q q (i + 1)) K.zero) : O.le (DS K Q q (i + 2)) K.zero := by
  have x := ds_cross K O h1 h10 Q hQ0 hQ1 h19 q i
  have f1 := ff_nn K O h1 Q hQ0 (2 * (q + 1) + (i + 1) + 1)
  have y := N0CellC.mul_le_l K O _ _ _ f1 h
  have hne := ff_ne K O h1 h10 Q hQ0 hQne (2 * (q + 1) + i)
  apply O.pos_cancel _ _ (FF K Q (2 * (q + 1) + (i + 1))) (ff_nn K O h1 Q hQ0 _) hne
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ x (O.le_trans _ _ _ y
    (N0Close.le_eq K O _ _ ?_)))
  · generalize FF K Q (2 * (q + 1) + (i + 1)) = a; generalize DS K Q q (i + 2) = d; lib_ring
  · generalize FF K Q (2 * (q + 1) + (i + 1)) = a; generalize FF K Q (2 * (q + 1) + (i + 1) + 1) = b; lib_ring

theorem ds_stay (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q i : Nat)
    (h : O.le (DS K Q q (i + 1)) K.zero) : ∀ m, O.le (DS K Q q (i + 1 + m)) K.zero
  | 0 => h
  | m + 1 => by
    rw [show i + 1 + (m + 1) = i + m + 2 by lib_nat]
    exact ds_step K O h1 h10 Q hQ0 hQne hQ1 h19 q (i + m) (by
      rw [show i + m + 1 = i + 1 + m by lib_nat]; exact ds_stay h1 h10 Q hQ0 hQne hQ1 h19 q i h m)

end DiagSum

#print axioms DiagSum.sum_cross
#print axioms DiagSum.ds_cross
#print axioms DiagSum.ff_ne
#print axioms DiagSum.ds_step
#print axioms DiagSum.ds_stay
