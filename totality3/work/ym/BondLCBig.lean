/-
  ym/BondLCBig — T45, G54: (A) holds trivially once n is large compared with the length:
  if 2·len(X) ≤ n + 3 then c_{n+2} = 0, so (n+2)² c_n c_{n+2} ≤ (n+1)(n+3) c_{n+1}².
-/
import ym.A2

namespace BondLCBig

open YMChain SU2Char MigdalCone

variable {R : Type} (K : DetChain.CRing R)

theorem dot_zero_of : ∀ (a : List R) (m : Nat) (f : Nat → R),
    (∀ j, m ≤ j → j < m + a.length → f j = K.zero) → dot K m a f = K.zero
  | [], _, _, _ => rfl
  | c :: a, m, f, h => by
    show K.add (K.mul c (f m)) (dot K (m + 1) a f) = K.zero
    have h0 : f m = K.zero := h m (Nat.le_refl m) (by
      show m < m + (a.length + 1)
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) m))
    have h1 : dot K (m + 1) a f = K.zero := dot_zero_of a (m + 1) f (fun j hj hj2 =>
      h j (Nat.le_trans (Nat.le_succ m) hj) (by
        have e : m + 1 + a.length = m + (a.length + 1) := by lib_nat
        show j < m + (a.length + 1)
        rw [← e]; exact hj2))
    rw [h0, h1]; lib_ring

theorem sum_lt (j k A B t : Nat) (hj : j < A) (hk : k < B) (h : A + B ≤ t + 1) : j + k < t := by
  have g := Nat.add_le_add (Nat.succ_le_of_lt hj) (Nat.succ_le_of_lt hk)
  have e : j + 1 + (k + 1) = (j + k + 1) + 1 := by lib_nat
  rw [e] at g
  exact Nat.le_of_succ_le_succ (Nat.le_trans g h)

theorem cgc_big (a b : List R) (t : Nat) (h : a.length + b.length ≤ t + 1) : cgc K a b t = K.zero := by
  unfold cgc
  apply dot_zero_of K a 0
  intro j _ hj
  apply dot_zero_of K b 0
  intro k _ hk
  have hj' : j < a.length := by rw [Nat.zero_add] at hj; exact hj
  have hk' : k < b.length := by rw [Nat.zero_add] at hk; exact hk
  rw [Fusion.cg_top j k t (sum_lt j k _ _ t hj' hk' h)]
  rfl

theorem bond_lc_big (O : ORing K) (h1 : O.le K.zero K.one) (X : List R) (n : Nat)
    (h : X.length + X.length ≤ n + 2 + 1) :
    O.le (K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))
      (K.mul (LibRing.castN K ((n + 1) * (n + 3))) (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1)))) := by
  rw [cgc_big K X X (n + 2) h]
  have z : K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) K.zero) = K.zero := by lib_ring
  rw [z]
  exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (A2.sq_nn K O _)

end BondLCBig

#print axioms BondLCBig.dot_zero_of
#print axioms BondLCBig.sum_lt
#print axioms BondLCBig.cgc_big
#print axioms BondLCBig.bond_lc_big
