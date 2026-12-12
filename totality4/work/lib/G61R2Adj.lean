/-
  lib/G61R2Adj.lean — T46 shared library (G1384): G61 r = 2 from adjacent log-concavity on a finite range.

    minor_fin   A ≥ 0, A_i ≠ 0 (i ≤ m), A_k A_(k+2) ≤ A_(k+1)² for all k  ⇒
                A_j A_(j+d+2) ≤ A_(j+1) A_(j+d+1) whenever j + d + 1 ≤ m   (induction on d, cancelling A_(j+d+1))
    g61_r2_adj  A ≥ 0, A_i ≠ 0 (i ≤ n+1), adjacent LC ⇒ (n+2)(n+4) S_n S_(n+2) ≤ (n+1)(n+5) S_(n+1)²
  (the lib version of agent3 ym/G61Minor.minor, so that G61R2Bridge needs no outside file). Lean 4 core only, no axioms.
-/
import lib.G61R2Bridge

namespace LibG61R2Adj
open DetChain LibRing YMChain LibPascalLC LibG61R2Main

variable {R : Type} (K : CRing R) (O : ORing K)

theorem minor_fin (A : Nat → R) (m : Nat) (hnn : ∀ i, O.le K.zero (A i)) (hne : ∀ i, i ≤ m → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) :
    ∀ d j, j + d + 1 ≤ m → O.le (K.mul (A j) (A (j + d + 2))) (K.mul (A (j + 1)) (A (j + d + 1)))
  | 0, j, _ => hlc j
  | d + 1, j, h => by
    have h' : j + d + 1 ≤ m := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) h)
    have ih := minor_fin A m hnn hne hlc d j h'
    have l := hlc (j + d + 1)
    rw [show j + d + 1 + 2 = j + d + 3 by lib_nat, show j + d + 1 + 1 = j + d + 2 by lib_nat] at l
    have s1 := O.mul_le_mul_right _ _ (A j) l (hnn j)
    have s2 := O.mul_le_mul_right _ _ (A (j + d + 2)) ih (hnn _)
    have t1 : O.le (K.mul (K.mul (A j) (A (j + d + 3))) (A (j + d + 1))) (K.mul (K.mul (A j) (A (j + d + 2))) (A (j + d + 2))) :=
      congr_le K O (by lib_ring) (by lib_ring) s1
    have t2 : O.le (K.mul (K.mul (A j) (A (j + d + 2))) (A (j + d + 2))) (K.mul (K.mul (A (j + 1)) (A (j + d + 2))) (A (j + d + 1))) :=
      congr_le K O rfl (by lib_ring) s2
    have c := O.pos_cancel (K.mul (A j) (A (j + d + 3))) (K.mul (A (j + 1)) (A (j + d + 2))) (A (j + d + 1)) (hnn _) (hne _ h')
      (O.le_trans _ _ _ t1 t2)
    rw [show j + (d + 1) + 2 = j + d + 3 by lib_nat, show j + (d + 1) + 1 = j + d + 2 by lib_nat]
    exact c

/-- **G61, r = 2, adjacent-LC hypotheses on 0..n+1**. -/
theorem g61_r2_adj (h10 : K.one ≠ K.zero) (A : Nat → R) (n : Nat) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ n + 1 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) :
    O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 4))) (K.mul (S K A n) (S K A (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 5))) (K.mul (S K A (n + 1)) (S K A (n + 1)))) :=
  LibG61R2Bridge.g61_r2_fin K O h10 A n hnn (fun j d h => minor_fin K O A (n + 1) hnn hne hlc d j h)

end LibG61R2Adj

#print axioms LibG61R2Adj.minor_fin
#print axioms LibG61R2Adj.g61_r2_adj
