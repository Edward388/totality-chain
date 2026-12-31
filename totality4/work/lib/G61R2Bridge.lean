/-
  lib/G61R2Bridge.lean — T46 shared library (G1379): G61 r = 2 under finite-range hypotheses (agent3 T45 form).

  Hypotheses only on A_0 … A_(m+1): A ≥ 0 and the gapped 2×2 minors
      A_j A_(j+d+2) ≤ A_(j+1) A_(j+d+1)   (j + d + 1 ≤ m)
  (agent3 ym/G61Minor.minor gives these from adjacent log-concavity and A_i ≠ 0 on 0..m).
    trunc A m        A below m+1, 0 above (decide, no if)
    inner_chain      the minors give A_x A_(x+2t+w) ≤ A_(x+t) A_(x+t+w) whenever x+2t+w ≤ m+1
    inner_trunc      Inner (trunc A m) globally
    cv_trunc         (X⋆X)_k is unchanged by truncation for k ≤ m
    g61_r2_fin       m = n+1: (n+2)(n+4) S_n S_(n+2) ≤ (n+1)(n+5) S_(n+1)² for the original A
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.G61R2Main

namespace LibG61R2Bridge
open DetChain LibRing LibSum LibSemi YMChain LibPascalLC LibG61R2Lhs LibG61R2Main

variable {R : Type} (K : CRing R) (O : ORing K)

def trunc (A : Nat → R) (m : Nat) (k : Nat) : R :=
  match decide (k ≤ m + 1) with
  | true => A k
  | false => K.zero

theorem trunc_le (A : Nat → R) (m k : Nat) (h : k ≤ m + 1) : trunc K A m k = A k := by
  unfold trunc; rw [decide_eq_true h]

theorem trunc_gt (A : Nat → R) (m k : Nat) (h : ¬ k ≤ m + 1) : trunc K A m k = K.zero := by
  unfold trunc; rw [decide_eq_false h]

theorem inner_chain (A : Nat → R) (m : Nat)
    (hmin : ∀ j d, j + d + 1 ≤ m → O.le (K.mul (A j) (A (j + d + 2))) (K.mul (A (j + 1)) (A (j + d + 1)))) :
    ∀ t x w, x + t + t + w ≤ m + 1 → O.le (K.mul (A x) (A (x + t + t + w))) (K.mul (A (x + t)) (A (x + t + w)))
  | 0, x, w, _ => O.le_refl _
  | t + 1, x, w, h => by
    -- one step: A_x A_(x+2t+2+w) ≤ A_(x+1) A_(x+2t+1+w), then the chain from x+1 with t
    have s := hmin x (t + t + w) (by
      apply Nat.le_of_succ_le_succ
      exact Nat.le_trans (Nat.le_of_eq (show x + (t + t + w) + 1 + 1 = x + (t + 1) + (t + 1) + w by lib_nat)) h)
    have ih := inner_chain A m hmin t (x + 1) w
      (Nat.le_trans (Nat.le_of_eq (show x + 1 + t + t + w = x + (t + 1) + (t + 1) + w - 1 by
        rw [show x + (t + 1) + (t + 1) + w = (x + 1 + t + t + w) + 1 by lib_nat]; rfl)) (Nat.le_trans (Nat.sub_le _ 1) h))
    rw [show x + (t + 1) + (t + 1) + w = x + (t + t + w) + 2 by lib_nat, show x + (t + 1) = x + 1 + t by lib_nat]
    rw [show x + (t + t + w) + 1 = x + 1 + t + t + w by lib_nat] at s
    exact O.le_trans _ _ _ s ih

theorem inner_trunc (A : Nat → R) (m : Nat) (hnn : ∀ i, O.le K.zero (A i))
    (hmin : ∀ j d, j + d + 1 ≤ m → O.le (K.mul (A j) (A (j + d + 2))) (K.mul (A (j + 1)) (A (j + d + 1)))) :
    LibDPFin.Inner K O (trunc K A m) := by
  intro x t w
  have tnn : ∀ k, O.le K.zero (trunc K A m k) := fun k => by
    unfold trunc
    cases decide (k ≤ m + 1)
    · exact O.le_refl _
    · exact hnn k
  cases Nat.lt_or_ge (m + 1) (x + t + t + w) with
  | inl hgt =>
    rw [trunc_gt K A m (x + t + t + w) (Nat.not_le_of_gt hgt)]
    exact congr_le K O (by lib_ring) rfl (O.mul_nonneg _ _ (tnn _) (tnn _))
  | inr hle =>
    have h1 : x ≤ m + 1 := Nat.le_trans (Nat.le_trans (Nat.le_add_right x t) (Nat.le_add_right _ t)) (Nat.le_trans (Nat.le_add_right _ w) hle)
    have h2 : x + t ≤ m + 1 := Nat.le_trans (Nat.le_add_right _ t) (Nat.le_trans (Nat.le_add_right _ w) hle)
    have h3 : x + t + w ≤ m + 1 := Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans (Nat.le_add_right (x + t + w) t) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hle))
    rw [trunc_le K A m _ h1, trunc_le K A m _ hle, trunc_le K A m _ h2, trunc_le K A m _ h3]
    exact inner_chain K O A m hmin t x w hle

theorem cv_trunc (A : Nat → R) (m k : Nat) (hk : k ≤ m + 1) :
    S K (trunc K A m) k = S K A k := by
  unfold S
  rw [LibMacMahon.cv_as_sum' K k, LibMacMahon.cv_as_sum' K k]
  apply sum_ext_mem (toSemi K) _ _ _ (fun i hi => ?_)
  have hik : i ≤ k := Nat.le_of_lt_succ (LibBinom.mem_rng hi)
  show K.mul (K.mul (castN K (i + 1)) (trunc K A m i)) (K.mul (castN K (k - i + 1)) (trunc K A m (k - i)))
    = K.mul (K.mul (castN K (i + 1)) (A i)) (K.mul (castN K (k - i + 1)) (A (k - i)))
  rw [trunc_le K A m i (Nat.le_trans hik hk), trunc_le K A m (k - i) (Nat.le_trans (Nat.sub_le k i) hk)]

/-- **G61, r = 2, finite-range hypotheses**: A ≥ 0 and the gapped minors on 0..n+2 ⇒
    (n+2)(n+4) S_n S_(n+2) ≤ (n+1)(n+5) S_(n+1)². -/
theorem g61_r2_fin (h10 : K.one ≠ K.zero) (A : Nat → R) (n : Nat) (hnn : ∀ i, O.le K.zero (A i))
    (hmin : ∀ j d, j + d + 1 ≤ n + 1 → O.le (K.mul (A j) (A (j + d + 2))) (K.mul (A (j + 1)) (A (j + d + 1)))) :
    O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 4))) (K.mul (S K A n) (S K A (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 5))) (K.mul (S K A (n + 1)) (S K A (n + 1)))) := by
  have tnn : ∀ k, O.le K.zero (trunc K A (n + 1) k) := fun k => by
    unfold trunc
    cases decide (k ≤ n + 1 + 1)
    · exact O.le_refl _
    · exact hnn k
  have g := g61_r2 K O h10 (trunc K A (n + 1)) tnn (inner_trunc K O A (n + 1) hnn hmin) n
  rw [cv_trunc K A (n + 1) n (Nat.le_trans (Nat.le_succ n) (Nat.le_succ _)), cv_trunc K A (n + 1) (n + 2) (Nat.le_refl _),
    cv_trunc K A (n + 1) (n + 1) (Nat.le_succ _)] at g
  exact g

end LibG61R2Bridge

#print axioms LibG61R2Bridge.inner_chain
#print axioms LibG61R2Bridge.inner_trunc
#print axioms LibG61R2Bridge.cv_trunc
#print axioms LibG61R2Bridge.g61_r2_fin

#print axioms LibG61R2Bridge.trunc_le
#print axioms LibG61R2Bridge.trunc_gt
