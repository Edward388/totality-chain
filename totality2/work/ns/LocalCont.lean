/-
  ns/LocalCont.lean — T37 cycle 194: discrete local continuation from Agmon alone (no assumption on ‖u‖_∞).

  Lean 4 core plus ns/SelfBudget, lib/OField, lib/RingTac. For a run with the stretching step, r_k² = Z_k and the
  Agmon bound X_k⁴ ≤ C Z_k s_k², put A = h c²/(2ν) and, for N steps,
      α_N = (hν)⁻¹ · 2NCM · Z_0,      β_N = (hν)⁻¹ · 2NCM · M A .
  If Z_0 ≤ M(1 − q₁) and for every N ≤ N_max:  α_N ≤ q²  and  A(β_N + q) ≤ q₁  (0 < q, 0 < q₁ < 1), then
      Z_N ≤ M  for every N ≤ N_max                                                     (local_cont)
  The proof closes the loop: Z ≤ M on [0, N) ⇒ (SelfBudget) T² ≤ α + βT ⇒ (quad_root) T ≤ β + q ⇒ the Serrin sum
  A·T ≤ q₁ ⇒ (serrin_run) Z_N(1 − q₁) ≤ Z_0 ≤ M(1 − q₁). Both conditions hold for N h ≲ ν³/(c⁴ C M²): a local
  existence time obtained from the Serrin route, the same order as the Riccati route (RiccatiGen).
-/
import ns.SelfBudget

namespace LocalCont
open DetChain LibRing LibCS LibGron LibOF SerrinDiscrete SerrinSum SerrinRun SerrinAgmon DissBudgetS SelfBudget

variable {R : Type} (K : CRing R) (P : Pos K)

def alpha (F : OF K P) (h ν C M Z0 : R) (N : Nat) : R :=
  K.mul (F.inv (K.mul h ν)) (K.mul (K.add (K.mul (castN K N) (K.mul C M)) (K.mul (castN K N) (K.mul C M))) Z0)

def beta (F : OF K P) (h c ν C M : R) (N : Nat) : R :=
  K.mul (F.inv (K.mul h ν)) (K.mul (K.add (K.mul (castN K N) (K.mul C M)) (K.mul (castN K N) (K.mul C M)))
    (K.mul M (amp K P F h c ν)))

/-- dividing a nonnegative difference by a positive factor -/
theorem le_of_mul_le (F : OF K P) (x y d : R) (hd : P.nn d) (hd0 : d ≠ K.zero)
    (h : le K P (K.mul d x) (K.mul d y)) : le K P x y := by
  have hi := F.mul_inv _ hd0
  unfold le at h ⊢
  have e : K.mul (F.inv d) (sub K (K.mul d y) (K.mul d x)) = K.mul (sub K y x) (K.mul d (F.inv d)) := by lib_ring
  rw [hi] at e
  rw [show sub K y x = K.mul (sub K y x) K.one by lib_ring, ← e]
  exact P.nn_mul _ _ (nn_inv K P F _ hd hd0) h

/-- **Local continuation.** -/
theorem local_cont (F : OF K P) (Z r s X : Nat → R) (h c ν C M q q1 : R) (hh : P.nn h) (hν : P.nn ν)
    (hν0 : K.add ν ν ≠ K.zero) (hhν : K.mul h ν ≠ K.zero) (hr : ∀ k, K.mul (r k) (r k) = Z k)
    (step : ∀ k, le K P (Z (k + 1))
      (K.add (Z k) (K.mul h (sub K (K.mul (K.mul (K.mul c (X k)) (r k)) (s k)) (K.mul ν (K.mul (s k) (s k)))))))
    (hC : P.nn C) (hM : P.nn M)
    (hA : ∀ k, le K P (K.mul (K.mul (X k) (X k)) (K.mul (X k) (X k))) (K.mul C (K.mul (Z k) (K.mul (s k) (s k)))))
    (hq : P.nn q) (hq0 : q ≠ K.zero) (hq1 : le K P q1 K.one) (hq10 : sub K K.one q1 ≠ K.zero)
    (hM0 : le K P (Z 0) (K.mul M (sub K K.one q1))) (Nmax : Nat)
    (hα : ∀ N, N ≤ Nmax → le K P (alpha K P F h ν C M (Z 0) N) (K.mul q q))
    (hβ : ∀ N, N ≤ Nmax → le K P (K.mul (amp K P F h c ν) (K.add (beta K P F h c ν C M N) q)) q1) :
    ∀ N, N ≤ Nmax → le K P (Z N) M := by
  have hamp : P.nn (amp K P F h c ν) :=
    P.nn_mul _ _ (nn_inv K P F _ (P.nn_add _ _ hν hν) hν0) (P.nn_mul _ _ hh (P.nn_sq c))
  have hhν' : P.nn (K.mul h ν) := P.nn_mul _ _ hh hν
  have hinv := nn_inv K P F _ hhν' hhν
  have hi := F.mul_inv _ hhν
  have hone := nn_one K P
  have ha : ∀ k, P.nn (aRun K P F h c ν X k) := fun k =>
    P.nn_mul _ _ (nn_inv K P F _ (P.nn_add _ _ hν hν) hν0)
      (P.nn_mul _ _ hh (P.nn_mul _ _ (P.nn_sq c) (P.nn_sq (X k))))
  have one_step : ∀ N, N ≤ Nmax → (∀ k, k < N → le K P (Z k) M) → le K P (Z N) M := by
    intro N hN hZ
    have sb := self_budget K P F Z r s X h c ν C M hh hν hν0 hr step hC hM hA N hZ
    have hβnn : P.nn (beta K P F h c ν C M N) :=
      P.nn_mul _ _ hinv (P.nn_mul _ _ (P.nn_add _ _ (P.nn_mul _ _ (nn_castN K P N) (P.nn_mul _ _ hC hM))
        (P.nn_mul _ _ (nn_castN K P N) (P.nn_mul _ _ hC hM))) (P.nn_mul _ _ hM hamp))
    -- divide by hν:  T² ≤ α + β T
    have quad : le K P (K.mul (sumA K (fun k => K.mul (X k) (X k)) N) (sumA K (fun k => K.mul (X k) (X k)) N))
        (K.add (alpha K P F h ν C M (Z 0) N) (K.mul (beta K P F h c ν C M N) (sumA K (fun k => K.mul (X k) (X k)) N))) := by
      apply le_of_mul_le K P F _ _ (K.mul h ν) hhν' hhν
      unfold alpha beta
      generalize sumA K (fun k => K.mul (X k) (X k)) N = T at sb ⊢
      generalize amp K P F h c ν = a at sb ⊢
      generalize castN K N = n at sb ⊢
      have e : K.mul (K.mul h ν) (K.add (K.mul (F.inv (K.mul h ν))
            (K.mul (K.add (K.mul n (K.mul C M)) (K.mul n (K.mul C M))) (Z 0)))
          (K.mul (K.mul (F.inv (K.mul h ν)) (K.mul (K.add (K.mul n (K.mul C M)) (K.mul n (K.mul C M))) (K.mul M a))) T))
          = K.mul (K.mul (K.mul h ν) (F.inv (K.mul h ν)))
            (K.mul (K.add (K.mul n (K.mul C M)) (K.mul n (K.mul C M))) (K.add (Z 0) (K.mul M (K.mul a T)))) := by lib_ring
      rw [e, hi, show K.mul K.one (K.mul (K.add (K.mul n (K.mul C M)) (K.mul n (K.mul C M))) (K.add (Z 0) (K.mul M (K.mul a T))))
        = K.mul (K.add (K.mul n (K.mul C M)) (K.mul n (K.mul C M))) (K.add (Z 0) (K.mul M (K.mul a T))) by lib_ring]
      exact sb
    have Tb := quad_root K P F _ _ _ q hβnn hq hq0 (hα N hN) quad
    -- the Serrin sum: S = A T ≤ A (β + q) ≤ q₁
    have Sb : le K P (sumA K (aRun K P F h c ν X) N) q1 := by
      rw [sum_aRun]
      exact le_trans K P (le_mul_left K P hamp Tb) (hβ N hN)
    have hS : P.nn (sub K K.one (sumA K (aRun K P F h c ν X) N)) := by
      have e : sub K K.one (sumA K (aRun K P F h c ν X) N)
          = K.add (sub K K.one q1) (sub K q1 (sumA K (aRun K P F h c ν X) N)) := by lib_ring
      rw [e]; exact P.nn_add _ _ hq1 Sb
    have hZ0 : P.nn (Z 0) := by rw [← hr 0]; exact P.nn_sq _
    have run := serrin_run K P F Z r s X h c ν hh hν hν0 hr hZ0 step N hS
    have hZN : P.nn (Z N) := by rw [← hr N]; exact P.nn_sq _
    have m := le_mul_left K P hZN (show le K P (sub K K.one q1) (sub K K.one (sumA K (aRun K P F h c ν X) N)) by
      unfold le
      rw [show sub K (sub K K.one (sumA K (aRun K P F h c ν X) N)) (sub K K.one q1)
          = sub K q1 (sumA K (aRun K P F h c ν X) N) by lib_ring]
      exact Sb)
    have t := le_trans K P (le_trans K P m run) hM0
    -- Z_N (1 − q₁) ≤ M (1 − q₁)  ⇒  Z_N ≤ M
    apply le_of_mul_le K P F _ _ (sub K K.one q1) hq1 hq10
    rw [show K.mul (sub K K.one q1) (Z N) = K.mul (Z N) (sub K K.one q1) by lib_ring,
        show K.mul (sub K K.one q1) M = K.mul M (sub K K.one q1) by lib_ring]
    exact t
  have claim : ∀ N, N ≤ Nmax → ∀ k, k ≤ N → le K P (Z k) M := by
    intro N
    induction N with
    | zero =>
      intro _ k hk
      rw [Nat.le_zero.mp hk]
      exact one_step 0 (Nat.zero_le _) (fun k hk => absurd hk (Nat.not_lt_zero k))
    | succ n ih =>
      intro hN k hk
      have ih' := ih (Nat.le_of_succ_le hN)
      cases Nat.lt_or_eq_of_le hk with
      | inl hl => exact ih' k (Nat.le_of_lt_succ hl)
      | inr he =>
        rw [he]
        exact one_step (n + 1) hN (fun j hj => ih' j (Nat.le_of_lt_succ hj))
  exact fun N hN => claim N hN N (Nat.le_refl N)

end LocalCont

#print axioms LocalCont.le_of_mul_le
#print axioms LocalCont.local_cont
