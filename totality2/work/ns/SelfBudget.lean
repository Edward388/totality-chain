/-
  ns/SelfBudget.lean — T37 cycle 191: the Serrin budget bounds itself (quadratic inequality), short-time form.

  Lean 4 core plus ns/DissBudget, ns/SerrinAgmon, lib/OField, lib/RingTac. For a run with
      Z_{k+1} ≤ Z_k + h (c X_k r_k s_k − ν s_k²),  r_k² = Z_k,  X_k⁴ ≤ C Z_k s_k²  (Agmon, P_k = s_k²),
  Z_k ≤ M for k < N, and T = Σ_{k<N} X_k², A = h c²/(2ν):
      h ν T² ≤ (2 N C M) (Z_0 + M A T)                                                      (self_budget)
  (DissBudget bounds hνΣs² by 2Z_0 + 2MAT; prefix Cauchy–Schwarz and Agmon bound T² by N C M Σs².) And for any
  ordered field, the root-free reading of a quadratic inequality:
      T² ≤ α + β T,  β, q ≥ 0,  α ≤ q²,  q ≠ 0   ⇒   T ≤ β + q                                (quad_root)
  So T stays below the positive root: the budget A·T is small for N h ≲ ν³/(c⁴ C M²) — the local time of RiccatiGen.
-/
import ns.DissBudgetS

namespace SelfBudget
open DetChain LibRing LibCS LibGron LibOF SerrinDiscrete SerrinSum SerrinRun SerrinAgmon DissBudgetS

variable {R : Type} (K : CRing R) (P : Pos K)

/-- **Root-free quadratic bound.** -/
theorem quad_root (F : OF K P) (T α β q : R) (hβ : P.nn β) (hq : P.nn q) (hq0 : q ≠ K.zero)
    (hα : le K P α (K.mul q q)) (h : le K P (K.mul T T) (K.add α (K.mul β T))) :
    le K P T (K.add β q) := by
  cases le_total K P F T β with
  | inl hl =>
    unfold le at hl ⊢
    rw [show sub K (K.add β q) T = K.add (sub K β T) q by lib_ring]
    exact P.nn_add _ _ hl hq
  | inr hg =>
    -- d = T − β ≥ 0:  d² = d T − β d ≤ d T = T² − β T ≤ α ≤ q²
    have hd : P.nn (sub K T β) := hg
    have sq : le K P (K.mul (sub K T β) (sub K T β)) (K.mul q q) := by
      unfold le at h hα ⊢
      have e : sub K (K.mul q q) (K.mul (sub K T β) (sub K T β))
          = K.add (K.add (sub K (K.mul q q) α) (sub K (K.add α (K.mul β T)) (K.mul T T)))
              (K.mul β (sub K T β)) := by lib_ring
      rw [e]; exact P.nn_add _ _ (P.nn_add _ _ hα h) (P.nn_mul _ _ hβ hd)
    have r := le_of_sq K P F _ q hd hq hq0 sq
    unfold le at r ⊢
    rw [show sub K (K.add β q) T = sub K q (sub K T β) by lib_ring]
    exact r

/-- **The Serrin budget bounds itself.** -/
theorem self_budget (F : OF K P) (Z r s X : Nat → R) (h c ν C M : R) (hh : P.nn h) (hν : P.nn ν)
    (hν0 : K.add ν ν ≠ K.zero) (hr : ∀ k, K.mul (r k) (r k) = Z k)
    (step : ∀ k, le K P (Z (k + 1))
      (K.add (Z k) (K.mul h (sub K (K.mul (K.mul (K.mul c (X k)) (r k)) (s k)) (K.mul ν (K.mul (s k) (s k)))))))
    (hC : P.nn C) (hM : P.nn M)
    (hA : ∀ k, le K P (K.mul (K.mul (X k) (X k)) (K.mul (X k) (X k))) (K.mul C (K.mul (Z k) (K.mul (s k) (s k)))))
    (N : Nat) (hZ : ∀ k, k < N → le K P (Z k) M) :
    le K P (K.mul (K.mul h ν) (K.mul (sumA K (fun k => K.mul (X k) (X k)) N) (sumA K (fun k => K.mul (X k) (X k)) N)))
      (K.mul (K.add (K.mul (castN K N) (K.mul C M)) (K.mul (castN K N) (K.mul C M)))
        (K.add (Z 0) (K.mul M (K.mul (amp K P F h c ν) (sumA K (fun k => K.mul (X k) (X k)) N))))) := by
  have hamp : P.nn (amp K P F h c ν) :=
    P.nn_mul _ _ (nn_inv K P F _ (P.nn_add _ _ hν hν) hν0) (P.nn_mul _ _ hh (P.nn_sq c))
  have ha : ∀ k, P.nn (aRun K P F h c ν X k) := fun k =>
    P.nn_mul _ _ (nn_inv K P F _ (P.nn_add _ _ hν hν) hν0)
      (P.nn_mul _ _ hh (P.nn_mul _ _ (P.nn_sq c) (P.nn_sq (X k))))
  -- (1) dissipation: hν Σs² ≤ 2 Z_0 + 2 Σ a_k Z_k
  have db := diss_budget K P F Z r s X h c ν hh hν hν0 hr step N
  have hZN : P.nn (Z N) := by rw [← hr N]; exact P.nn_sq _
  -- Σ a_k Z_k ≤ M Σ a_k = M A T
  have az := sumA_le K P (fun k => K.mul (aRun K P F h c ν X k) (Z k)) (fun k => K.mul M (aRun K P F h c ν X k)) N
    (fun k hk => by
      have m := le_mul_left K P (ha k) (hZ k hk)
      rw [show K.mul (aRun K P F h c ν X k) M = K.mul M (aRun K P F h c ν X k) by lib_ring] at m
      exact m)
  rw [sumA_mul K M, sum_aRun] at az
  have ds : le K P (K.mul (K.mul h ν) (sumA K (fun k => K.mul (s k) (s k)) N))
      (K.add (K.add (Z 0) (Z 0)) (K.add (K.mul M (K.mul (amp K P F h c ν) (sumA K (fun k => K.mul (X k) (X k)) N)))
        (K.mul M (K.mul (amp K P F h c ν) (sumA K (fun k => K.mul (X k) (X k)) N))))) := by
    have t := le_trans K P db (le_add2 K P (le_refl K P (K.add (Z 0) (Z 0))) (le_add2 K P az az))
    unfold le at t ⊢
    rw [show sub K (K.add (K.add (Z 0) (Z 0)) (K.add (K.mul M (K.mul (amp K P F h c ν) (sumA K (fun k => K.mul (X k) (X k)) N)))
          (K.mul M (K.mul (amp K P F h c ν) (sumA K (fun k => K.mul (X k) (X k)) N)))))
          (K.mul (K.mul h ν) (sumA K (fun k => K.mul (s k) (s k)) N))
        = K.add (sub K (K.add (K.add (Z 0) (Z 0)) (K.add (K.mul M (K.mul (amp K P F h c ν) (sumA K (fun k => K.mul (X k) (X k)) N)))
          (K.mul M (K.mul (amp K P F h c ν) (sumA K (fun k => K.mul (X k) (X k)) N)))))
          (K.add (K.add (Z N) (Z N)) (K.mul (K.mul h ν) (sumA K (fun k => K.mul (s k) (s k)) N)))) (K.add (Z N) (Z N)) by lib_ring]
    exact P.nn_add _ _ t (P.nn_add _ _ hZN hZN)
  -- (2) Agmon prefix: T² ≤ N (C M) Σs²
  have ag := agmon_prefix K P X Z (fun k => K.mul (s k) (s k)) C M N hC (fun k => P.nn_sq _) hA hZ
  -- hν T² ≤ N C M · hν Σs² ≤ N C M (2Z_0 + 2MAT)
  have m1 := le_mul_left K P (P.nn_mul _ _ hh hν) ag
  have m2 := le_mul_left K P (P.nn_mul _ _ (nn_castN K P N) (P.nn_mul _ _ hC hM)) ds
  generalize sumA K (fun k => K.mul (X k) (X k)) N = T at m1 m2 ⊢
  generalize sumA K (fun k => K.mul (s k) (s k)) N = S at m1 m2
  generalize amp K P F h c ν = a at m1 m2 ⊢
  generalize castN K N = n at m1 m2 ⊢
  unfold le at m1 m2 ⊢
  have e : sub K (K.mul (K.add (K.mul n (K.mul C M)) (K.mul n (K.mul C M))) (K.add (Z 0) (K.mul M (K.mul a T))))
        (K.mul (K.mul h ν) (K.mul T T))
      = K.add (sub K (K.mul (K.mul n (K.mul C M)) (K.add (K.add (Z 0) (Z 0)) (K.add (K.mul M (K.mul a T)) (K.mul M (K.mul a T)))))
          (K.mul (K.mul n (K.mul C M)) (K.mul (K.mul h ν) S)))
        (sub K (K.mul (K.mul h ν) (K.mul n (K.mul (K.mul C M) S))) (K.mul (K.mul h ν) (K.mul T T))) := by lib_ring
  rw [e]; exact P.nn_add _ _ m2 m1

end SelfBudget

#print axioms SelfBudget.quad_root
#print axioms SelfBudget.self_budget
