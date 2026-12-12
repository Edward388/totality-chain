/-
  ns/SemiBudget.lean — T37 cycle 806 (goal G518): the dissipation budget of a scheme with a quadratic defect,
  over any ordered ring (ℚ included): if
    2e_{t+1} + D_t ≤ 2e_t + K e_t²,   e_t ≥ 0,   e_t ≤ 2e_0 (t < T),   4T·K·e_0 ≤ 1,
  then Σ_{t<T} D_t ≤ 3e_0. For the semi-implicit dyadic scheme (SemiBound + DyCN + SemiDyadic) this is
  Σ_t Σ_n hνk (a_{t+1} + a_t)² ≤ 3E_0 — the discrete ν∫‖∇u‖² bound with an explicit next state.

  Lean 4 core plus ns/RiccatiH (sq_le, castN lemmas), ns/DyadicLarge, lib/RingTac.
    tele_budget   2e_T + Σ_{t<T} D_t ≤ 2e_0 + Σ_{t<T} K e_t²
    budget3       Σ_{t<T} D_t ≤ 3e_0
-/
import ns.RiccatiH

namespace SemiBudget
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge RatModel RiccatiH

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

theorem tele_budget (e D : Nat → R) (Kc : R)
    (st : ∀ t, Le K O.toCone (K.add (K.add (e (t + 1)) (e (t + 1))) (D t)) (K.add (K.add (e t) (e t)) (K.mul Kc (K.mul (e t) (e t))))) :
    ∀ T, Le K O.toCone (K.add (K.add (e T) (e T)) (sumN K D T))
      (K.add (K.add (e 0) (e 0)) (sumN K (fun t => K.mul Kc (K.mul (e t) (e t))) T))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.add (K.add (e 0) (e 0)) K.zero) K.zero = K.add (K.add (e 0) (e 0)) K.zero; lib_ring⟩
  | T + 1 => by
    have ih := tele_budget e D Kc st T
    have s := le_add' K O.toCone _ _ _ _ (st T) (le_refl' K O.toCone (sumN K D T))
    have s2 := le_add' K O.toCone _ _ _ _ ih (le_refl' K O.toCone (K.mul Kc (K.mul (e T) (e T))))
    -- combine: 2e_{T+1} + Σ_{T+1} D = (2e_{T+1} + D_T) + Σ_T D ≤ (2e_T + K e_T²) + Σ_T D ≤ 2e_0 + Σ_{T+1} K e²
    have e1 : K.add (K.add (e (T + 1)) (e (T + 1))) (K.add (sumN K D T) (D T))
        = K.add (K.add (K.add (e (T + 1)) (e (T + 1))) (D T)) (sumN K D T) := by lib_ring
    have e2 : K.add (K.add (K.add (e T) (e T)) (K.mul Kc (K.mul (e T) (e T)))) (sumN K D T)
        = K.add (K.add (K.add (e T) (e T)) (sumN K D T)) (K.mul Kc (K.mul (e T) (e T))) := by lib_ring
    show Le K O.toCone (K.add (K.add (e (T + 1)) (e (T + 1))) (K.add (sumN K D T) (D T)))
      (K.add (K.add (e 0) (e 0)) (K.add (sumN K (fun t => K.mul Kc (K.mul (e t) (e t))) T) (K.mul Kc (K.mul (e T) (e T)))))
    rw [e1]
    rw [e2] at s
    apply le_trans' K O.toCone _ _ _ s
    apply le_trans' K O.toCone _ _ _ s2
    exact ⟨K.zero, O.nn_zero, by lib_ring⟩

theorem budget3 (e D : Nat → R) (Kc : R) (T : Nat) (hK : O.nn Kc) (he : ∀ t, O.nn (e t))
    (st : ∀ t, Le K O.toCone (K.add (K.add (e (t + 1)) (e (t + 1))) (D t)) (K.add (K.add (e t) (e t)) (K.mul Kc (K.mul (e t) (e t)))))
    (b2 : ∀ t, t < T → Le K O.toCone (e t) (K.add (e 0) (e 0)))
    (small : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul Kc (e 0))) K.one) :
    Le K O.toCone (sumN K D T) (K.add (K.add (e 0) (e 0)) (e 0)) := by
  have tb := tele_budget K O e D Kc st T
  -- Σ_{t<T} K e_t² ≤ T·K·(2e_0)² = 4T K e_0² ≤ e_0
  have sq4 : ∀ t, t < T → Le K O.toCone (K.mul Kc (K.mul (e t) (e t))) (K.mul Kc (K.mul (K.add (e 0) (e 0)) (K.add (e 0) (e 0)))) :=
    fun t ht => le_mul_nn K O.toCone Kc _ _ hK (sq_le K O _ _ (he t) (b2 t ht))
  have sumB : ∀ M, M ≤ T → Le K O.toCone (sumN K (fun t => K.mul Kc (K.mul (e t) (e t))) M)
      (K.mul (castN K M) (K.mul Kc (K.mul (K.add (e 0) (e 0)) (K.add (e 0) (e 0))))) := by
    intro M
    induction M with
    | zero => intro _; exact ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul K.zero _; lib_ring⟩
    | succ M ih =>
      intro hM
      have a := le_add' K O.toCone _ _ _ _ (ih (Nat.le_of_succ_le hM)) (sq4 M (Nat.lt_of_succ_le hM))
      apply le_trans' K O.toCone _ _ _ a
      exact ⟨K.zero, O.nn_zero, by show _ = K.mul (K.add K.one (castN K M)) _; lib_ring⟩
  have sB := sumB T (Nat.le_refl T)
  -- T·K·4e_0² = (4T)·(K e_0)·e_0 ≤ 1·e_0
  have c1 : Le K O.toCone (K.mul (castN K T) (K.mul Kc (K.mul (K.add (e 0) (e 0)) (K.add (e 0) (e 0)))))
      (K.mul (K.mul (castN K (4 * T)) (K.mul Kc (e 0))) (e 0)) := by
    refine ⟨K.zero, O.nn_zero, ?_⟩
    have : castN K (4 * T) = K.mul (castN K 4) (castN K T) := by
      clear sB sumB sq4 tb small b2 st he
      induction T with
      | zero => show K.zero = K.mul _ K.zero; lib_ring
      | succ T ih =>
        rw [show 4 * (T + 1) = 4 * T + 4 by rfl, cast_add K (4 * T) 4, ih]
        show _ = K.mul (castN K 4) (K.add K.one (castN K T))
        show K.add (K.mul (castN K 4) (castN K T)) (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))
          = K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.add K.one (castN K T))
        lib_ring
    rw [this]
    show _ = K.mul (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (castN K T)) (K.mul Kc (e 0))) (e 0)
    lib_ring
  have c2 := le_mul_rg_e (e 0) (he 0) small
  have tot := le_trans' K O.toCone _ _ _ sB (le_trans' K O.toCone _ _ _ c1 c2)
  have tb2 := le_trans' K O.toCone _ _ _ tb (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) tot)
  -- drop 2e_T ≥ 0
  have hT : O.nn (K.add (e T) (e T)) := O.nn_add _ _ (he T) (he T)
  cases tb2 with
  | intro d hd =>
    refine ⟨K.add d (K.add (e T) (e T)), O.nn_add _ _ hd.1 hT, ?_⟩
    have : K.add (sumN K D T) (K.add d (K.add (e T) (e T))) = K.add (K.add (K.add (e T) (e T)) (sumN K D T)) d := by lib_ring
    rw [this, hd.2]; lib_ring
where
  le_mul_rg_e (y : R) (hy : O.nn y) {a b : R} (h : Le K O.toCone a b) : Le K O.toCone (K.mul a y) (K.mul b y) := by
    cases h with
    | intro d hd => exact ⟨K.mul d y, O.nn_mul _ _ hd.1 hy, by rw [← hd.2]; lib_ring⟩

end Gen

end SemiBudget

#print axioms SemiBudget.tele_budget
#print axioms SemiBudget.budget3
