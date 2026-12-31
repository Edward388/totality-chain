/-
  T330 piece 3631. found/Pnp3631 -- H67 route (i), step 8f-8k (path P6, wrapping): the budget polynomial Y.
  With S = pe (sE a) (n + 1) (Pnp3630) and the polynomial expressions eK, eV, e, e2, eP, eF, eO of the seven component
  programs, Y = pe (yE ...) (n + 1) is at least 168 S^2, the round count L l, the table log n + 1, the start-state
  budgets pe eK (n + 2), pe eV (n + 2), every budget pe e (t + 1) with t <= 168 S^2, and a register constant R
  (y_ok). The step coefficients aD Y + bD Y are then at most a power of n + 3 (time_poly).
    * qE, yE, parts11, y_ok, time_poly.
  CIC dependence: none.
-/
import found.Pnp3630
import found.Pnp3624
namespace Found.Pnp3631
set_option autoImplicit false
open Found.Pnp3 (PE pe comp)
open Found.Pnp3618 (pL pl)
open Found.Pnp3630 (sE le_add_r le_add_l)

/-- 168 S^2 + 1 as an expression. -/
def qE (a : Nat) : PE := .add (.mul (.c 168) (.mul (sE a) (sE a))) (.c 1)

/-- the budget polynomial. -/
def yE (a : Nat) (eK eV e e2 eP eF eO : PE) (R : Nat) : PE :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.mul (.c 168) (.mul (sE a) (sE a))) (comp eK (.add .x (.c 1)))) (comp eV (.add .x (.c 1))))
    (comp e (qE a))) (comp e2 (qE a))) (comp eP (qE a))) (comp eF (qE a))) (comp eO (qE a)))
    (.mul (pL a) (pl a))) (.c R)) (.add .x (.c 1))

theorem parts11 (A B C D E F G H I J K : Nat) :
    A <= A + B + C + D + E + F + G + H + I + J + K /\ B <= A + B + C + D + E + F + G + H + I + J + K /\
    C <= A + B + C + D + E + F + G + H + I + J + K /\ D <= A + B + C + D + E + F + G + H + I + J + K /\
    E <= A + B + C + D + E + F + G + H + I + J + K /\ F <= A + B + C + D + E + F + G + H + I + J + K /\
    G <= A + B + C + D + E + F + G + H + I + J + K /\ H <= A + B + C + D + E + F + G + H + I + J + K /\
    I <= A + B + C + D + E + F + G + H + I + J + K /\ J <= A + B + C + D + E + F + G + H + I + J + K /\
    K <= A + B + C + D + E + F + G + H + I + J + K := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_add_l _ _ _ (Nat.le_refl _)⟩
  · exact le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _
      (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (Nat.le_refl _))))))))))
  · exact le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _
      (le_add_r _ _ _ (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _))))))))))
  · exact le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _
      (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _)))))))))
  · exact le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _
      (le_add_l _ _ _ (Nat.le_refl _))))))))
  · exact le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _
      (le_add_l _ _ _ (Nat.le_refl _)))))))
  · exact le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _))))))
  · exact le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _)))))
  · exact le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _))))
  · exact le_add_r _ _ _ (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _)))
  · exact le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _))

/-- **Y bounds every budget of the decider's run theorems.** -/
theorem y_ok (a n : Nat) (eK eV e e2 eP eF eO : PE) (R : Nat) :
    168 * (pe (sE a) (n + 1) * pe (sE a) (n + 1)) <= pe (yE a eK eV e e2 eP eF eO R) (n + 1) /\
    pe (pL a) (n + 1) * pe (pl a) (n + 1) <= pe (yE a eK eV e e2 eP eF eO R) (n + 1) /\
    n + 1 + 1 <= pe (yE a eK eV e e2 eP eF eO R) (n + 1) /\
    R <= pe (yE a eK eV e e2 eP eF eO R) (n + 1) /\
    pe eK (n + 1 + 1) <= pe (yE a eK eV e e2 eP eF eO R) (n + 1) /\
    pe eV (n + 1 + 1) <= pe (yE a eK eV e e2 eP eF eO R) (n + 1) /\
    (forall t, t <= 168 * (pe (sE a) (n + 1) * pe (sE a) (n + 1)) ->
      pe e (t + 1) <= pe (yE a eK eV e e2 eP eF eO R) (n + 1) /\ pe e2 (t + 1) <= pe (yE a eK eV e e2 eP eF eO R) (n + 1) /\
      pe eP (t + 1) <= pe (yE a eK eV e e2 eP eF eO R) (n + 1) /\ pe eF (t + 1) <= pe (yE a eK eV e e2 eP eF eO R) (n + 1) /\
      pe eO (t + 1) <= pe (yE a eK eV e e2 eP eF eO R) (n + 1)) := by
  have hp := parts11 (168 * (pe (sE a) (n + 1) * pe (sE a) (n + 1))) (pe eK (n + 1 + 1)) (pe eV (n + 1 + 1))
    (pe e (pe (qE a) (n + 1))) (pe e2 (pe (qE a) (n + 1))) (pe eP (pe (qE a) (n + 1))) (pe eF (pe (qE a) (n + 1)))
    (pe eO (pe (qE a) (n + 1))) (pe (pL a) (n + 1) * pe (pl a) (n + 1)) R (n + 1 + 1)
  have e1 : pe (yE a eK eV e e2 eP eF eO R) (n + 1) = 168 * (pe (sE a) (n + 1) * pe (sE a) (n + 1)) + pe eK (n + 1 + 1) +
      pe eV (n + 1 + 1) + pe e (pe (qE a) (n + 1)) + pe e2 (pe (qE a) (n + 1)) + pe eP (pe (qE a) (n + 1)) +
      pe eF (pe (qE a) (n + 1)) + pe eO (pe (qE a) (n + 1)) + pe (pL a) (n + 1) * pe (pl a) (n + 1) + R + (n + 1 + 1) := by
    show _ + pe (comp eK (.add .x (.c 1))) (n + 1) + pe (comp eV (.add .x (.c 1))) (n + 1) + pe (comp e (qE a)) (n + 1) +
      pe (comp e2 (qE a)) (n + 1) + pe (comp eP (qE a)) (n + 1) + pe (comp eF (qE a)) (n + 1) + pe (comp eO (qE a)) (n + 1) +
      _ + _ + _ = _
    rw [Found.Pnp3.pe_comp, Found.Pnp3.pe_comp, Found.Pnp3.pe_comp, Found.Pnp3.pe_comp, Found.Pnp3.pe_comp,
      Found.Pnp3.pe_comp, Found.Pnp3.pe_comp]
    rfl
  rw [e1]
  match hp with
  | ⟨hA, hB, hC, hD, hE, hF, hG, hH, hI, hJ, hK⟩ =>
    refine ⟨hA, hI, hK, hJ, hB, hC, fun t ht => ?_⟩
    have hq : t + 1 <= pe (qE a) (n + 1) := Nat.succ_le_succ ht
    exact ⟨Nat.le_trans (Found.Pnp3.pe_mono _ _ hq e) hD, Nat.le_trans (Found.Pnp3.pe_mono _ _ hq e2) hE,
      Nat.le_trans (Found.Pnp3.pe_mono _ _ hq eP) hF, Nat.le_trans (Found.Pnp3.pe_mono _ _ hq eF) hG,
      Nat.le_trans (Found.Pnp3.pe_mono _ _ hq eO) hH⟩

/-- **the step coefficients are polynomial in n.** -/
theorem time_poly (a : Nat) (eK eV e e2 eP eF eO : PE) (R : Nat) :
    Exists fun c => forall n, Found.Sn3574.aD (pe (yE a eK eV e e2 eP eF eO R) (n + 1)) +
      Found.Sn3574.bD (pe (yE a eK eV e e2 eP eF eO R) (n + 1)) <= (n + 1 + 2) ^ c :=
  match Found.Pnp3624.pe_pow (comp (.add Found.Pnp3624.aDE Found.Pnp3624.bDE) (yE a eK eV e e2 eP eF eO R)) with
  | ⟨c, h⟩ => ⟨c, fun n => by
    have h1 := h (n + 1)
    rw [Found.Pnp3.pe_comp] at h1
    exact h1⟩

end Found.Pnp3631

#print axioms Found.Pnp3631.parts11
#print axioms Found.Pnp3631.y_ok
#print axioms Found.Pnp3631.time_poly
