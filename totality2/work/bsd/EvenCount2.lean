/-
  bsd/EvenCount2.lean — T39 cycle 125: piece 2 — x³ + Dx with D ≡ −n² has exactly three roots mod p, and
  #E_n(F_p) is even for every odd prime p ∤ n (congruent number curves).

  Lean 4 core plus bsd/EvenCount, QRChain (roots_le), lib/Semi.
-/
import bsd.EvenCount
import lib.Semi

namespace EvenCount2
open FTAChain FrobChain QRChain ESChain SqCount EvenCount

theorem poly_root3 (P D y : Nat) (e : rem (P + 1) (y * y * y + D * y) = 0) :
    rem (P + 1) (ev y [1, 0, D, 0]) = 0 := by
  have : ev y [1, 0, D, 0] = y * y * y + D * y := by
    show 1 * y ^ 3 + (0 * y ^ 2 + (D * y ^ 1 + (0 * y ^ 0 + 0))) = y * y * y + D * y
    lib_nat
  rw [this]; exact e

theorem is_root (h D x n : Nat) (hD : rem (h + h + 1) (D + n * n) = 0) (hx : rem (h + h + 1) (x * x) = rem (h + h + 1) (n * n)) :
    rem (h + h + 1) (x * x * x + D * x) = 0 := by
  have e : x * x * x + D * x = x * (x * x + D) := by
    rw [nleft_distrib, nmul_comm x (x * x), nmul_comm D x]
  rw [e]
  apply rem_zero_of_dv
  apply dv_mul_left
  apply dv_of_rem_zero
  rw [rem_add_congr (h + h) _ _ D hx, nadd_comm (n * n) D]; exact hD

/-- **Exactly three roots** 0, r, s (r = ⟨n⟩ ≠ 0, s = p − r). -/
theorem root_count (h D n r s : Nat) (hp : Pr (h + h + 1)) (hD : rem (h + h + 1) (D + n * n) = 0)
    (hr : rem (h + h + 1) n = r) (hr0 : r ≠ 0) (hrs : r + s = h + h + 1) :
    sumTo (h + h + 1) (fun x => zi (h + h + 1) (x * x * x + D * x)) = 3 := by
  have hrlt : r < h + h + 1 := by rw [← hr]; exact rem_lt' _ _
  have hs0 : s ≠ 0 := fun e => by rw [e, Nat.add_zero] at hrs; exact Nat.lt_irrefl _ (hrs ▸ hrlt)
  have hslt : s < h + h + 1 := by
    rw [← hrs]; cases r with
    | zero => exact absurd rfl hr0
    | succ r' => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (by rw [Nat.succ_add]; exact Nat.succ_le_succ (Nat.le_add_left s r'))
  have hrne : r ≠ s := fun e => by
    rw [← e] at hrs
    exact absurd (congrArg par hrs) (by rw [par_double, par_p]; exact Bool.noConfusion)
  -- the three are roots
  have rr : rem (h + h + 1) (r * r) = rem (h + h + 1) (n * n) := by
    rw [← hr]; exact rem_mul_congr2 (h + h) _ _ _ _ (rem_idem _ _) (rem_idem _ _)
  have ss : rem (h + h + 1) (s * s) = rem (h + h + 1) (n * n) := (SqCount.partner2 h (n * n) r s hrs rr)
  have z0 : rem (h + h + 1) (0 * 0 * 0 + D * 0) = 0 := by
    rw [Nat.mul_zero, Nat.mul_zero]; exact rem_of_lt _ _ (Nat.zero_lt_succ _)
  have zr := is_root h D r n hD rr
  have zs := is_root h D s n hD ss
  -- pointwise
  have pt : ∀ x, x < h + h + 1 → zi (h + h + 1) (x * x * x + D * x) = eqI x 0 + eqI x r + eqI x s := by
    intro x hx
    unfold zi
    by_cases hz : rem (h + h + 1) (x * x * x + D * x) = 0
    · rw [ite_eq_left hz]
      -- x is one of 0, r, s
      by_cases a0 : x = 0
      · rw [show eqI x 0 = 1 from ite_eq_left a0, show eqI x r = 0 from ite_eq_right (fun e => hr0 (by rw [← e, a0])),
          show eqI x s = 0 from ite_eq_right (fun e => hs0 (by rw [← e, a0]))]
      · by_cases ar : x = r
        · rw [show eqI x 0 = 0 from ite_eq_right a0, show eqI x r = 1 from ite_eq_left ar,
            show eqI x s = 0 from ite_eq_right (fun e => hrne (by rw [← ar, e]))]
        · by_cases as : x = s
          · rw [show eqI x 0 = 0 from ite_eq_right a0, show eqI x r = 0 from ite_eq_right ar,
              show eqI x s = 1 from ite_eq_left as]
          · exfalso
            have hle := roots_le (h + h) hp 1 [0, D, 0] [x, 0, r, s]
              (not_dv_of_lt _ 1 Nat.zero_lt_one (Nat.succ_lt_succ (hh_pos h hp)))
              ⟨fun m => match m with
                | Or.inl e => a0 e
                | Or.inr (Or.inl e) => ar e
                | Or.inr (Or.inr (Or.inl e)) => as e,
               fun m => match m with
                | Or.inl e => hr0 e.symm
                | Or.inr (Or.inl e) => hs0 e.symm,
               fun m => match m with
                | Or.inl e => hrne e,
               fun m => m, True.intro⟩
              ⟨⟨hx, poly_root3 _ D x hz⟩, ⟨Nat.zero_lt_succ _, poly_root3 _ D 0 z0⟩,
               ⟨hrlt, poly_root3 _ D r zr⟩, ⟨hslt, poly_root3 _ D s zs⟩, True.intro⟩
            exact absurd hle (Nat.not_succ_le_self 3)
    · rw [ite_eq_right hz,
        show eqI x 0 = 0 from ite_eq_right (fun e => hz (by rw [e]; exact z0)),
        show eqI x r = 0 from ite_eq_right (fun e => hz (by rw [e]; exact zr)),
        show eqI x s = 0 from ite_eq_right (fun e => hz (by rw [e]; exact zs))]
  rw [sum_ext _ _ _ pt, sum_add, sum_add, sum_eqI 0 _ (Nat.zero_lt_succ _), sum_eqI r _ hrlt, sum_eqI s _ hslt]

/-- **#E(F_p) is even** for y² = x³ + Dx, D ≡ −n², p ∤ n odd prime. -/
theorem congruent_even (h D n r s : Nat) (hp : Pr (h + h + 1)) (hD : rem (h + h + 1) (D + n * n) = 0)
    (hr : rem (h + h + 1) n = r) (hr0 : r ≠ 0) (hrs : r + s = h + h + 1) :
    ∃ k, sumTo (h + h + 1) (fun x => sqCnt (h + h + 1) (x * x * x + D * x)) + 1 = 2 * k :=
  count_even h D hp (root_count h D n r s hp hD hr hr0 hrs)

end EvenCount2

#print axioms EvenCount2.poly_root3
#print axioms EvenCount2.is_root
#print axioms EvenCount2.root_count
#print axioms EvenCount2.congruent_even
