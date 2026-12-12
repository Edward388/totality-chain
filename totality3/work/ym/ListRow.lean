/-
  ym/ListRow — T45, G44-L1 assembly: CG row ratios on a list cut from an infinite v-monotone sequence.
  listF Z m N = [Z m, …, Z (m+N−1)]; window sums and the row determinant only see finitely many entries, so for
  a long enough list the determinants equal those of Z and are ≥ 0 by Window.Del_nn. Lean 4 core only, no axioms.
-/
import ym.OneFactor

namespace ListRow

open YMChain LinkIntegral SU2Char QBinom HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def listF (Z : Nat → R) : Nat → Nat → List R
  | _, 0 => []
  | m, N + 1 => Z m :: listF Z (m + 1) N

theorem co_listF (Z : Nat → R) : ∀ N m j, j < N → co K (listF Z m N) j = Z (m + j)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, m, 0, _ => by show Z m = Z (m + 0); rfl
  | N + 1, m, j + 1, h => by
    show co K (listF Z (m + 1) N) j = Z (m + (j + 1))
    rw [co_listF Z N (m + 1) j (Nat.lt_of_succ_lt_succ h), show m + 1 + j = m + (j + 1) by lib_nat]

theorem P_congr (f g : Nat → R) (c : Nat) : ∀ l, (∀ j, j < c + 2 * l → f j = g j) → Window.P K f c l = Window.P K g c l
  | 0, _ => rfl
  | l + 1, h => by
    rw [Window.P_succ, Window.P_succ, P_congr f g c l (fun j hj => h j (Nat.lt_of_lt_of_le hj (by
      rw [show c + 2 * (l + 1) = c + 2 * l + 2 by lib_nat]; exact Nat.le_add_right _ _))),
      h (c + 2 * l) (by rw [show c + 2 * (l + 1) = c + 2 * l + 2 by lib_nat]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _))]

theorem Del_congr (f g : Nat → R) (d l : Nat) (h : ∀ j, j < d + 2 * l + 4 → f j = g j) :
    Window.Del K f d l = Window.Del K g d l := by
  have le : ∀ c m, c + 2 * m ≤ d + 2 * l + 4 → ∀ j, j < c + 2 * m → f j = g j :=
    fun c m hc j hj => h j (Nat.lt_of_lt_of_le hj hc)
  unfold Window.Del
  rw [P_congr K f g (d + 1) (l + 1) (le _ _ (by rw [show d + 1 + 2 * (l + 1) = d + 2 * l + 3 by lib_nat]; exact Nat.le_succ _)),
    P_congr K f g (d + 1) l (le _ _ (by rw [show d + 2 * l + 4 = (d + 1 + 2 * l) + 3 by lib_nat]; exact Nat.le_add_right _ _)),
    P_congr K f g d (l + 1) (le _ _ (by rw [show d + 2 * (l + 1) = d + 2 * l + 2 by lib_nat, show d + 2 * l + 4 = d + 2 * l + 2 + 2 by lib_nat]; exact Nat.le_add_right _ _)),
    P_congr K f g (d + 2) l (le _ _ (by rw [show d + 2 * l + 4 = (d + 2 + 2 * l) + 2 by lib_nat]; exact Nat.le_add_right _ _))]

def det (b : List R) (k n : Nat) : R :=
  K.add (K.mul (CgWindow.Psi K b (k + 1) (n + 1)) (CgWindow.Psi K b k n))
    (K.neg (K.mul (CgWindow.Psi K b k (n + 1)) (CgWindow.Psi K b (k + 1) n)))

/-- **row determinant ≥ 0 on a long enough list cut from a v-monotone Z** -/
theorem det_nn (F : OField.OF K O) (Z : Nat → R) (hZ : ∀ j, O.le K.zero (Z j)) (hZne : ∀ j, Z j ≠ K.zero)
    (hv : ∀ m, HalfRatio.VV K O Z m) (h0 : O.le (K.mul (Z 1) (Z 1)) (K.mul (K.add (Z 0) (Z 2)) (Z 0)))
    (N k n : Nat) (hN : k + n + 6 ≤ N) : O.le K.zero (det K (listF Z 0 N) k n) := by
  have agree : ∀ j, j < N → co K (listF Z 0 N) j = Z j := fun j hj => by rw [co_listF K Z N 0 j hj, Nat.zero_add]
  cases Nat.lt_or_ge k n with
  | inl hl =>
    have ⟨e, he⟩ := L1Zero.ex_add (k + 1) n hl
    subst he
    unfold det
    rw [show k + 1 + e + 1 = k + e + 2 by lib_nat, show k + 1 + e = k + e + 1 by lib_nat, CgWindow.det_lo,
      Del_congr K _ Z e (k + 1) (fun j hj => agree j (Nat.lt_of_lt_of_le hj (by
        rw [show e + 2 * (k + 1) + 4 = k + (k + 1 + e) + 5 by lib_nat]; exact Nat.le_trans (Nat.le_succ _) hN)))]
    exact Window.Del_nn K O F Z hZ (fun j => hZne _) hv e (k + 1)
  | inr hg =>
    cases Nat.lt_or_ge n k with
    | inl hl =>
      have ⟨d, hd⟩ := L1Zero.ex_add (n + 1) k hl
      subst hd
      unfold det
      rw [show n + 1 + d + 1 = n + d + 2 by lib_nat, show n + 1 + d = n + d + 1 by lib_nat, CgWindow.det_hi,
        Del_congr K _ Z d (n + 1) (fun j hj => agree j (Nat.lt_of_lt_of_le hj (by
          rw [show d + 2 * (n + 1) + 4 = n + 1 + d + n + 5 by lib_nat]; exact Nat.le_trans (Nat.le_succ _) hN)))]
      exact Window.Del_nn K O F Z hZ (fun j => hZne _) hv d (n + 1)
    | inr hg2 =>
      have e : k = n := Nat.le_antisymm hg2 hg
      subst e
      unfold det
      rw [CgWindow.det_mid, Del_congr K _ (CgWindow.Zs K Z) 0 (k + 1) (fun j hj => by
        cases j with
        | zero => rfl
        | succ j => exact agree j (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt_succ hj |> fun h => Nat.lt_of_lt_of_le h (Nat.le_refl _))
            (by rw [show 0 + 2 * (k + 1) + 3 = k + k + 5 by lib_nat]; exact Nat.le_trans (Nat.le_succ _) hN)))]
      have hZs : ∀ j, O.le K.zero (CgWindow.Zs K Z j) := fun j => by cases j with
        | zero => exact O.le_refl _
        | succ j => exact hZ j
      exact Window.Del_nn K O F (CgWindow.Zs K Z) hZs (fun j => hZne j) (CgWindow.VV_Zs K O Z hv h0) 0 (k + 1)

end ListRow

#print axioms ListRow.co_listF
#print axioms ListRow.P_congr
#print axioms ListRow.Del_congr
#print axioms ListRow.det_nn
