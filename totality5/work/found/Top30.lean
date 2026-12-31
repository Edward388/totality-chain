/-
  T193 (topological), part 30. found/Top30 — the interchange step, levels
  above i + 2 and the ends of wires: above level i + 2 the wires agree after
  exchanging the two box numbers; the ends traced from levels ≥ i + 2 agree
  (and are not the exchanged boxes), and the ends traced from levels ≤ i
  agree after the exchange.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top29

namespace Found

namespace TP

open DetChain LibRing SD

variable {S : Sig}

section I

variable {A B : Ob} (P : List (Ly S)) (X M Y : Ob) (g1 g2 : S.G) (T : List (Ly S))
  (hD : DTy (P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T) A B)

local notation "DL" => P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T
local notation "DR" => P ++ ly2' X M Y g1 g2 :: ly1' X M Y g1 g2 :: T
local notation "SS" => A.length + P.length

include hD

theorem bw_hi : (j : Nat) → P.length + 2 + j ≤ (DL).length → (p : Nat) → p < (lev A DL (P.length + 2 + j)).length →
    bw A DL (P.length + 2 + j) p = tw SS (bw A DR (P.length + 2 + j) p)
  | 0, _, p, hp => bw_i2 P X M Y g1 g2 T hD p hp
  | j + 1, hj, p, hp =>
    match lget_lt (DL) (P.length + 2 + j) hj with
    | ⟨l, hl⟩ => by
      have hl' : lget DR (P.length + 2 + j) = some l := by rw [← g_hi P X M Y g1 g2 T j]; exact hl
      have ihj := Nat.le_of_succ_le hj
      show bw A DL (P.length + 2 + j + 1) p = tw SS (bw A DR (P.length + 2 + j + 1) p)
      have hp' : p < (lev A DL (P.length + 2 + j + 1)).length := hp
      rw [len_out hl] at hp'
      match split3 p l.L.length (S.cod l.g).length with
      | .inl h =>
        rw [bw_L A _ hl h, bw_L A _ hl' h]
        exact bw_hi j ihj p (by rw [len_in hD hl]; exact lt3 h)
      | .inr (.inl ⟨q, hq, e⟩) =>
        rw [e, bw_O A _ hl hq, bw_O A _ hl' hq]
        unfold tw
        have h3 : A.length + P.length + 1 < A.length + (P.length + 2 + j) :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _)
        rw [tau_gt h3]
      | .inr (.inr ⟨r, e⟩) =>
        rw [e] at hp' ⊢
        rw [bw_R A _ hl r, bw_R A _ hl' r]
        exact bw_hi j ihj _ (by rw [len_in hD hl]; exact Nat.add_lt_add_left (lt_R hp') _)

omit hD in
theorem fw_hi (j p : Nat) : fw A DL (P.length + 2 + j) p = fw A DR (P.length + 2 + j) p := by
  unfold fw; rw [d_hi P X M Y g1 g2 T j, lenLR P X M Y g1 g2 T]

/-- ends traced from above level i + 1 are not the exchanged boxes -/
theorem fw_fix (j : Nat) (hj : P.length + 2 + j ≤ (DL).length) (p : Nat) (hp : p < (lev A DL (P.length + 2 + j)).length) :
    tw SS (fw A DR (P.length + 2 + j) p) = fw A DR (P.length + 2 + j) p := by
  rw [← fw_hi P X M Y g1 g2 T j p]
  unfold tw
  match fw_res' hD hj hp with
  | .inl ⟨j', l, q, hl, hjj, _, ef, _⟩ =>
    rw [ef]
    show (tau SS (A.length + j'), q) = (A.length + j', q)
    rw [tau_gt (show A.length + P.length + 1 < A.length + j' by
      rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.lt_succ_self _))
        (Nat.le_trans (Nat.le_add_right _ _) hjj)) _)]
  | .inr ⟨s, _, ef, _⟩ =>
    rw [ef]
    show (tau SS (A.length + (DL).length + s), 0) = (A.length + (DL).length + s, 0)
    have h2 : P.length + 2 ≤ (DL).length := Nat.le_trans (Nat.le_add_right _ _) hj
    have h3 : A.length + P.length + 1 < A.length + (DL).length + s :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.add_le_add_left h2 A.length) (Nat.le_add_right _ _))
    rw [tau_gt h3]

/-- ends traced from level i agree after the exchange -/
theorem fw_i (p : Nat) (hp : p < (lev A DL P.length).length) :
    fw A DL P.length p = tw SS (fw A DR P.length p) := by
  have l1 := gL1 P X M Y g1 g2 T
  have l2 := gL2 P X M Y g1 g2 T
  have r2 := gR2 P X M Y g1 g2 T
  have r1 := gR1 P X M Y g1 g2 T
  have hN : P.length + 2 + 0 ≤ (DL).length := by rw [lenA]; exact Nat.add_le_add_left (Nat.le_add_left 2 T.length) P.length
  have len2 : (lev A DL (P.length + 2 + 0)).length = X.length + (S.cod g1).length + (M.length + (S.cod g2).length + Y.length) := by
    show (lev A DL (P.length + 1 + 1)).length = _
    rw [len_out l2]; show (X ++ S.cod g1 ++ M).length + (S.cod g2).length + Y.length = _
    rw [len3]
    exact (Nat.add_assoc _ _ _).trans ((Nat.add_assoc _ _ _).trans (congrArg _ (Nat.add_assoc _ _ _).symm))
  have fin : ∀ p', p' < (lev A DL (P.length + 2 + 0)).length →
      fw A DL (P.length + 1 + 1) p' = tw SS (fw A DR (P.length + 1 + 1) p') := fun p' h' => by
    have a := fw_hi (A := A) P X M Y g1 g2 T 0 p'
    have b := fw_fix P X M Y g1 g2 T hD 0 hN p' h'
    show fw A DL (P.length + 2 + 0) p' = tw SS (fw A DR (P.length + 2 + 0) p')
    rw [a, b]
  rw [len_in hD l1] at hp
  have hp' : p < X.length + (S.dom g1).length + (M ++ S.dom g2 ++ Y).length := hp
  match split3 p X.length (S.dom g1).length with
  | .inl h =>
    rw [fw_L A _ l1 h, fw_L A _ r2 (show p < (X ++ S.dom g1 ++ M).length by rw [len3]; exact lt3 h),
      fw_L A _ l2 (show p < (X ++ S.cod g1 ++ M).length by rw [len3]; exact lt3 h), fw_L A _ r1 h]
    exact fin p (by rw [len2]; exact lt3 h)
  | .inr (.inl ⟨q, hq, e⟩) =>
    rw [e]
    have a := fw_D A _ l1 hq
    rw [show X.length + q = (ly1 X M Y g1 g2).L.length + q from rfl, a]
    rw [show (ly1 X M Y g1 g2).L.length + q = X.length + q from rfl,
      fw_L A _ r2 (show X.length + q < (X ++ S.dom g1 ++ M).length by
        rw [len3]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (Nat.le_add_right _ _))]
    rw [show X.length + q = (ly1' X M Y g1 g2).L.length + q from rfl, fw_D A _ r1 hq]
    unfold tw; show (SS, q) = (tau SS (SS + 1), q); rw [tau_s1]
  | .inr (.inr ⟨r, e⟩) =>
    rw [e] at hp' ⊢
    have hr : r < M.length + (S.dom g2).length + Y.length := by rw [← len3]; exact lt_R hp'
    match split3 r M.length (S.dom g2).length with
    | .inl h =>
      have a := fw_R A _ l1 r
      rw [show X.length + (S.dom g1).length + r = (ly1 X M Y g1 g2).L.length + (S.dom (ly1 X M Y g1 g2).g).length + r from rfl, a,
        fw_L A _ l2 (show (ly1 X M Y g1 g2).L.length + (S.cod (ly1 X M Y g1 g2).g).length + r < (X ++ S.cod g1 ++ M).length by
          rw [len3]; exact Nat.add_lt_add_left h _)]
      rw [show (ly1 X M Y g1 g2).L.length + (S.dom (ly1 X M Y g1 g2).g).length + r = X.length + (S.dom g1).length + r from rfl,
        fw_L A _ r2 (show X.length + (S.dom g1).length + r < (X ++ S.dom g1 ++ M).length by
          rw [len3]; exact Nat.add_lt_add_left h _)]
      rw [show X.length + (S.dom g1).length + r = (ly1' X M Y g1 g2).L.length + (S.dom (ly1' X M Y g1 g2).g).length + r from rfl,
        fw_R A _ r1 r]
      exact fin _ (by rw [len2]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) _)
    | .inr (.inl ⟨q, hq, e2⟩) =>
      rw [e2]
      have a := fw_R A _ l1 (M.length + q)
      rw [show X.length + (S.dom g1).length + (M.length + q) =
        (ly1 X M Y g1 g2).L.length + (S.dom (ly1 X M Y g1 g2).g).length + (M.length + q) from rfl, a]
      have e3 : (ly1 X M Y g1 g2).L.length + (S.cod (ly1 X M Y g1 g2).g).length + (M.length + q) = (ly2 X M Y g1 g2).L.length + q := by
        show X.length + (S.cod g1).length + (M.length + q) = (X ++ S.cod g1 ++ M).length + q
        rw [len3]; exact (Nat.add_assoc _ _ _).symm
      rw [e3, fw_D A _ l2 hq]
      have e4 : (ly1 X M Y g1 g2).L.length + (S.dom (ly1 X M Y g1 g2).g).length + (M.length + q) = (ly2' X M Y g1 g2).L.length + q := by
        show X.length + (S.dom g1).length + (M.length + q) = (X ++ S.dom g1 ++ M).length + q
        rw [len3]; exact (Nat.add_assoc _ _ _).symm
      rw [e4, fw_D A _ r2 hq]
      unfold tw; show (A.length + (P.length + 1), q) = (tau SS SS, q); rw [tau_s]; rfl
    | .inr (.inr ⟨y, e2⟩) =>
      rw [e2]
      have hy : y < Y.length := by rw [e2] at hr; exact lt_R hr
      have re2 : ∀ (a b c d : Nat), a + b + c + d + y = a + b + (c + d + y) := fun a b c d => by
        rw [Nat.add_assoc (a + b + c), Nat.add_assoc (a + b), Nat.add_assoc c]
      have a := fw_R A _ l1 (M.length + (S.dom g2).length + y)
      rw [show X.length + (S.dom g1).length + (M.length + (S.dom g2).length + y) =
        (ly1 X M Y g1 g2).L.length + (S.dom (ly1 X M Y g1 g2).g).length + (M.length + (S.dom g2).length + y) from rfl, a]
      have e3 : (ly1 X M Y g1 g2).L.length + (S.cod (ly1 X M Y g1 g2).g).length + (M.length + (S.dom g2).length + y) =
          (ly2 X M Y g1 g2).L.length + (S.dom (ly2 X M Y g1 g2).g).length + y := by
        show X.length + (S.cod g1).length + (M.length + (S.dom g2).length + y) = (X ++ S.cod g1 ++ M).length + (S.dom g2).length + y
        rw [len3]; exact (re2 _ _ _ _).symm
      rw [e3, fw_R A _ l2 y]
      have e4 : (ly1 X M Y g1 g2).L.length + (S.dom (ly1 X M Y g1 g2).g).length + (M.length + (S.dom g2).length + y) =
          (ly2' X M Y g1 g2).L.length + (S.dom (ly2' X M Y g1 g2).g).length + y := by
        show X.length + (S.dom g1).length + (M.length + (S.dom g2).length + y) = (X ++ S.dom g1 ++ M).length + (S.dom g2).length + y
        rw [len3]; exact (re2 _ _ _ _).symm
      rw [e4, fw_R A _ r2 y]
      have e5 : (ly2' X M Y g1 g2).L.length + (S.cod (ly2' X M Y g1 g2).g).length + y =
          (ly1' X M Y g1 g2).L.length + (S.dom (ly1' X M Y g1 g2).g).length + (M.length + (S.cod g2).length + y) := by
        show (X ++ S.dom g1 ++ M).length + (S.cod g2).length + y = X.length + (S.dom g1).length + (M.length + (S.cod g2).length + y)
        rw [len3]; exact re2 _ _ _ _
      rw [e5, fw_R A _ r1]
      have e6 : (ly2 X M Y g1 g2).L.length + (S.cod (ly2 X M Y g1 g2).g).length + y =
          (ly1' X M Y g1 g2).L.length + (S.cod (ly1' X M Y g1 g2).g).length + (M.length + (S.cod g2).length + y) := by
        show (X ++ S.cod g1 ++ M).length + (S.cod g2).length + y = X.length + (S.cod g1).length + (M.length + (S.cod g2).length + y)
        rw [len3]; exact re2 _ _ _ _
      rw [e6]
      exact fin _ (by rw [len2]; exact Nat.add_lt_add_left (Nat.add_lt_add_left hy _) _)

/-- ends traced from levels ≤ i agree after the exchange -/
theorem fw_lo : (m k : Nat) → k + m = P.length → (p : Nat) → p < (lev A DL k).length →
    fw A DL k p = tw SS (fw A DR k p)
  | 0, k, hk, p, hp => by rw [Nat.add_zero] at hk; subst hk; exact fw_i P X M Y g1 g2 T hD p hp
  | m + 1, k, hk, p, hp => by
    have hkP : k < P.length := by rw [← hk]; exact Nat.lt_add_of_pos_right (Nat.succ_pos m)
    have hk1 : k + 1 + m = P.length := by rw [Nat.add_right_comm]; exact hk
    match lget_lt (DL) k (Nat.lt_of_lt_of_le hkP (by rw [lenA]; exact Nat.le_add_right _ _)) with
    | ⟨l, hl⟩ =>
      have hl' : lget DR k = some l := by rw [← g_lo P X M Y g1 g2 T k hkP]; exact hl
      rw [len_in hD hl] at hp
      match split3 p l.L.length (S.dom l.g).length with
      | .inl h =>
        rw [fw_L A _ hl h, fw_L A _ hl' h]
        exact fw_lo m (k + 1) hk1 p (by rw [len_out hl]; exact lt3 h)
      | .inr (.inl ⟨q, hq, e⟩) =>
        rw [e, fw_D A _ hl hq, fw_D A _ hl' hq]
        unfold tw; rw [tau_lt (Nat.add_lt_add_left hkP _)]
      | .inr (.inr ⟨r, e⟩) =>
        rw [e] at hp ⊢
        rw [fw_R A _ hl r, fw_R A _ hl' r]
        exact fw_lo m (k + 1) hk1 _ (by rw [len_out hl]; exact Nat.add_lt_add_left (lt_R hp) _)

end I

end TP

end Found

#print axioms Found.TP.bw_hi
#print axioms Found.TP.fw_fix
#print axioms Found.TP.fw_i
#print axioms Found.TP.fw_lo
#print axioms Found.TP.fw_hi
