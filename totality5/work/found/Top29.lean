/-
  T193 (topological), part 29. found/Top29 — the wires of the two layer
  lists of an interchange step D = P ++ [l1, l2] ++ T and
  D' = P ++ [l2', l1'] ++ T (i = |P|): up to level i they agree, from level
  i + 2 on they agree after exchanging the numbers of the two boxes
  (s = |A| + i and s + 1), and so do the ends of the wires (fw) from levels
  ≤ i and ≥ i + 2.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top28

namespace Found

namespace TP

open DetChain LibRing SD

variable {S : Sig}

theorem istep_of_form (X M Y : Ob) (g1 g2 : S.G) (T : List (Ly S)) :
    (P : List (Ly S)) → IStep (P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T) (P ++ ly2' X M Y g1 g2 :: ly1' X M Y g1 g2 :: T)
  | [] => .here rfl rfl rfl rfl
  | l :: P => .cons l (istep_of_form X M Y g1 g2 T P)

theorem len3 {α : Type} (a b c : List α) : (a ++ b ++ c).length = a.length + b.length + c.length := by
  rw [lenA, lenA]

section I

variable {A B : Ob} (P : List (Ly S)) (X M Y : Ob) (g1 g2 : S.G) (T : List (Ly S))
  (hD : DTy (P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T) A B)

local notation "DL" => P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T
local notation "DR" => P ++ ly2' X M Y g1 g2 :: ly1' X M Y g1 g2 :: T
local notation "SS" => A.length + P.length

include hD in
theorem hDR : DTy DR A B := (istep_read (istep_of_form X M Y g1 g2 T P)).1.1 hD

theorem gL1 : lget DL P.length = some (ly1 X M Y g1 g2) := by
  have := lget_post P (ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T) 0; rw [Nat.add_zero] at this; exact this
theorem gL2 : lget DL (P.length + 1) = some (ly2 X M Y g1 g2) :=
  lget_post P (ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T) 1
theorem gR2 : lget DR P.length = some (ly2' X M Y g1 g2) := by
  have := lget_post P (ly2' X M Y g1 g2 :: ly1' X M Y g1 g2 :: T) 0; rw [Nat.add_zero] at this; exact this
theorem gR1 : lget DR (P.length + 1) = some (ly1' X M Y g1 g2) :=
  lget_post P (ly2' X M Y g1 g2 :: ly1' X M Y g1 g2 :: T) 1

theorem g_lo (k : Nat) (hk : k < P.length) : lget DL k = lget DR k := by
  rw [lget_pre _ _ k hk, lget_pre _ _ k hk]

theorem g_hi (j : Nat) : lget DL (P.length + 2 + j) = lget DR (P.length + 2 + j) := by
  rw [Nat.add_assoc, lget_post, lget_post, Nat.add_comm 2 j]; rfl

theorem d_hi (j : Nat) : ldrop DL (P.length + 2 + j) = ldrop DR (P.length + 2 + j) := by
  rw [Nat.add_assoc, ldrop_post, ldrop_post, Nat.add_comm 2 j]; rfl

theorem lenLR : (DL).length = (DR).length := by rw [lenA, lenA]; rfl

/-- below the swapped layers the wires agree -/
theorem bw_lo (k : Nat) (hk : k ≤ P.length) (p : Nat) : bw A DL k p = bw A DR k p :=
  bw_agree A (fun k hk => g_lo P X M Y g1 g2 T k hk) k hk p

theorem lev_lo (k : Nat) (hk : k ≤ P.length) : lev A DL k = lev A DR k :=
  lev_agree A (fun k hk => g_lo P X M Y g1 g2 T k hk) k hk

theorem lev_i2 : lev A DL (P.length + 2) = lev A DR (P.length + 2) := by
  rw [lev_out A _ _ (gL2 P X M Y g1 g2 T), lev_out A _ _ (gR1 P X M Y g1 g2 T)]
  show X ++ S.cod g1 ++ M ++ S.cod g2 ++ Y = X ++ S.cod g1 ++ (M ++ S.cod g2 ++ Y)
  exact k1 X (S.cod g1) M (S.cod g2) Y |>.symm

theorem lev_hi : (j : Nat) → lev A DL (P.length + 2 + j) = lev A DR (P.length + 2 + j)
  | 0 => lev_i2 P X M Y g1 g2 T
  | j + 1 => by
    show (match lget DL (P.length + 2 + j) with
      | some l => l.L ++ S.cod l.g ++ l.R
      | none => lev A DL (P.length + 2 + j)) = (match lget DR (P.length + 2 + j) with
      | some l => l.L ++ S.cod l.g ++ l.R
      | none => lev A DR (P.length + 2 + j))
    rw [g_hi P X M Y g1 g2 T j]
    match lget DR (P.length + 2 + j) with
    | none => exact lev_hi j
    | some _ => rfl

include hD

/-- at level i + 2 the wires agree after exchanging the two box numbers -/
theorem bw_i2 (p : Nat) (hp : p < (lev A DL (P.length + 2)).length) :
    bw A DL (P.length + 2) p = tw SS (bw A DR (P.length + 2) p) := by
  have l1 := gL1 P X M Y g1 g2 T
  have l2 := gL2 P X M Y g1 g2 T
  have r2 := gR2 P X M Y g1 g2 T
  have r1 := gR1 P X M Y g1 g2 T
  have i0 : P.length ≤ (DL).length := by rw [lenA]; exact Nat.le_add_right _ _
  have bound : ∀ p', p' < (lev A DL P.length).length → tw SS (bw A DL P.length p') = bw A DL P.length p' := fun p' h' =>
    by unfold tw; rw [tau_lt (bw_op hD _ i0 p' h').2]
  have liL : (lev A DL P.length).length = X.length + (S.dom g1).length + (M.length + (S.dom g2).length + Y.length) := by
    rw [len_in hD l1]; show X.length + (S.dom g1).length + (M ++ S.dom g2 ++ Y).length = _; rw [len3]
  rw [len_out l2] at hp
  have hp' : p < (X ++ S.cod g1 ++ M).length + (S.cod g2).length + Y.length := hp
  match split3 p (X ++ S.cod g1 ++ M).length (S.cod g2).length with
  | .inl h =>
    have hx : p < X.length + (S.cod g1).length + M.length := by rw [← len3]; exact h
    rw [bw_L A _ l2 h]
    match split3 p X.length (S.cod g1).length with
    | .inl h1 =>
      rw [bw_L A _ l1 h1, show bw A DR (P.length + 1 + 1) p = bw A DR (P.length + 1) p from bw_L A _ r1 h1,
        bw_L A _ r2 (show p < (X ++ S.dom g1 ++ M).length by rw [len3]; exact lt3 h1),
        ← bw_lo P X M Y g1 g2 T _ (Nat.le_refl _) p]
      exact (bound p (by rw [liL]; exact lt3 h1)).symm
    | .inr (.inl ⟨q, hq, e⟩) =>
      rw [e]
      have a := bw_O A _ l1 hq
      have b := bw_O A _ r1 hq
      show bw A DL (P.length + 1) (X.length + q) = tw SS (bw A DR (P.length + 1 + 1) (X.length + q))
      rw [show X.length + q = (ly1 X M Y g1 g2).L.length + q from rfl, a, show (ly1 X M Y g1 g2).L.length + q = (ly1' X M Y g1 g2).L.length + q from rfl, b]
      unfold tw; show (SS, q) = (tau SS (SS + 1), q); rw [tau_s1]
    | .inr (.inr ⟨r, e⟩) =>
      have hr : r < M.length := by rw [e] at hx; exact Nat.lt_of_add_lt_add_left hx
      rw [e]
      have a := bw_R A _ l1 r
      have b := bw_R A _ r1 r
      show bw A DL (P.length + 1) ((ly1 X M Y g1 g2).L.length + (S.cod (ly1 X M Y g1 g2).g).length + r) =
        tw SS (bw A DR (P.length + 1 + 1) ((ly1' X M Y g1 g2).L.length + (S.cod (ly1' X M Y g1 g2).g).length + r))
      rw [a, b]
      show bw A DL P.length (X.length + (S.dom g1).length + r) = tw SS (bw A DR (P.length + 1) (X.length + (S.dom g1).length + r))
      rw [bw_L A _ r2 (show X.length + (S.dom g1).length + r < (X ++ S.dom g1 ++ M).length by
        rw [len3]; exact Nat.add_lt_add_left hr _), ← bw_lo P X M Y g1 g2 T _ (Nat.le_refl _)]
      exact (bound _ (by rw [liL]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) _)).symm
  | .inr (.inl ⟨q, hq, e⟩) =>
    rw [e]
    have a := bw_O A _ l2 hq
    rw [show (X ++ S.cod g1 ++ M).length + q = (ly2 X M Y g1 g2).L.length + q from rfl, a]
    have e2 : (ly2 X M Y g1 g2).L.length + q = (ly1' X M Y g1 g2).L.length + (S.cod (ly1' X M Y g1 g2).g).length + (M.length + q) := by
      show (X ++ S.cod g1 ++ M).length + q = X.length + (S.cod g1).length + (M.length + q)
      rw [len3, Nat.add_assoc]
    rw [e2, show P.length + 2 = P.length + 1 + 1 from rfl, bw_R A _ r1]
    have e3 : (ly1' X M Y g1 g2).L.length + (S.dom (ly1' X M Y g1 g2).g).length + (M.length + q) = (ly2' X M Y g1 g2).L.length + q := by
      show X.length + (S.dom g1).length + (M.length + q) = (X ++ S.dom g1 ++ M).length + q
      rw [len3]; exact (Nat.add_assoc _ _ _).symm
    rw [e3, bw_O A _ r2 hq]
    unfold tw; show (A.length + (P.length + 1), q) = (tau SS SS, q); rw [tau_s]; rfl
  | .inr (.inr ⟨r, e⟩) =>
    have hr : r < Y.length := by rw [e] at hp'; exact lt_R hp'
    have re : ∀ (a b c : Nat), a + b + c + r = a + b + (c + r) := fun a b c => Nat.add_assoc _ _ _
    have re2 : ∀ (a b c d : Nat), a + b + c + d + r = a + b + (c + d + r) := fun a b c d => by
      rw [Nat.add_assoc (a + b + c), Nat.add_assoc (a + b), Nat.add_assoc c]
    have dl : bw A DL (P.length + 2) p = bw A DL P.length (X.length + (S.dom g1).length + (M.length + (S.dom g2).length + r)) := by
      rw [e]
      have a := bw_R A _ l2 r
      have e1 : (ly2 X M Y g1 g2).L.length + (S.dom (ly2 X M Y g1 g2).g).length + r =
          (ly1 X M Y g1 g2).L.length + (S.cod (ly1 X M Y g1 g2).g).length + (M.length + (S.dom g2).length + r) := by
        show (X ++ S.cod g1 ++ M).length + (S.dom g2).length + r = X.length + (S.cod g1).length + (M.length + (S.dom g2).length + r)
        rw [len3]; exact re2 _ _ _ _
      rw [show (X ++ S.cod g1 ++ M).length + (S.cod g2).length + r =
        (ly2 X M Y g1 g2).L.length + (S.cod (ly2 X M Y g1 g2).g).length + r from rfl, a, e1, bw_R A _ l1]
      rfl
    have dr : bw A DR (P.length + 2) p = bw A DR P.length (X.length + (S.dom g1).length + (M.length + (S.dom g2).length + r)) := by
      rw [e]
      have e2 : (X ++ S.cod g1 ++ M).length + (S.cod g2).length + r =
          (ly1' X M Y g1 g2).L.length + (S.cod (ly1' X M Y g1 g2).g).length + (M.length + (S.cod g2).length + r) := by
        show (X ++ S.cod g1 ++ M).length + (S.cod g2).length + r = X.length + (S.cod g1).length + (M.length + (S.cod g2).length + r)
        rw [len3]; exact re2 _ _ _ _
      rw [e2, show P.length + 2 = P.length + 1 + 1 from rfl, bw_R A _ r1]
      have e3 : (ly1' X M Y g1 g2).L.length + (S.dom (ly1' X M Y g1 g2).g).length + (M.length + (S.cod g2).length + r) =
          (ly2' X M Y g1 g2).L.length + (S.cod (ly2' X M Y g1 g2).g).length + r := by
        show X.length + (S.dom g1).length + (M.length + (S.cod g2).length + r) = (X ++ S.dom g1 ++ M).length + (S.cod g2).length + r
        rw [len3]; exact (re2 _ _ _ _).symm
      rw [e3, bw_R A _ r2]
      have e4 : (ly2' X M Y g1 g2).L.length + (S.dom (ly2' X M Y g1 g2).g).length + r =
          X.length + (S.dom g1).length + (M.length + (S.dom g2).length + r) := by
        show (X ++ S.dom g1 ++ M).length + (S.dom g2).length + r = _
        rw [len3]; exact re2 _ _ _ _
      rw [e4]
    rw [dl, dr, ← bw_lo P X M Y g1 g2 T _ (Nat.le_refl _)]
    exact (bound _ (by
      rw [liL]
      exact Nat.add_lt_add_left (Nat.add_lt_add_left hr _) _)).symm

end I

end TP

end Found

#print axioms Found.TP.istep_of_form
#print axioms Found.TP.lev_hi
#print axioms Found.TP.bw_i2
#print axioms Found.TP.len3
#print axioms Found.TP.hDR
#print axioms Found.TP.gL1
#print axioms Found.TP.gL2
#print axioms Found.TP.gR2
#print axioms Found.TP.gR1
#print axioms Found.TP.g_lo
#print axioms Found.TP.g_hi
#print axioms Found.TP.d_hi
#print axioms Found.TP.lenLR
#print axioms Found.TP.bw_lo
#print axioms Found.TP.lev_lo
#print axioms Found.TP.lev_i2
