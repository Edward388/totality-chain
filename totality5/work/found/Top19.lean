/-
  T193 (topological), part 19. found/Top19 — where the wires of a typed
  layer list end:
  * fw k p is an input of a box at level ≥ k, or an output point, and the
    wire coming into it is the wire at position p of level k;
  * the end of the port starting a wire (tgtW) is fw at any level where
    the wire is present;
  * every output port starts the wire at a definite position of its birth
    level, and a wire stays present, level by level, until its end.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top18

namespace Found

namespace TP

open DetChain LibRing SD

variable {S : Sig}

/-- the end of the wire started by the output port e -/
def tgtW (A : Ob) (D : List (Ly S)) (e : Nat × Nat) : Nat × Nat :=
  match Nat.decLt e.1 A.length with
  | isTrue _ => fw A D 0 e.1
  | isFalse _ => match lget D (e.1 - A.length) with
    | some l => fw A D (e.1 - A.length + 1) (l.L.length + e.2)
    | none => (0, 0)

theorem tgtW_src (A : Ob) (D : List (Ly S)) {n p : Nat} (h : n < A.length) : tgtW A D (n, p) = fw A D 0 n := by
  unfold tgtW
  match Nat.decLt n A.length with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem tgtW_box (A : Ob) (D : List (Ly S)) {j : Nat} {l : Ly S} (hl : lget D j = some l) (q : Nat) :
    tgtW A D (A.length + j, q) = fw A D (j + 1) (l.L.length + q) := by
  unfold tgtW
  match Nat.decLt (A.length + j) A.length with
  | isTrue h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_right _ _))
  | isFalse _ =>
    show (match lget D (A.length + j - A.length) with
      | some l => fw A D (A.length + j - A.length + 1) (l.L.length + q)
      | none => (0, 0)) = _
    rw [asub, hl]

section F

variable {A B : Ob} {D : List (Ly S)} (hD : DTy D A B)
include hD

/-- where the wire at a position ends -/
def FWres (A : Ob) (D : List (Ly S)) (k p : Nat) : Prop :=
  (∃ j l q, lget D j = some l ∧ k ≤ j ∧ q < (S.dom l.g).length ∧ fw A D k p = (A.length + j, q) ∧
      bw A D j (l.L.length + q) = bw A D k p) ∨
  (∃ s, s < (lev A D D.length).length ∧ fw A D k p = (A.length + D.length + s, 0) ∧ bw A D D.length s = bw A D k p)

theorem fw_res : (m k : Nat) → k + m = D.length → (p : Nat) → p < (lev A D k).length → FWres A D k p
  | 0, k, hk, p, hp => by
    rw [Nat.add_zero] at hk
    subst hk
    exact .inr ⟨p, hp, fw_end A D p, rfl⟩
  | m + 1, k, hk, p, hp =>
    have hkN : k < D.length := by rw [← hk]; exact Nat.lt_add_of_pos_right (Nat.succ_pos m)
    have hk1 : k + 1 + m = D.length := by rw [Nat.add_right_comm]; exact hk
    match lget_lt D k hkN with
    | ⟨l, hl⟩ => by
      rw [len_in hD hl] at hp
      match split3 p l.L.length (S.dom l.g).length with
      | .inl h =>
        have ih := fw_res m (k + 1) hk1 p (by rw [len_out hl]; exact lt3 h)
        unfold FWres at ih ⊢
        rw [fw_L A D hl h]
        rw [bw_L A D hl h] at ih
        exact ih.elim (fun ⟨j, l', q, a, b, c, d, e⟩ => .inl ⟨j, l', q, a, Nat.le_of_succ_le b, c, d, e⟩) .inr
      | .inr (.inl ⟨q, hq, e⟩) =>
        rw [e]
        unfold FWres
        exact .inl ⟨k, l, q, hl, Nat.le_refl k, hq, fw_D A D hl hq, rfl⟩
      | .inr (.inr ⟨r, e⟩) =>
        rw [e] at hp ⊢
        have ih := fw_res m (k + 1) hk1 _ (by rw [len_out hl]; exact Nat.add_lt_add_left (lt_R hp) _)
        unfold FWres at ih ⊢
        rw [fw_R A D hl r]
        rw [bw_R A D hl r] at ih
        exact ih.elim (fun ⟨j, l', q, a, b, c, d, e⟩ => .inl ⟨j, l', q, a, Nat.le_of_succ_le b, c, d, e⟩) .inr

theorem fw_res' {k : Nat} (hk : k ≤ D.length) {p : Nat} (hp : p < (lev A D k).length) : FWres A D k p :=
  fw_res hD (D.length - k) k (subD k _ hk) p hp

/-- the end of a wire is fw at any level where it is present -/
theorem tgtW_bw : (k : Nat) → k ≤ D.length → (p : Nat) → p < (lev A D k).length → tgtW A D (bw A D k p) = fw A D k p
  | 0, _, p, hp => tgtW_src A D hp
  | k + 1, hk, p, hp =>
    match lget_lt D k hk with
    | ⟨l, hl⟩ => by
      rw [len_out hl] at hp
      have kk := Nat.le_of_lt hk
      match split3 p l.L.length (S.cod l.g).length with
      | .inl h =>
        rw [bw_L A D hl h, tgtW_bw k kk p (by rw [len_in hD hl]; exact lt3 h), fw_L A D hl h]
      | .inr (.inl ⟨q, hq, e⟩) =>
        rw [e, bw_O A D hl hq, tgtW_box A D hl]
      | .inr (.inr ⟨r, e⟩) =>
        rw [e] at hp ⊢
        rw [bw_R A D hl r, tgtW_bw k kk _ (by rw [len_in hD hl]; exact Nat.add_lt_add_left (lt_R hp) _), fw_R A D hl r]

omit hD in
/-- every output port starts the wire at its position of its birth level -/
theorem birth {e : Nat × Nat} (he : OP A D e) :
    (e.1 < A.length ∧ e.2 = 0 ∧ bw A D 0 e.1 = e ∧ e.1 < (lev A D 0).length) ∨
    (∃ j l, lget D j = some l ∧ e.1 = A.length + j ∧ e.2 < (S.cod l.g).length ∧
      bw A D (j + 1) (l.L.length + e.2) = e ∧ l.L.length + e.2 < (lev A D (j + 1)).length) :=
  match e, he with
  | (n, p), .inl ⟨h, h2⟩ =>
    have h2' : p = 0 := h2
    .inl ⟨h, h2, by show (n, 0) = (n, p); rw [h2'], h⟩
  | (n, p), .inr ⟨j, l, hl, e1, hq⟩ =>
    have e1' : n = A.length + j := e1
    .inr ⟨j, l, hl, e1, hq, by
      show bw A D (j + 1) (l.L.length + p) = (n, p); rw [bw_O A D hl hq, e1'],
      by rw [len_out hl]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (Nat.le_add_right _ _)⟩

/-- a wire not ending at level k is still present at level k + 1 -/
theorem stay {k : Nat} (hk : k < D.length) {p : Nat} (hp : p < (lev A D k).length)
    (hne : ∀ q, fw A D k p ≠ (A.length + k, q)) :
    ∃ p', p' < (lev A D (k + 1)).length ∧ bw A D (k + 1) p' = bw A D k p ∧ fw A D (k + 1) p' = fw A D k p :=
  match lget_lt D k hk with
  | ⟨l, hl⟩ => by
    rw [len_in hD hl] at hp
    match split3 p l.L.length (S.dom l.g).length with
    | .inl h => exact ⟨p, by rw [len_out hl]; exact lt3 h, bw_L A D hl h, (fw_L A D hl h).symm⟩
    | .inr (.inl ⟨q, hq, e⟩) => rw [e] at hne; exact absurd (fw_D A D hl hq) (hne q)
    | .inr (.inr ⟨r, e⟩) =>
      rw [e] at hp ⊢
      exact ⟨_, by rw [len_out hl]; exact Nat.add_lt_add_left (lt_R hp) _, bw_R A D hl r, (fw_R A D hl r).symm⟩

theorem stays : (m k : Nat) → k + m ≤ D.length → (p : Nat) → p < (lev A D k).length →
    (∀ i q, k ≤ i → i < k + m → fw A D k p ≠ (A.length + i, q)) →
    ∃ p', p' < (lev A D (k + m)).length ∧ bw A D (k + m) p' = bw A D k p ∧ fw A D (k + m) p' = fw A D k p
  | 0, _, _, p, hp, _ => ⟨p, hp, rfl, rfl⟩
  | m + 1, k, hkm, p, hp, hne =>
    match stays m k (Nat.le_of_succ_le hkm) p hp (fun i q a b => hne i q a (Nat.lt_succ_of_lt b)) with
    | ⟨p1, h1, b1, f1⟩ =>
      match stay hD (Nat.lt_of_succ_le hkm) h1 (fun q e => hne (k + m) q (Nat.le_add_right _ _)
          (Nat.lt_succ_self _) (by rw [← f1]; exact e)) with
      | ⟨p2, h2, b2, f2⟩ => ⟨p2, h2, b2.trans b1, f2.trans f1⟩

end F

end TP

end Found

#print axioms Found.TP.fw_res
#print axioms Found.TP.tgtW_bw
#print axioms Found.TP.birth
#print axioms Found.TP.stays
#print axioms Found.TP.tgtW_src
#print axioms Found.TP.tgtW_box
#print axioms Found.TP.fw_res'
#print axioms Found.TP.stay
