/-
  T193 (topological), part 18. found/Top18 — facts about the wires of a
  typed layer list, level by level:
  * the wire at a position of level k is an output port, started before
    level k; positions at one level are different wires; labels match;
  * the wire at a position of level k ends at the input port fw k p (a box
    at a later level, or an output point), whose incoming wire is again the
    wire at that position;
  * a wire is present at every level between its start and its end.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top17

namespace Found

namespace TP

open DetChain LibRing SD

variable {S : Sig}

theorem split3 (p a d : Nat) : p < a ∨ (∃ q, q < d ∧ p = a + q) ∨ (∃ r, p = a + d + r) :=
  match Nat.lt_or_ge p a with
  | .inl h => .inl h
  | .inr h => match Nat.lt_or_ge p (a + d) with
    | .inl h2 => .inr (.inl ⟨p - a, Nat.lt_of_add_lt_add_left (by rw [subD a p h]; exact h2), (subD a p h).symm⟩)
    | .inr h2 => .inr (.inr ⟨p - (a + d), (subD _ p h2).symm⟩)

theorem lt3 {p a d r : Nat} (h : p < a) : p < a + d + r :=
  Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem nlt3 {a d r : Nat} : ¬ a + d + r < a :=
  Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem addLC2 : (a : Nat) → {b c : Nat} → a + b = a + c → b = c
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, _, _, h => addLC2 a (Nat.succ.inj (by rw [← Nat.succ_add, ← Nat.succ_add]; exact h))

/-- output ports of the column drawing of A, D -/
def OP (A : Ob) (D : List (Ly S)) (e : Nat × Nat) : Prop :=
  (e.1 < A.length ∧ e.2 = 0) ∨ ∃ j l, lget D j = some l ∧ e.1 = A.length + j ∧ e.2 < (S.cod l.g).length

section L

variable {A B : Ob} {D : List (Ly S)} (hD : DTy D A B)
include hD

theorem len_in {k : Nat} {l : Ly S} (hl : lget D k = some l) :
    (lev A D k).length = l.L.length + (S.dom l.g).length + l.R.length := by
  rw [lev_in hD k hl, lenA, lenA]

omit hD in
theorem len_out {k : Nat} {l : Ly S} (hl : lget D k = some l) :
    (lev A D (k + 1)).length = l.L.length + (S.cod l.g).length + l.R.length := by
  rw [lev_out A D k hl, lenA, lenA]

omit hD in
theorem lt_R {a d r R : Nat} (h : a + d + r < a + d + R) : r < R := Nat.lt_of_add_lt_add_left h

theorem bw_op : (k : Nat) → k ≤ D.length → (p : Nat) → p < (lev A D k).length →
    OP A D (bw A D k p) ∧ (bw A D k p).1 < A.length + k
  | 0, _, p, hp => ⟨.inl ⟨hp, rfl⟩, hp⟩
  | k + 1, hk, p, hp =>
    match lget_lt D k hk with
    | ⟨l, hl⟩ => by
      rw [len_out hl] at hp
      match split3 p l.L.length (S.cod l.g).length with
      | .inl h =>
        rw [bw_L A D hl h]
        have ih := bw_op k (Nat.le_of_lt hk) p (by rw [len_in hD hl]; exact lt3 h)
        exact ⟨ih.1, Nat.lt_succ_of_lt ih.2⟩
      | .inr (.inl ⟨q, hq, e⟩) =>
        rw [e, bw_O A D hl hq]
        exact ⟨.inr ⟨k, l, hl, rfl, hq⟩, Nat.lt_succ_self _⟩
      | .inr (.inr ⟨r, e⟩) =>
        rw [e] at hp ⊢
        rw [bw_R A D hl r]
        have ih := bw_op k (Nat.le_of_lt hk) _ (by rw [len_in hD hl]; exact Nat.add_lt_add_left (lt_R hp) _)
        exact ⟨ih.1, Nat.lt_succ_of_lt ih.2⟩

theorem ne_L_O {k : Nat} {p q : Nat} (hk : k ≤ D.length) (hp : p < (lev A D k).length) :
    bw A D k p ≠ (A.length + k, q) := fun e => by
  have := (bw_op hD k hk p hp).2
  rw [e] at this; exact Nat.lt_irrefl _ this

/-- different positions of one level carry different wires -/
theorem bw_inj : (k : Nat) → k ≤ D.length → (p p' : Nat) → p < (lev A D k).length → p' < (lev A D k).length →
    bw A D k p = bw A D k p' → p = p'
  | 0, _, _, _, _, _, e => congrArg Prod.fst e
  | k + 1, hk, p, p', hp, hp', e =>
    match lget_lt D k hk with
    | ⟨l, hl⟩ => by
      rw [len_out hl] at hp hp'
      have hlk := len_in hD hl
      have bnd : ∀ x, x < l.L.length → x < (lev A D k).length := fun x h => by
        rw [hlk]; exact lt3 h
      have bndR : ∀ r, l.L.length + (S.cod l.g).length + r < l.L.length + (S.cod l.g).length + l.R.length →
          l.L.length + (S.dom l.g).length + r < (lev A D k).length := fun r h => by
        rw [hlk]; exact Nat.add_lt_add_left (lt_R h) _
      have kk := Nat.le_of_lt hk
      match split3 p l.L.length (S.cod l.g).length, split3 p' l.L.length (S.cod l.g).length with
      | .inl h, .inl h' =>
        rw [bw_L A D hl h, bw_L A D hl h'] at e
        exact bw_inj k kk p p' (bnd p h) (bnd p' h') e
      | .inl h, .inr (.inl ⟨q, _, e'⟩) =>
        rw [bw_L A D hl h, e', bw_O A D hl ‹_›] at e
        exact absurd e (ne_L_O hD kk (bnd p h))
      | .inl h, .inr (.inr ⟨r, e'⟩) =>
        rw [e'] at hp'
        rw [bw_L A D hl h, e', bw_R A D hl r] at e
        have := bw_inj k kk _ _ (bnd p h) (bndR r hp') e
        exact absurd h (by rw [this]; exact nlt3)
      | .inr (.inl ⟨q, _, e1⟩), .inl h' =>
        rw [bw_L A D hl h', e1, bw_O A D hl ‹_›] at e
        exact absurd e.symm (ne_L_O hD kk (bnd p' h'))
      | .inr (.inl ⟨q, hq, e1⟩), .inr (.inl ⟨q', hq', e2⟩) =>
        rw [e1, e2, bw_O A D hl hq, bw_O A D hl hq'] at e
        rw [e1, e2, show q = q' from congrArg Prod.snd e]
      | .inr (.inl ⟨q, hq, e1⟩), .inr (.inr ⟨r, e2⟩) =>
        rw [e2] at hp'
        rw [e1, e2, bw_O A D hl hq, bw_R A D hl r] at e
        exact absurd e.symm (ne_L_O hD kk (bndR r hp'))
      | .inr (.inr ⟨r, e1⟩), .inl h' =>
        rw [e1] at hp
        rw [e1, bw_L A D hl h', bw_R A D hl r] at e
        have := bw_inj k kk _ _ (bndR r hp) (bnd p' h') e
        exact absurd h' (by rw [← this]; exact nlt3)
      | .inr (.inr ⟨r, e1⟩), .inr (.inl ⟨q, hq, e2⟩) =>
        rw [e1] at hp
        rw [e1, e2, bw_O A D hl hq, bw_R A D hl r] at e
        exact absurd e (ne_L_O hD kk (bndR r hp))
      | .inr (.inr ⟨r, e1⟩), .inr (.inr ⟨r', e2⟩) =>
        rw [e1] at hp; rw [e2] at hp'
        rw [e1, e2, bw_R A D hl r, bw_R A D hl r'] at e
        have := bw_inj k kk _ _ (bndR r hp) (bndR r' hp') e
        rw [e1, e2, addLC2 _ this]

/-- the label of the wire at a position is the letter of the level there -/
theorem bw_lab : (k : Nat) → k ≤ D.length → (p : Nat) → p < (lev A D k).length →
    outLab (ckind A D (bw A D k p).1) (bw A D k p).2 = getD (lev A D k) p
  | 0, _, p, hp => by
    show outLab (ckind A D p) 0 = getD A p
    rw [ckind_src A D hp]; rfl
  | k + 1, hk, p, hp =>
    match lget_lt D k hk with
    | ⟨l, hl⟩ => by
      rw [len_out hl] at hp
      rw [lev_out A D k hl]
      have kk := Nat.le_of_lt hk
      have hlk := len_in hD hl
      match split3 p l.L.length (S.cod l.g).length with
      | .inl h =>
        rw [bw_L A D hl h, bw_lab k kk p (by rw [hlk]; exact lt3 h), lev_in hD k hl,
          getD_l (l.L ++ S.dom l.g) l.R p (by rw [lenA]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)),
          getD_l (l.L ++ S.cod l.g) l.R p (by rw [lenA]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)),
          getD_l l.L (S.dom l.g) p h, getD_l l.L (S.cod l.g) p h]
      | .inr (.inl ⟨q, hq, e⟩) =>
        rw [e, bw_O A D hl hq, ckind_box A D hl]
        show getD (S.cod l.g) q = _
        rw [getD_l _ _ _ (by rw [lenA]; exact Nat.add_lt_add_left hq _), getD_r]
      | .inr (.inr ⟨r, e⟩) =>
        rw [e] at hp ⊢
        rw [bw_R A D hl r, bw_lab k kk _ (by rw [hlk]; exact Nat.add_lt_add_left (lt_R hp) _), lev_in hD k hl]
        rw [show l.L.length + (S.dom l.g).length = (l.L ++ S.dom l.g).length from (lenA _ _).symm,
          show l.L.length + (S.cod l.g).length = (l.L ++ S.cod l.g).length from (lenA _ _).symm, getD_r, getD_r]

end L

end TP

end Found

#print axioms Found.TP.split3
#print axioms Found.TP.bw_op
#print axioms Found.TP.bw_inj
#print axioms Found.TP.bw_lab
#print axioms Found.TP.lt3
#print axioms Found.TP.nlt3
#print axioms Found.TP.addLC2
#print axioms Found.TP.len_in
#print axioms Found.TP.len_out
#print axioms Found.TP.lt_R
#print axioms Found.TP.ne_L_O
