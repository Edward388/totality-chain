/-
  T193 (topological), part 21. found/Top21 — heights and lives of the wires
  of a column drawing: with s0 below every box height, s1 above, the box
  heights increasing, a wire born at level b and ending at level t
  (s0 / h (b - 1) and h t / s1) is present at every level between, and the
  comparisons of heights with levels are the comparisons of the levels.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top20

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-- heights: s0 < boxes (increasing) < s1 -/
structure HH (N : Nat) (s0 s1 : F.K) (h : Nat → F.K) : Prop where
  s01 : F.lt s0 s1
  lo : ∀ j, j < N → F.lt s0 (h j)
  hi : ∀ j, j < N → F.lt (h j) s1
  mono : ∀ i j, i < j → j < N → F.lt (h i) (h j)

/-- the height where wires of level b start, and where wires of level t end -/
def Hlo (s0 : F.K) (h : Nat → F.K) : Nat → F.K
  | 0 => s0
  | b + 1 => h b

def Hhi (N : Nat) (s1 : F.K) (h : Nat → F.K) (t : Nat) : F.K :=
  match Nat.decLt t N with
  | isTrue _ => h t
  | isFalse _ => s1

section H

variable {N : Nat} {s0 s1 : F.K} {h : Nat → F.K} (hh : HH N s0 s1 h)
include hh

omit hh in
theorem Hhi_lt {t : Nat} (ht : t < N) : Hhi N s1 h t = h t := by
  unfold Hhi
  match Nat.decLt t N with
  | isTrue _ => rfl
  | isFalse h' => exact absurd ht h'

omit hh in
theorem Hhi_N : Hhi N s1 h N = s1 := by
  unfold Hhi
  match Nat.decLt N N with
  | isTrue h' => exact absurd h' (Nat.lt_irrefl _)
  | isFalse _ => rfl

theorem mono_le {i j : Nat} (hij : i ≤ j) (hj : j < N) : le F (h i) (h j) :=
  match Nat.lt_or_ge i j with
  | .inl l => .inl (hh.mono i j l hj)
  | .inr g => .inr (by rw [Nat.le_antisymm hij g])

/-- a box height above the start of level b means b is at most that box -/
theorem lo_box {b j : Nat} (hb : b ≤ N) (h1 : F.lt (Hlo s0 h b) (h j)) : b ≤ j :=
  match b, hb, h1 with
  | 0, _, _ => Nat.zero_le _
  | b + 1, hb, h1 => match Nat.lt_or_ge b j with
    | .inl l => Nat.succ_le_of_lt l
    | .inr g => absurd (lt_of_le_of_lt F (mono_le hh g (Nat.lt_of_succ_le hb)) h1) (F.irr _)

theorem box_hi {j t : Nat} (ht : t ≤ N) (hj : j < N) (h1 : F.lt (h j) (Hhi N s1 h t)) : j < t :=
  match Nat.lt_or_ge t N with
  | .inl tl => by
    rw [Hhi_lt tl] at h1
    exact match Nat.lt_or_ge j t with
    | .inl l => l
    | .inr g => absurd (lt_of_le_of_lt F (mono_le hh g hj) h1) (F.irr _)
  | .inr tg => by rw [Nat.le_antisymm ht tg]; exact hj

theorem lo_hi {b t : Nat} (hb : b ≤ N) (ht : t ≤ N) (h1 : F.lt (Hlo s0 h b) (Hhi N s1 h t)) : b ≤ t :=
  match b, hb, h1 with
  | 0, _, _ => Nat.zero_le _
  | _ + 1, hb, h1 => Nat.succ_le_of_lt (box_hi hh ht (Nat.lt_of_succ_le hb) h1)

theorem box_lo {b j : Nat} (hj : j < N) (hbj : b ≤ j) : F.lt (Hlo s0 h b) (h j) :=
  match b, hbj with
  | 0, _ => hh.lo j hj
  | b + 1, hbj => hh.mono b j (Nat.lt_of_succ_le hbj) hj

theorem hi_box {j t : Nat} (ht : t ≤ N) (hjt : j < t) : F.lt (h j) (Hhi N s1 h t) :=
  match Nat.lt_or_ge t N with
  | .inl tl => by rw [Hhi_lt tl]; exact hh.mono j t hjt tl
  | .inr tg => by
    rw [Nat.le_antisymm ht tg, Hhi_N]
    exact hh.hi j (by rw [← Nat.le_antisymm ht tg]; exact hjt)

theorem lo_lt_hi {b t : Nat} (ht : t ≤ N) (hbt : b ≤ t) : F.lt (Hlo s0 h b) (Hhi N s1 h t) :=
  match b, hbt with
  | 0, _ => match Nat.lt_or_ge t N with
    | .inl tl => by rw [Hhi_lt tl]; exact hh.lo t tl
    | .inr tg => by rw [Nat.le_antisymm ht tg, Hhi_N]; exact hh.s01
  | b + 1, hbt => hi_box hh ht (Nat.lt_of_succ_le hbt)

theorem s0_le {b : Nat} (hb : b ≤ N) : le F s0 (Hlo s0 h b) :=
  match b, hb with
  | 0, _ => .inr rfl
  | b + 1, hb => .inl (hh.lo b (Nat.lt_of_succ_le hb))

theorem le_s1 {t : Nat} (ht : t ≤ N) : le F (Hhi N s1 h t) s1 :=
  match Nat.lt_or_ge t N with
  | .inl tl => by rw [Hhi_lt tl]; exact .inl (hh.hi t tl)
  | .inr tg => by rw [Nat.le_antisymm ht tg, Hhi_N]; exact .inr rfl

end H

/-! ## lives of wires -/

/-- the wire e is born at level b and ends at level t -/
structure Life (A : Ob) (D : List (Ly S)) (s0 s1 : F.K) (h : Nat → F.K) (ξ : Nat × Nat → F.K) (lo hi : Nat → F.K)
    (e : Nat × Nat) (b t : Nat) : Prop where
  bt : b ≤ t
  tN : t ≤ D.length
  pyl : (col A D s0 s1 h ξ lo hi).py e.1 = Hlo s0 h b
  pyh : (col A D s0 s1 h ξ lo hi).py (hiN (col A D s0 s1 h ξ lo hi) e) = Hhi D.length s1 h t
  pres : ∀ k, b ≤ k → k ≤ t → ∃ p, p < (lev A D k).length ∧ bw A D k p = e ∧ fw A D k p = tgtW A D e
  endk : ∀ k q, k < t → tgtW A D e ≠ (A.length + k, q)

theorem op_bw {A : Ob} {D : List (Ly S)} {e : Nat × Nat} (he : OP A D e) :
    ∃ b p, b ≤ D.length ∧ p < (lev A D b).length ∧ bw A D b p = e :=
  match birth he with
  | .inl ⟨_, _, e1, hp⟩ => ⟨0, e.1, Nat.zero_le _, hp, e1⟩
  | .inr ⟨j, _, hl, _, _, e1, hp⟩ => ⟨j + 1, _, Nat.succ_le_of_lt (lget_some_lt D j hl), hp, e1⟩

theorem life {A B : Ob} {D : List (Ly S)} (hD : DTy D A B) (s0 s1 : F.K) (h : Nat → F.K) (ξ : Nat × Nat → F.K)
    (lo hi : Nat → F.K) {e : Nat × Nat} (he : OP A D e) : ∃ b t, Life A D s0 s1 h ξ lo hi e b t := by
  have hb : ∃ b p, b ≤ D.length ∧ p < (lev A D b).length ∧ bw A D b p = e ∧
      (col A D s0 s1 h ξ lo hi).py e.1 = Hlo s0 h b :=
    match birth he with
    | .inl ⟨h1, _, e1, hp⟩ => ⟨0, e.1, Nat.zero_le _, hp, e1, py_src A D s0 s1 h ξ lo hi h1⟩
    | .inr ⟨j, l, hl, e2, _, e1, hp⟩ => ⟨j + 1, _, Nat.succ_le_of_lt (lget_some_lt D j hl), hp, e1, by
        rw [e2, py_box A D s0 s1 h ξ lo hi hl]; rfl⟩
  match hb with
  | ⟨b, p, hbN, hp, eb, pyl⟩ =>
    have tw : tgtW A D e = fw A D b p := by rw [← eb]; exact tgtW_bw hD b hbN p hp
    have hiE : hiN (col A D s0 s1 h ξ lo hi) e = (fw A D b p).1 := by
      show (tgtW A D e).1 = _; rw [tw]
    match fw_res' hD hbN hp with
    | .inl ⟨j, l, q, hl, hbj, _, ef, _⟩ =>
      have hjN := lget_some_lt D j hl
      have notk : ∀ k q', k < j → tgtW A D e ≠ (A.length + k, q') := fun k q' hk e2 => by
        rw [tw, ef] at e2
        exact Nat.lt_irrefl _ (by
          have := congrArg Prod.fst e2
          have a2 : A.length + j = A.length + k := this
          rw [addLC2 _ a2] at hk; exact hk)
      exact ⟨b, j, ⟨hbj, Nat.le_of_lt hjN, pyl, by rw [hiE, ef, py_box A D s0 s1 h ξ lo hi hl, Hhi_lt hjN],
        fun k hk1 hk2 => by
          have st := stays hD (k - b) b (by rw [subD b k hk1]; exact Nat.le_trans hk2 (Nat.le_of_lt hjN)) p hp
            (fun i q' a c => by rw [← tw]; exact notk i q' (Nat.lt_of_lt_of_le (by rw [subD b k hk1] at c; exact c) hk2))
          rw [subD b k hk1] at st
          match st with
          | ⟨p', h1, h2, h3⟩ => exact ⟨p', h1, by rw [h2, eb], by rw [h3, tw]⟩,
        notk⟩⟩
    | .inr ⟨s, _, ef, _⟩ =>
      have notk : ∀ k q', k < D.length → tgtW A D e ≠ (A.length + k, q') := fun k q' hk e2 => by
        rw [tw, ef] at e2
        have a2 : A.length + D.length + s = A.length + k := congrArg Prod.fst e2
        rw [Nat.add_assoc] at a2
        have := addLC2 _ a2
        rw [← this] at hk
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hk)
      exact ⟨b, D.length, ⟨hbN, Nat.le_refl _, pyl, by rw [hiE, ef, py_snk, Hhi_N],
        fun k hk1 hk2 => by
          have st := stays hD (k - b) b (by rw [subD b k hk1]; exact hk2) p hp
            (fun i q' a c => by rw [← tw]; exact notk i q' (Nat.lt_of_lt_of_le (by rw [subD b k hk1] at c; exact c) hk2))
          rw [subD b k hk1] at st
          match st with
          | ⟨p', h1, h2, h3⟩ => exact ⟨p', h1, by rw [h2, eb], by rw [h3, tw]⟩,
        notk⟩⟩

end TP

end Found

#print axioms Found.TP.lo_box
#print axioms Found.TP.lo_hi
#print axioms Found.TP.lo_lt_hi
#print axioms Found.TP.life
#print axioms Found.TP.Hhi_lt
#print axioms Found.TP.Hhi_N
#print axioms Found.TP.mono_le
#print axioms Found.TP.box_hi
#print axioms Found.TP.box_lo
#print axioms Found.TP.hi_box
#print axioms Found.TP.s0_le
#print axioms Found.TP.le_s1
#print axioms Found.TP.op_bw
