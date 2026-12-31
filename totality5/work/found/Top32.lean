/-
  T193 (topological), part 32. found/Top32 — if x-data are good for D and
  the bar of the first box of the interchange ends left of where the bar of
  the second begins, the carried x-data are good for the interchanged D'.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top31

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

theorem ltR {p a b : Nat} (h : p < a) : p < a + b := Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
theorem ltM {a q b c : Nat} (h : q < b) : a + q < a + b + c := ltR (Nat.add_lt_add_left h a)
theorem ass3 (a b c d : Nat) : a + b + c + d = a + b + (c + d) := Nat.add_assoc _ _ _
theorem ass4 (a b c d e : Nat) : a + b + c + d + e = a + b + (c + d + e) := by
  rw [Nat.add_assoc (a + b + c), Nat.add_assoc (a + b), Nat.add_assoc c]

section I

variable {A B : Ob} (P : List (Ly S)) (X M Y : Ob) (g1 g2 : S.G) (T : List (Ly S))
  (hD : DTy (P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T) A B)

local notation "DL" => P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T
local notation "DR" => P ++ ly2' X M Y g1 g2 :: ly1' X M Y g1 g2 :: T
local notation "SS" => A.length + P.length

include hD

theorem lv_i : (lev A DL P.length).length = X.length + (S.dom g1).length + (M.length + (S.dom g2).length + Y.length) := by
  rw [len_in hD (gL1 P X M Y g1 g2 T)]; show X.length + (S.dom g1).length + (M ++ S.dom g2 ++ Y).length = _; rw [len3]

omit hD in
theorem lv_i2 : (lev A DL (P.length + 2)).length = X.length + (S.cod g1).length + M.length + (S.cod g2).length + Y.length := by
  show (lev A DL (P.length + 1 + 1)).length = _
  rw [len_out (gL2 P X M Y g1 g2 T)]; show (X ++ S.cod g1 ++ M).length + _ + _ = _; rw [len3]; rfl

omit hD in
theorem lvR_i1 : (lev A DR (P.length + 1)).length = X.length + (S.dom g1).length + M.length + (S.cod g2).length + Y.length := by
  rw [len_out (gR2 P X M Y g1 g2 T)]; show (X ++ S.dom g1 ++ M).length + _ + _ = _; rw [len3]; rfl

omit hD in
theorem iN : P.length ≤ (DL).length := Nat.le_trans (Nat.le_add_right _ 2) (lenN P X M Y g1 g2 T)

/-- level-i wires of D are not the exchanged boxes -/
theorem fix_i (p : Nat) (hp : p < (lev A DL P.length).length) : tw SS (bw A DL P.length p) = bw A DL P.length p := by
  unfold tw; rw [tau_lt (bw_op hD _ (iN P X M Y g1 g2 T) p hp).2]

omit hD in
theorem KX {p : Nat} (hp : p < X.length) : bw A DL (P.length + 2) p = bw A DL P.length p := by
  show bw A DL (P.length + 1 + 1) p = _
  rw [bw_L A _ (gL2 P X M Y g1 g2 T) (show p < (X ++ S.cod g1 ++ M).length by rw [len3]; exact ltR (ltR hp)),
    bw_L A _ (gL1 P X M Y g1 g2 T) hp]

omit hD in
theorem KM1 (m' : Nat) : bw A DL (P.length + 1) (X.length + (S.cod g1).length + m') = bw A DL P.length (X.length + (S.dom g1).length + m') :=
  bw_R A _ (gL1 P X M Y g1 g2 T) m'

omit hD in
theorem KM {m' : Nat} (hm : m' < M.length) :
    bw A DL (P.length + 2) (X.length + (S.cod g1).length + m') = bw A DL P.length (X.length + (S.dom g1).length + m') := by
  show bw A DL (P.length + 1 + 1) _ = _
  rw [bw_L A _ (gL2 P X M Y g1 g2 T) (show X.length + (S.cod g1).length + m' < (X ++ S.cod g1 ++ M).length by
    rw [len3]; exact Nat.add_lt_add_left hm _), KM1]

omit hD in
theorem KO {q : Nat} (hq : q < (S.cod g2).length) :
    bw A DL (P.length + 2) (X.length + (S.cod g1).length + M.length + q) = (SS + 1, q) := by
  show bw A DL (P.length + 1 + 1) _ = _
  rw [show X.length + (S.cod g1).length + M.length + q = (ly2 X M Y g1 g2).L.length + q by
    show _ = (X ++ S.cod g1 ++ M).length + q; rw [len3]]
  exact bw_O A _ (gL2 P X M Y g1 g2 T) hq

omit hD in
theorem KY1 (r : Nat) : bw A DL (P.length + 1) (X.length + (S.cod g1).length + M.length + (S.dom g2).length + r) =
    bw A DL P.length (X.length + (S.dom g1).length + (M.length + (S.dom g2).length + r)) := by
  rw [ass4]; exact KM1 P X M Y g1 g2 T _

omit hD in
theorem VL {p : Nat} (hp : p < X.length + (S.dom g1).length + M.length) : bw A DR (P.length + 1) p = bw A DL P.length p := by
  rw [bw_L A _ (gR2 P X M Y g1 g2 T) (show p < (X ++ S.dom g1 ++ M).length by rw [len3]; exact hp),
    ← bw_lo P X M Y g1 g2 T _ (Nat.le_refl _)]

omit hD in
theorem VO {q : Nat} (hq : q < (S.cod g2).length) : bw A DR (P.length + 1) (X.length + (S.dom g1).length + M.length + q) = (SS, q) := by
  rw [show X.length + (S.dom g1).length + M.length + q = (ly2' X M Y g1 g2).L.length + q by
    show _ = (X ++ S.dom g1 ++ M).length + q; rw [len3]]
  exact bw_O A _ (gR2 P X M Y g1 g2 T) hq

omit hD in
theorem VR (r : Nat) : bw A DR (P.length + 1) (X.length + (S.dom g1).length + M.length + (S.cod g2).length + r) =
    bw A DL P.length (X.length + (S.dom g1).length + (M.length + (S.dom g2).length + r)) := by
  rw [show X.length + (S.dom g1).length + M.length + (S.cod g2).length + r =
    (ly2' X M Y g1 g2).L.length + (S.cod (ly2' X M Y g1 g2).g).length + r by
    show _ = (X ++ S.dom g1 ++ M).length + _ + r; rw [len3]; rfl, bw_R A _ (gR2 P X M Y g1 g2 T),
    ← bw_lo P X M Y g1 g2 T _ (Nat.le_refl _)]
  show bw A DL P.length ((X ++ S.dom g1 ++ M).length + (S.dom g2).length + r) = _
  rw [len3, ass4]

section G

variable {ξ : Nat × Nat → F.K} {lo hi : Nat → F.K} (g : Good A (P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T) ξ lo hi)
  (sep : F.lt (hi P.length) (lo (P.length + 1)))
include g sep

/-- the order at level i + 1 of D' -/
theorem inc_i1 {p p' : Nat} (hpp : p < p') (hp' : p' < (lev A DR (P.length + 1)).length) :
    F.lt (ξ (tw SS (bw A DR (P.length + 1) p))) (ξ (tw SS (bw A DR (P.length + 1) p'))) := by
  have l1 := gL1 P X M Y g1 g2 T
  have l2 := gL2 P X M Y g1 g2 T
  have hi2 : P.length + 2 ≤ (DL).length := lenN P X M Y g1 g2 T
  have iN' := iN P X M Y g1 g2 T
  have liL := lv_i P X M Y g1 g2 T hD
  have li2 := lv_i2 (A := A) P X M Y g1 g2 T
  rw [lvR_i1] at hp'
  have posL : ∀ p, p < X.length + (S.dom g1).length + M.length → p < (lev A DL P.length).length := fun p h => by
    rw [liL]; exact Nat.lt_of_lt_of_le h (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _)
  have posR : ∀ r, r < Y.length → X.length + (S.dom g1).length + (M.length + (S.dom g2).length + r) < (lev A DL P.length).length :=
    fun r hr => by rw [liL]; exact Nat.add_lt_add_left (Nat.add_lt_add_left hr _) _
  have pos2 : ∀ q, q < (S.cod g2).length → X.length + (S.cod g1).length + M.length + q < (lev A DL (P.length + 2)).length :=
    fun q hq => by rw [li2]; exact ltR (Nat.add_lt_add_left hq _)
  have bL : ∀ p, p < X.length + (S.dom g1).length + M.length → tw SS (bw A DR (P.length + 1) p) = bw A DL P.length p := fun p h => by
    rw [VL P X M Y g1 g2 T h, fix_i P X M Y g1 g2 T hD p (posL p h)]
  have bO : ∀ q, q < (S.cod g2).length → tw SS (bw A DR (P.length + 1) (X.length + (S.dom g1).length + M.length + q)) = (SS + 1, q) :=
    fun q hq => by rw [VO P X M Y g1 g2 T hq]; unfold tw; show (tau SS SS, q) = _; rw [tau_s]
  have bR : ∀ r, r < Y.length → tw SS (bw A DR (P.length + 1) (X.length + (S.dom g1).length + M.length + (S.cod g2).length + r)) =
      bw A DL P.length (X.length + (S.dom g1).length + (M.length + (S.dom g2).length + r)) := fun r hr => by
    rw [VR P X M Y g1 g2 T r, fix_i P X M Y g1 g2 T hD _ (posR r hr)]
  -- the outputs of the second box are left of the wires right of it
  have OR : ∀ q r, q < (S.cod g2).length → r < Y.length →
      F.lt (ξ (SS + 1, q)) (ξ (bw A DL P.length (X.length + (S.dom g1).length + (M.length + (S.dom g2).length + r)))) := fun q r hq hr => by
    have hR := g.R (P.length + 1) (ly2 X M Y g1 g2) r l2 hr
    have epos : (ly2 X M Y g1 g2).L.length + (S.dom (ly2 X M Y g1 g2).g).length + r =
        X.length + (S.cod g1).length + M.length + (S.dom g2).length + r := by
      show (X ++ S.cod g1 ++ M).length + _ + _ = _; rw [len3]; rfl
    rw [epos, KY1] at hR
    exact lt_of_le_of_lt F (g.outB (P.length + 1) (ly2 X M Y g1 g2) q l2 hq).2 hR
  match split3 p (X.length + (S.dom g1).length + M.length) (S.cod g2).length,
      split3 p' (X.length + (S.dom g1).length + M.length) (S.cod g2).length with
  | .inl h, .inl h' =>
    rw [bL p h, bL p' h']; exact g.inc _ p p' iN' hpp (posL p' h')
  | .inl h, .inr (.inl ⟨q', hq', e'⟩) =>
    rw [bL p h, e', bO q' hq']
    match split3 p X.length (S.dom g1).length with
    | .inl h1 =>
      rw [← KX P X M Y g1 g2 T h1, ← KO P X M Y g1 g2 T hq']
      exact g.inc _ _ _ hi2 (ltR (ltR (ltR h1))) (pos2 q' hq')
    | .inr (.inl ⟨q1, hq1, e1⟩) =>
      rw [e1]
      exact lt_of_le_of_lt F (g.inB _ (ly1 X M Y g1 g2) q1 l1 hq1).2 (lt_of_lt_of_le F sep (g.outB _ (ly2 X M Y g1 g2) q' l2 hq').1)
    | .inr (.inr ⟨m', e1⟩) =>
      have hm : m' < M.length := by rw [e1] at h; exact Nat.lt_of_add_lt_add_left h
      rw [e1, ← KM P X M Y g1 g2 T hm, ← KO P X M Y g1 g2 T hq']
      exact g.inc _ _ _ hi2 (ltR (Nat.add_lt_add_left hm _)) (pos2 q' hq')
  | .inl h, .inr (.inr ⟨r', e'⟩) =>
    have hr' : r' < Y.length := by rw [e'] at hp'; exact lt_R hp'
    rw [bL p h, e', bR r' hr']
    exact g.inc _ _ _ iN' (Nat.lt_of_lt_of_le h (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _)) (posR r' hr')
  | .inr (.inl ⟨q, _, e⟩), .inl h' =>
    rw [e] at hpp; exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans hpp h')) (Nat.lt_irrefl _)
  | .inr (.inl ⟨q, hq, e⟩), .inr (.inl ⟨q', hq', e'⟩) =>
    rw [e, e', bO q hq, bO q' hq', ← KO P X M Y g1 g2 T hq, ← KO P X M Y g1 g2 T hq']
    rw [e, e'] at hpp
    exact g.inc _ _ _ hi2 (Nat.add_lt_add_left (Nat.lt_of_add_lt_add_left hpp) _) (pos2 q' hq')
  | .inr (.inl ⟨q, hq, e⟩), .inr (.inr ⟨r', e'⟩) =>
    have hr' : r' < Y.length := by rw [e'] at hp'; exact lt_R hp'
    rw [e, e', bO q hq, bR r' hr']
    exact OR q r' hq hr'
  | .inr (.inr ⟨r, e⟩), .inl h' =>
    rw [e] at hpp; exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.lt_trans hpp h')) (Nat.lt_irrefl _)
  | .inr (.inr ⟨r, e⟩), .inr (.inl ⟨q', hq', e'⟩) =>
    rw [e, e'] at hpp
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans hpp (Nat.add_lt_add_left hq' _))) (Nat.lt_irrefl _)
  | .inr (.inr ⟨r, e⟩), .inr (.inr ⟨r', e'⟩) =>
    have hr' : r' < Y.length := by rw [e'] at hp'; exact lt_R hp'
    have hrr : r < r' := by rw [e, e'] at hpp; exact Nat.lt_of_add_lt_add_left hpp
    rw [e, e', bR r (Nat.lt_trans hrr hr'), bR r' hr']
    exact g.inc _ _ _ iN' (Nat.add_lt_add_left (Nat.add_lt_add_left hrr _) _) (posR r' hr')

theorem good_istep : Good A DR (fun e => ξ (tw SS e)) (fun j => lo (tau P.length j)) (fun j => hi (tau P.length j)) := by
  have hDr := hDR P X M Y g1 g2 T hD
  have hN := lenN P X M Y g1 g2 T
  have eN := lenLR P X M Y g1 g2 T
  have l1 := gL1 P X M Y g1 g2 T
  have l2 := gL2 P X M Y g1 g2 T
  have r2 := gR2 P X M Y g1 g2 T
  have r1 := gR1 P X M Y g1 g2 T
  have iN' := iN P X M Y g1 g2 T
  have liL := lv_i P X M Y g1 g2 T hD
  have lowW : ∀ k p, k ≤ P.length → p < (lev A DR k).length → tw SS (bw A DR k p) = bw A DL k p := fun k p hk hp => by
    have hpL : p < (lev A DL k).length := by rw [lev_lo P X M Y g1 g2 T k hk]; exact hp
    rw [← bw_lo P X M Y g1 g2 T k hk]
    unfold tw
    rw [tau_lt (Nat.lt_of_lt_of_le (bw_op hD k (Nat.le_trans hk iN') p hpL).2 (Nat.add_le_add_left hk _))]
  have highW : ∀ k p, P.length + 2 ≤ k → k ≤ (DR).length → p < (lev A DR k).length → tw SS (bw A DR k p) = bw A DL k p :=
    fun k p hk hkN hp => by
      have e' := subD _ _ hk
      have hpL : p < (lev A DL k).length := by rw [lev_ge P X M Y g1 g2 T hk]; exact hp
      rw [← e'] at hkN hpL ⊢
      exact (bw_hi P X M Y g1 g2 T hD _ (by rw [eN]; exact hkN) p hpL).symm
  have rel : ∀ j l, lget DR j = some l → j ≠ P.length → j ≠ P.length + 1 →
      tau P.length j = j ∧ lget DL j = some l ∧ ∀ p, p < (lev A DR j).length → tw SS (bw A DR j p) = bw A DL j p := fun j l hl n1 n2 => by
    refine ⟨tau_o n1 n2, ?_, ?_⟩
    · match Nat.lt_or_ge j P.length with
      | .inl lt => rw [g_lo P X M Y g1 g2 T j lt]; exact hl
      | .inr ge =>
        have g2' : P.length + 2 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_ne ge (fun e => n1 e.symm))) (fun e => n2 e.symm))
        rw [← subD _ _ g2', g_hi P X M Y g1 g2 T, subD _ _ g2']; exact hl
    · intro p hp
      match Nat.lt_or_ge j P.length with
      | .inl lt => exact lowW j p (Nat.le_of_lt lt) hp
      | .inr ge =>
        have g2' : P.length + 2 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_ne ge (fun e => n1 e.symm))) (fun e => n2 e.symm))
        exact highW j p g2' (Nat.le_of_lt (lget_some_lt _ j hl)) hp
  have lenLev : ∀ j, j ≠ P.length + 1 → (lev A DR j).length = (lev A DL j).length := fun j n2 => by
    match Nat.lt_or_ge j (P.length + 1) with
    | .inl lt => rw [lev_lo P X M Y g1 g2 T j (Nat.le_of_lt_succ lt)]
    | .inr ge => rw [lev_ge P X M Y g1 g2 T (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne ge (fun e => n2 e.symm)))]
  refine ⟨fun k p p' hk hpp hp' => ?_, fun j l p hl hp => ?_, fun j l r hl hr => ?_, fun j l q hl hq => ?_,
    fun j l q hl hq => ?_, fun j l hl => ?_⟩
  · -- inc
    match Nat.decEq k (P.length + 1) with
    | isTrue e => subst e; exact inc_i1 P X M Y g1 g2 T hD g sep hpp hp'
    | isFalse ne =>
      match Nat.lt_or_ge k (P.length + 1) with
      | .inl lt =>
        rw [lowW k p (Nat.le_of_lt_succ lt) (Nat.lt_trans hpp hp'), lowW k p' (Nat.le_of_lt_succ lt) hp']
        exact g.inc k p p' (by rw [eN]; exact hk) hpp (by rw [← lenLev k ne]; exact hp')
      | .inr ge =>
        have g2' : P.length + 2 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne ge (fun e => ne e.symm))
        rw [highW k p g2' hk (Nat.lt_trans hpp hp'), highW k p' g2' hk hp']
        exact g.inc k p p' (by rw [eN]; exact hk) hpp (by rw [← lenLev k ne]; exact hp')
  · -- L
    show F.lt (ξ (tw SS (bw A DR j p))) (lo (tau P.length j))
    match Nat.decEq j P.length, Nat.decEq j (P.length + 1) with
    | isTrue e, _ =>
      subst e; rw [r2] at hl; cases hl
      rw [tau_s]
      have hp' : p < X.length + (S.dom g1).length + M.length := by
        have : p < (X ++ S.dom g1 ++ M).length := hp
        rw [len3] at this; exact this
      have hpL : p < (lev A DR P.length).length := by
        rw [← lev_lo P X M Y g1 g2 T _ (Nat.le_refl _), liL]
        exact Nat.lt_of_lt_of_le hp' (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _)
      rw [lowW _ p (Nat.le_refl _) hpL]
      match split3 p X.length (S.dom g1).length with
      | .inl h1 =>
        rw [← bw_L A _ l1 h1]
        exact g.L _ (ly2 X M Y g1 g2) p l2 (show p < (X ++ S.cod g1 ++ M).length by rw [len3]; exact ltR (ltR h1))
      | .inr (.inl ⟨q1, hq1, e1⟩) =>
        rw [e1]; exact lt_of_le_of_lt F (g.inB _ (ly1 X M Y g1 g2) q1 l1 hq1).2 sep
      | .inr (.inr ⟨m', e1⟩) =>
        have hm : m' < M.length := by rw [e1] at hp'; exact Nat.lt_of_add_lt_add_left hp'
        rw [e1, ← KM1 P X M Y g1 g2 T]
        exact g.L _ (ly2 X M Y g1 g2) _ l2 (show _ < (X ++ S.cod g1 ++ M).length by rw [len3]; exact Nat.add_lt_add_left hm _)
    | isFalse _, isTrue e =>
      subst e; rw [r1] at hl; cases hl
      rw [tau_s1]
      have hp' : p < X.length := hp
      rw [VL P X M Y g1 g2 T (ltR (ltR hp')), fix_i P X M Y g1 g2 T hD p (by rw [liL]; exact lt3 hp')]
      exact g.L _ (ly1 X M Y g1 g2) p l1 hp'
    | isFalse n1, isFalse n2 =>
      match rel j l hl n1 n2 with
      | ⟨et, hlL, hw⟩ =>
        rw [et, hw p (by rw [len_in hDr hl]; exact lt3 hp)]
        exact g.L j l p hlL hp
  · -- R
    show F.lt (hi (tau P.length j)) (ξ (tw SS (bw A DR j (l.L.length + (S.dom l.g).length + r))))
    match Nat.decEq j P.length, Nat.decEq j (P.length + 1) with
    | isTrue e, _ =>
      subst e; rw [r2] at hl; cases hl
      rw [tau_s]
      have hr' : r < Y.length := hr
      have epos : (ly2' X M Y g1 g2).L.length + (S.dom (ly2' X M Y g1 g2).g).length + r =
          X.length + (S.dom g1).length + (M.length + (S.dom g2).length + r) := by
        show (X ++ S.dom g1 ++ M).length + _ + r = _; rw [len3, ass4]; rfl
      have hpL : X.length + (S.dom g1).length + (M.length + (S.dom g2).length + r) < (lev A DR P.length).length := by
        rw [← lev_lo P X M Y g1 g2 T _ (Nat.le_refl _), liL]
        exact Nat.add_lt_add_left (Nat.add_lt_add_left hr' _) _
      rw [epos, lowW _ _ (Nat.le_refl _) hpL]
      have hR := g.R (P.length + 1) (ly2 X M Y g1 g2) r l2 hr'
      have epos2 : (ly2 X M Y g1 g2).L.length + (S.dom (ly2 X M Y g1 g2).g).length + r =
          X.length + (S.cod g1).length + M.length + (S.dom g2).length + r := by
        show (X ++ S.cod g1 ++ M).length + _ + _ = _; rw [len3]; rfl
      rw [epos2, KY1] at hR
      exact hR
    | isFalse _, isTrue e =>
      subst e; rw [r1] at hl; cases hl
      rw [tau_s1]
      have hr' : r < M.length + (S.cod g2).length + Y.length := by
        have : r < (M ++ S.cod g2 ++ Y).length := hr
        rw [len3] at this; exact this
      show F.lt (hi P.length) (ξ (tw SS (bw A DR (P.length + 1) (X.length + (S.dom g1).length + r))))
      match split3 r M.length (S.cod g2).length with
      | .inl h1 =>
        rw [VL P X M Y g1 g2 T (Nat.add_lt_add_left h1 _), fix_i P X M Y g1 g2 T hD _ (by
          rw [liL]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) _)]
        exact g.R _ (ly1 X M Y g1 g2) r l1 (show r < (M ++ S.dom g2 ++ Y).length by
          rw [len3]; exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      | .inr (.inl ⟨q, hq, e1⟩) =>
        rw [e1, ← Nat.add_assoc, VO P X M Y g1 g2 T hq]
        unfold tw; show F.lt _ (ξ (tau SS SS, q)); rw [tau_s]
        exact lt_of_lt_of_le F sep (g.outB _ (ly2 X M Y g1 g2) q l2 hq).1
      | .inr (.inr ⟨y', e1⟩) =>
        have hy : y' < Y.length := by rw [e1] at hr'; exact lt_R hr'
        rw [e1, show X.length + (S.dom g1).length + (M.length + (S.cod g2).length + y') =
          X.length + (S.dom g1).length + M.length + (S.cod g2).length + y' from (ass4 _ _ _ _ _).symm, VR,
          fix_i P X M Y g1 g2 T hD _ (by rw [liL]; exact Nat.add_lt_add_left (Nat.add_lt_add_left hy _) _)]
        exact g.R _ (ly1 X M Y g1 g2) _ l1 (show M.length + (S.dom g2).length + y' < (M ++ S.dom g2 ++ Y).length by
          rw [len3]; exact Nat.add_lt_add_left hy _)
    | isFalse n1, isFalse n2 =>
      match rel j l hl n1 n2 with
      | ⟨et, hlL, hw⟩ =>
        rw [et, hw _ (by rw [len_in hDr hl]; exact Nat.add_lt_add_left hr _)]
        exact g.R j l r hlL hr
  · -- inB
    match src_rel P X M Y g1 g2 T hD hl hq, lay_rel P X M Y g1 g2 T hl with
    | ⟨l0, hl0, eb⟩, ⟨l0', hl0', eg⟩ =>
      rw [hl0] at hl0'; cases hl0'
      show le F (lo (tau P.length j)) (ξ (tw SS (bw A DR j (l.L.length + q)))) ∧ le F (ξ (tw SS (bw A DR j (l.L.length + q)))) (hi (tau P.length j))
      rw [← eb]
      exact g.inB _ l0 q hl0 (by rw [eg]; exact hq)
  · -- outB
    match lay_rel P X M Y g1 g2 T hl with
    | ⟨l0, hl0, eg⟩ =>
      show le F (lo (tau P.length j)) (ξ (tw SS (A.length + j, q))) ∧ le F (ξ (tw SS (A.length + j, q))) (hi (tau P.length j))
      unfold tw
      show le F _ (ξ (tau (A.length + P.length) (A.length + j), q)) ∧ le F (ξ (tau (A.length + P.length) (A.length + j), q)) _
      rw [tau_add]
      exact g.outB _ l0 q hl0 (by rw [eg]; exact hq)
  · -- lh
    match lay_rel P X M Y g1 g2 T hl with
    | ⟨l0, hl0, _⟩ => exact g.lh _ l0 hl0

end G

end I

end TP

end Found

#print axioms Found.TP.KO
#print axioms Found.TP.VR
#print axioms Found.TP.inc_i1
#print axioms Found.TP.good_istep
#print axioms Found.TP.ltR
#print axioms Found.TP.ltM
#print axioms Found.TP.ass3
#print axioms Found.TP.ass4
#print axioms Found.TP.lv_i
#print axioms Found.TP.lv_i2
#print axioms Found.TP.lvR_i1
#print axioms Found.TP.iN
#print axioms Found.TP.fix_i
#print axioms Found.TP.KX
#print axioms Found.TP.KM1
#print axioms Found.TP.KM
#print axioms Found.TP.KY1
#print axioms Found.TP.VL
#print axioms Found.TP.VO
