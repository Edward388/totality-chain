/-
  lib/AWEZGen.lean — T46 shared library: Alexander–Whitney after Eilenberg–Zilber for any bicochain
  (agent1 SC S4e, Künneth). G a b is any function of a front simplex a of X and a back simplex b of Y,
  normalized in a. For a shuffle walk of type (P, Q):
    aw_ez_gen       Σ_(w shuffle) c(w) G(p1 front_P(walk w), p2 back_P(walk w)) = c(idw) G(a, b)
    front_deg_gt    for P < k: the first k + 1 vertices of a walk project in X to a degenerate simplex
    back_deg_lt     for k < P: the vertices from k on project in Y to a degenerate simplex
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AWEZ

namespace LibAWEZGen
open DetChain LibRing LibSum SimpCup SimpCob LibNormCochain LibShufPath LibAWEZ

variable (pr : Nat → Nat → Nat) (p1 p2 : Nat → Nat) (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)

variable {R : Type} (K : CRing R)

include hp1 hp2 in
/-- **AW after EZ for any bicochain normalized in its first argument.** -/
theorem aw_ez_gen (p q : Nat) (c : List Bool → R) (G : List Nat → List Nat → R)
    (hG : ∀ a b, Deg a → G a b = K.zero)
    (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (ha : a.length = p) (hb : b.length = q) :
    sum (toSemi K) (fun w => K.mul (c w) (G (((walk pr (x :: a) (y :: b) w).take (p + 1)).map p1)
        (((walk pr (x :: a) (y :: b) w).drop p).map p2))) (sh (p + q) p)
      = K.mul (c (idw p q)) (G (x :: a) (y :: b)) := by
  rw [sum_sh_one K p q _ (fun w hs hne => by
    show K.mul (c w) (G _ _) = K.zero
    rw [hG _ _ (front_deg pr p1 hp1 hs x a y b ha hb hne)]; lib_ring)]
  show K.mul (c (idw p q)) (G (((walk pr (x :: a) (y :: b) (idw p q)).take (p + 1)).map p1)
      (((walk pr (x :: a) (y :: b) (idw p q)).drop p).map p2)) = _
  rw [walk_front_id pr p1 hp1 p x a y b q ha, walk_back_id pr p2 hp2 p x a y b q ha hb]

include hp1 in
/-- pigeonhole in X: past P steps the front face repeats a vertex. -/
theorem front_deg_gt : ∀ {p q : Nat} {w : List Bool}, Shuf p q w → ∀ (x : Nat) (a : List Nat) (y : Nat) (b : List Nat),
    a.length = p → b.length = q → ∀ k, p < k → k ≤ p + q → Deg (((walk pr (x :: a) (y :: b) w).take (k + 1)).map p1)
  | _, _, _, Shuf.nil, _, _, _, _, _, _, _, hk, hk2 => absurd (Nat.lt_of_lt_of_le hk hk2) (Nat.lt_irrefl 0)
  | _, _, _, Shuf.t (p := p) (q := q) (w := w) hs, x, a, y, b, ha, hb, k, hk, hk2 => by
    cases a with
    | nil => exact nomatch ha
    | cons x' a' =>
      cases k with
      | zero => exact absurd hk (Nat.not_lt_zero _)
      | succ k =>
        show Deg (p1 (pr x y) :: ((walk pr (x' :: a') (y :: b) w).take (k + 1)).map p1)
        have hk3 : k + 1 ≤ p + q + 1 := by rw [← succ_add' p q]; exact hk2
        exact Deg.cons _ (front_deg_gt hs x' a' y b (Nat.succ.inj ha) hb k (Nat.lt_of_succ_lt_succ hk) (Nat.le_of_succ_le_succ hk3))
  | _, _, _, Shuf.f (p := p) (q := q) (w := w) _, x, a, y, b, _, hb, k, hk, _ => by
    cases b with
    | nil => exact nomatch hb
    | cons y' b' =>
      cases k with
      | zero => exact absurd hk (Nat.not_lt_zero _)
      | succ k =>
        obtain ⟨t, ht⟩ := walk_head pr x a y' b' w
        show Deg (((pr x y :: walk pr (x :: a) (y' :: b') w).take (k + 1 + 1)).map p1)
        rw [ht]
        show Deg (p1 (pr x y) :: p1 (pr x y') :: (t.take k).map p1)
        rw [hp1, hp1]
        exact Deg.here x _

include hp2 in
/-- pigeonhole in Y: before step P the back face repeats a vertex. -/
theorem back_deg_lt : ∀ {p q : Nat} {w : List Bool}, Shuf p q w → ∀ (x : Nat) (a : List Nat) (y : Nat) (b : List Nat),
    a.length = p → b.length = q → ∀ k, k < p → Deg (((walk pr (x :: a) (y :: b) w).drop k).map p2)
  | _, _, _, Shuf.nil, _, _, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, _, _, Shuf.t (p := p) (q := q) (w := w) hs, x, a, y, b, ha, hb, k, hk => by
    cases a with
    | nil => exact nomatch ha
    | cons x' a' =>
      cases k with
      | zero =>
        obtain ⟨t, ht⟩ := walk_head pr x' a' y b w
        show Deg ((pr x y :: walk pr (x' :: a') (y :: b) w).map p2)
        rw [ht]
        show Deg (p2 (pr x y) :: p2 (pr x' y) :: t.map p2)
        rw [hp2, hp2]
        exact Deg.here y _
      | succ k =>
        show Deg (((walk pr (x' :: a') (y :: b) w).drop k).map p2)
        exact back_deg_lt hs x' a' y b (Nat.succ.inj ha) hb k (Nat.lt_of_succ_lt_succ hk)
  | _, _, _, Shuf.f (p := p) (q := q) (w := w) hs, x, a, y, b, ha, hb, k, hk => by
    cases b with
    | nil => exact nomatch hb
    | cons y' b' =>
      cases k with
      | zero =>
        show Deg ((pr x y :: walk pr (x :: a) (y' :: b') w).map p2)
        exact Deg.cons _ (back_deg_lt hs x a y' b' ha (Nat.succ.inj hb) 0 hk)
      | succ k =>
        show Deg (((walk pr (x :: a) (y' :: b') w).drop k).map p2)
        exact back_deg_lt hs x a y' b' ha (Nat.succ.inj hb) k (Nat.lt_of_succ_lt hk)

end LibAWEZGen

#print axioms LibAWEZGen.aw_ez_gen
#print axioms LibAWEZGen.front_deg_gt
#print axioms LibAWEZGen.back_deg_lt
