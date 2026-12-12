/-
  lib/EZNormal.lean — T46 shared library: the Eilenberg–Zilber image of a normalized cochain is normalized in both
  arguments (agent1 SC S4e, Künneth). A shuffle walk through a degenerate front (or back) simplex repeats a vertex.
    walk_deg_a, walk_deg_b    Deg a → Deg (walk a b w),  Deg b → Deg (walk a b w)  for shuffles of the right type
    ez_normal_a, ez_normal_b  Normal θ → Deg a (resp. Deg b) → EZ^*θ (a, b) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ShufSign

namespace LibEZNormal
open DetChain LibRing LibSum SimpCup SimpCob LibNormCochain LibShufPath LibAWEZ LibShufSign

variable (pr : Nat → Nat → Nat)

theorem walk_deg_a : ∀ {p q : Nat} {w : List Bool}, Shuf p q w → ∀ (a b : List Nat),
    a.length = p + 1 → b.length = q + 1 → Deg a → Deg (walk pr a b w)
  | _, _, _, Shuf.nil, a, _, ha, _, hd => by
    have h2 : 2 ≤ a.length := deg_len hd
    rw [ha] at h2; exact absurd h2 (Nat.not_succ_le_self 1)
  | _, _, _, Shuf.t (p := p) (q := q) (w := w) hs, a, b, ha, hb, hd => by
    cases a with
    | nil => exact nomatch ha
    | cons x a' =>
      cases b with
      | nil => exact nomatch hb
      | cons y b' =>
        show Deg (pr x y :: walk pr a' (y :: b') w)
        cases hd with
        | here _ l =>
          obtain ⟨t, ht⟩ := walk_head pr x l y b' w
          rw [ht]; exact Deg.here _ t
        | cons _ hd' => exact Deg.cons _ (walk_deg_a hs a' (y :: b') (Nat.succ.inj ha) hb hd')
  | _, _, _, Shuf.f (p := p) (q := q) (w := w) hs, a, b, ha, hb, hd => by
    cases a with
    | nil => exact nomatch ha
    | cons x a' =>
      cases b with
      | nil => exact nomatch hb
      | cons y b' =>
        show Deg (pr x y :: walk pr (x :: a') b' w)
        exact Deg.cons _ (walk_deg_a hs (x :: a') b' ha (Nat.succ.inj hb) hd)

theorem walk_deg_b : ∀ {p q : Nat} {w : List Bool}, Shuf p q w → ∀ (a b : List Nat),
    a.length = p + 1 → b.length = q + 1 → Deg b → Deg (walk pr a b w)
  | _, _, _, Shuf.nil, _, b, _, hb, hd => by
    have h2 : 2 ≤ b.length := deg_len hd
    rw [hb] at h2; exact absurd h2 (Nat.not_succ_le_self 1)
  | _, _, _, Shuf.t (p := p) (q := q) (w := w) hs, a, b, ha, hb, hd => by
    cases a with
    | nil => exact nomatch ha
    | cons x a' =>
      cases b with
      | nil => exact nomatch hb
      | cons y b' =>
        show Deg (pr x y :: walk pr a' (y :: b') w)
        exact Deg.cons _ (walk_deg_b hs a' (y :: b') (Nat.succ.inj ha) hb hd)
  | _, _, _, Shuf.f (p := p) (q := q) (w := w) hs, a, b, ha, hb, hd => by
    cases a with
    | nil => exact nomatch ha
    | cons x a' =>
      cases b with
      | nil => exact nomatch hb
      | cons y b' =>
        show Deg (pr x y :: walk pr (x :: a') b' w)
        cases hd with
        | here _ l =>
          obtain ⟨t, ht⟩ := walk_head pr x a' y l w
          rw [ht]; exact Deg.here _ t
        | cons _ hd' => exact Deg.cons _ (walk_deg_b hs (x :: a') b' ha (Nat.succ.inj hb) hd')

variable {R : Type} (K : CRing R)

theorem ez_normal_a (P Q : Nat) (θ : List Nat → R) (hθ : Normal K θ) (a b : List Nat)
    (ha : a.length = P + 1) (hb : b.length = Q + 1) (hd : Deg a) : ezp K pr P Q θ a b = K.zero :=
  sum_sh_zero K P Q _ (fun w hw => by
    show K.mul (ssg K w) (θ (walk pr a b w)) = K.zero
    rw [hθ _ (walk_deg_a pr hw a b ha hb hd)]; lib_ring)

theorem ez_normal_b (P Q : Nat) (θ : List Nat → R) (hθ : Normal K θ) (a b : List Nat)
    (ha : a.length = P + 1) (hb : b.length = Q + 1) (hd : Deg b) : ezp K pr P Q θ a b = K.zero :=
  sum_sh_zero K P Q _ (fun w hw => by
    show K.mul (ssg K w) (θ (walk pr a b w)) = K.zero
    rw [hθ _ (walk_deg_b pr hw a b ha hb hd)]; lib_ring)

end LibEZNormal

#print axioms LibEZNormal.walk_deg_a
#print axioms LibEZNormal.walk_deg_b
#print axioms LibEZNormal.ez_normal_a
#print axioms LibEZNormal.ez_normal_b
