/-
  ym/Sides — T45C-g7d step 5b: the link sides of the torus time reflection as lists of booleans over the link
  index (the arguments SP, SL, SR of RPPoly.rp_subst).  A side is given by a rule s t μ on the time coordinate t
  and the direction μ; sideL s H lists it in the order of the link index idxL.
    upto, len_upto, nth_upto     concatenated uniform blocks and their entries
    sideL, len_sideL, nth_sideL  nthB (sideL s H) (idxL H t c₁ c₂ c₃ μ) = s t μ
    blkOK_of_nth                 a variable of a block l with nthB S l = true passes BlkDep.blkOK
    disj_app, disj_upto          blockwise disjoint lists are disjoint (Factor.disjM)
  Lean 4 core only, no axioms.
-/
import ym.TorusRefl
import ym.TorusIdx
import ym.BlkDep
import ym.HaarSwap

namespace Sides

open Seeds TorusRefl BlkDep

/-- f k ++ f (k + 1) ++ … ++ f (k + n − 1) -/
def upto (f : Nat → List Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | k, n + 1 => f k ++ upto f (k + 1) n

theorem len_app : ∀ l m : List Bool, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by
    show (l ++ m).length + 1 = l.length + 1 + m.length
    rw [len_app l m]; lib_nat

theorem len_upto (f : Nat → List Bool) (m : Nat) (hf : ∀ x, (f x).length = m) : ∀ k n, (upto f k n).length = n * m
  | _, 0 => (Nat.zero_mul m).symm
  | k, n + 1 => by
    show (f k ++ upto f (k + 1) n).length = (n + 1) * m
    rw [len_app, hf, len_upto f m hf (k + 1) n, TorusIdx.succ_mul']; lib_nat

theorem nth_app_l : ∀ (l m : List Bool) (i : Nat), i < l.length → nthB (l ++ m) i = nthB l i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, m, i + 1, h => nth_app_l l m i (Nat.lt_of_succ_lt_succ h)

theorem nth_app_r : ∀ (l m : List Bool) (i : Nat), nthB (l ++ m) (l.length + i) = nthB m i
  | [], m, i => by show nthB m (0 + i) = nthB m i; rw [Nat.zero_add]
  | x :: l, m, i => by
    rw [show (x :: l).length + i = (l.length + i) + 1 from (show l.length + 1 + i = (l.length + i) + 1 by lib_nat)]
    exact nth_app_r l m i

/-- **the entries of concatenated uniform blocks** -/
theorem nth_upto (f : Nat → List Bool) (m : Nat) (hf : ∀ x, (f x).length = m) :
    ∀ k n x y, x < n → y < m → nthB (upto f k n) (x * m + y) = nthB (f (k + x)) y
  | _, 0, _, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | k, n + 1, 0, y, _, hy => by
    show nthB (f k ++ upto f (k + 1) n) (0 * m + y) = nthB (f (k + 0)) y
    rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    exact nth_app_l _ _ y (by rw [hf]; exact hy)
  | k, n + 1, x + 1, y, hx, hy => by
    show nthB (f k ++ upto f (k + 1) n) ((x + 1) * m + y) = nthB (f (k + (x + 1))) y
    have e : (x + 1) * m + y = (f k).length + (x * m + y) := by rw [hf k, TorusIdx.succ_mul']; lib_nat
    rw [e, nth_app_r, nth_upto f m hf (k + 1) n x y (Nat.lt_of_succ_lt_succ hx) hy,
      show k + 1 + x = k + (x + 1) by lib_nat]

/-- the side with the rule s, in the order of the link index -/
def sideL (s : Nat → Nat → Bool) (H : Nat) : List Bool :=
  upto (fun t => upto (fun c1 => upto (fun c2 => upto (fun c3 => upto (fun μ => [s t μ]) 0 4) 0 (2 * H)) 0 (2 * H))
    0 (2 * H)) 0 (2 * H)

theorem len4 (s : Nat → Nat → Bool) (t : Nat) : (upto (fun μ => [s t μ]) 0 4).length = 4 * 1 :=
  len_upto _ 1 (fun _ => rfl) 0 4

theorem len3 (s : Nat → Nat → Bool) (H t : Nat) :
    (upto (fun c3 => upto (fun μ => [s t μ]) 0 4) 0 (2 * H)).length = 2 * H * (4 * 1) :=
  len_upto _ _ (fun _ => len4 s t) 0 _

theorem len2 (s : Nat → Nat → Bool) (H t : Nat) :
    (upto (fun c2 => upto (fun c3 => upto (fun μ => [s t μ]) 0 4) 0 (2 * H)) 0 (2 * H)).length = 2 * H * (2 * H * (4 * 1)) :=
  len_upto _ _ (fun _ => len3 s H t) 0 _

theorem len1 (s : Nat → Nat → Bool) (H t : Nat) :
    (upto (fun c1 => upto (fun c2 => upto (fun c3 => upto (fun μ => [s t μ]) 0 4) 0 (2 * H)) 0 (2 * H)) 0 (2 * H)).length
      = 2 * H * (2 * H * (2 * H * (4 * 1))) :=
  len_upto _ _ (fun _ => len2 s H t) 0 _

theorem len_sideL (s : Nat → Nat → Bool) (H : Nat) : (sideL s H).length = 2 * H * (2 * H * (2 * H * (2 * H * (4 * 1)))) :=
  len_upto _ _ (fun t => len1 s H t) 0 _

/-- **the side list at a link index** -/
theorem nth_sideL (s : Nat → Nat → Bool) (H t c1 c2 c3 μ : Nat) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H)
    (h3 : c3 < 2 * H) (hμ : μ < 4) : nthB (sideL s H) (idxL H t c1 c2 c3 μ) = s t μ := by
  have e : idxL H t c1 c2 c3 μ = t * (2 * H * (2 * H * (2 * H * (4 * 1)))) + (c1 * (2 * H * (2 * H * (4 * 1))) +
      (c2 * (2 * H * (4 * 1)) + (c3 * (4 * 1) + (μ * 1 + 0)))) := by unfold idxL; lib_nat
  have r4 : μ * 1 + 0 < 4 * 1 := by rw [Nat.mul_one, Nat.add_zero, Nat.mul_one]; exact hμ
  have r3 : c3 * (4 * 1) + (μ * 1 + 0) < 2 * H * (4 * 1) := TorusRefl.stack h3 r4
  have r2 : c2 * (2 * H * (4 * 1)) + (c3 * (4 * 1) + (μ * 1 + 0)) < 2 * H * (2 * H * (4 * 1)) := TorusRefl.stack h2 r3
  have r1 : c1 * (2 * H * (2 * H * (4 * 1))) + (c2 * (2 * H * (4 * 1)) + (c3 * (4 * 1) + (μ * 1 + 0))) <
      2 * H * (2 * H * (2 * H * (4 * 1))) := TorusRefl.stack h1 r2
  rw [e]
  unfold sideL
  rw [nth_upto _ _ (fun t => len1 s H t) 0 _ t _ ht r1, Nat.zero_add,
    nth_upto _ _ (fun _ => len2 s H t) 0 _ c1 _ h1 r2,
    nth_upto _ _ (fun _ => len3 s H t) 0 _ c2 _ h2 r3,
    nth_upto _ _ (fun _ => len4 s t) 0 _ c3 _ h3 r4,
    nth_upto (fun μ => [s t μ]) 1 (fun _ => rfl) 0 4 μ 0 hμ Nat.zero_lt_one, Nat.zero_add]
  all_goals rfl

/-- **a variable of a block marked true passes blkOK** -/
theorem blkOK_of_nth (B : Nat) : ∀ (S : List Bool) (d r : Nat), r < B → nthB S d = true → blkOK B S (d * B + r) = true
  | [], _, _, _, h => Bool.noConfusion h
  | s :: S, 0, r, hr, h => by
    show cond (Nat.blt (0 * B + r) B) s (blkOK B S (0 * B + r - B)) = true
    rw [Nat.zero_mul, Nat.zero_add, HaarSwap.blt_t hr]
    exact h
  | s :: S, d + 1, r, hr, h => by
    show cond (Nat.blt ((d + 1) * B + r) B) s (blkOK B S ((d + 1) * B + r - B)) = true
    have e : (d + 1) * B + r = B + (d * B + r) := by rw [TorusIdx.succ_mul']; lib_nat
    rw [e, HaarSwap.blt_f (Nat.le_add_right B _), LibNatSub.add_sub_l]
    exact blkOK_of_nth B S d r hr h

theorem disj_app : ∀ (a b c d : List Bool), Factor.disjM a b → a.length = b.length → Factor.disjM c d →
    Factor.disjM (a ++ c) (b ++ d)
  | [], [], _, _, _, _, h => h
  | [], _ :: _, _, _, _, hl, _ => Nat.noConfusion hl
  | _ :: _, [], _, _, _, hl, _ => Nat.noConfusion hl
  | _ :: a, _ :: b, c, d, h, hl, hcd => ⟨h.1, disj_app a b c d h.2 (Nat.succ.inj hl) hcd⟩

theorem disj_upto (f g : Nat → List Bool) (hfg : ∀ x, Factor.disjM (f x) (g x)) (hl : ∀ x, (f x).length = (g x).length) :
    ∀ k n, Factor.disjM (upto f k n) (upto g k n)
  | _, 0 => trivial
  | k, n + 1 => disj_app (f k) (g k) _ _ (hfg k) (hl k) (disj_upto f g hfg hl (k + 1) n)

end Sides

#print axioms Sides.len_app
#print axioms Sides.len_upto
#print axioms Sides.nth_app_l
#print axioms Sides.nth_app_r
#print axioms Sides.nth_upto
#print axioms Sides.len_sideL
#print axioms Sides.nth_sideL
#print axioms Sides.blkOK_of_nth
#print axioms Sides.disj_app
#print axioms Sides.disj_upto
