/-
  ym/RotCross — T45, CL1-b3, step 4a2 (i): rational rotations that spread a flux −1.  r is the rational rotation with half-angle
  tangent t.  If t is at least 1/H then some power r^M, M < 2H, has −1 within one step of r.  No trigonometric functions: the
  half-angle numbers are z_m = (1 + i t)^m = a_m + i b_m.
    low       b_m ≥ m t a_m as long as a_0, …, a_m ≥ 0
    dbl       z_{m+n} = z_m z_n
    cross     **some M < 2H has a_M ≥ 0, b_M ≥ 0, a_{M+1} ≤ 0**
    rot_cross **re (r^M) + re r ≤ 0**: the rotation −r^{−M} is at least as close to 1 as r
    r_small   1 − re r ≤ 2 t²
  So the flux −1 is the product of M rotations r and one rotation at distance at most 2t² from 1.  Lean 4 core only, no axioms.
-/
import ym.RatLow

namespace RotCross

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SphPos
open SU2Char (cN)
open LinkIntegral (pwR)

/-- (1 + i t)^m -/
def zs (t : Q) : Nat → Q × Q
  | 0 => (ratR.one, ratR.zero)
  | m + 1 => (ratR.add (zs t m).1 (ratR.neg (ratR.mul t (zs t m).2)), ratR.add (zs t m).2 (ratR.mul t (zs t m).1))

def nn (x : Q) : Prop := ratO.le ratR.zero x

theorem low (t : Q) (ht : nn t) : ∀ m, (∀ j, j ≤ m → nn (zs t j).1) → nn (zs t m).2 ∧ nn (ratR.add (zs t m).2 (ratR.neg (ratR.mul (ratR.mul (cN ratR m) t) (zs t m).1)))
  | 0, _ => ⟨ratO.le_refl _, R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.add ratR.zero (ratR.neg (ratR.mul (ratR.mul ratR.zero t) ratR.one))
      lib_ring)⟩
  | m + 1, h => by
    obtain ⟨b0, b1⟩ := low t ht m (fun j hj => h j (Nat.le_succ_of_le hj))
    have a0 := h m (Nat.le_succ m)
    have c0 := B2Box.cN_nn ratR ratO one_nn (m + 1)
    unfold nn at *
    refine ⟨UVRec.nn_add ratR ratO _ _ b0 (ratO.mul_nonneg _ _ ht a0), ?_⟩
    refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ b1 (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ c0 (sq0 t)) b0)) (R2aAbs.leq ratR ratO _ _ ?_)
    show ratR.add _ (ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR m)) (ratR.mul t t)) (zs t m).2) =
      ratR.add (ratR.add (zs t m).2 (ratR.mul t (zs t m).1)) (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR m)) t) (ratR.add (zs t m).1 (ratR.neg (ratR.mul t (zs t m).2)))))
    generalize (zs t m).1 = a
    generalize (zs t m).2 = b
    generalize cN ratR m = n
    lib_ring

/-- the product of complex numbers -/
def cm (x y : Q × Q) : Q × Q := (ratR.add (ratR.mul x.1 y.1) (ratR.neg (ratR.mul x.2 y.2)), ratR.add (ratR.mul x.1 y.2) (ratR.mul x.2 y.1))

theorem pe {a b c d : Q} (h : a = c) (k : b = d) : (a, b) = (c, d) := by rw [h, k]

theorem dbl (t : Q) (m : Nat) : ∀ n, zs t (m + n) = cm (zs t m) (zs t n)
  | 0 => by
    show ((zs t m).1, (zs t m).2) = (ratR.add (ratR.mul (zs t m).1 ratR.one) (ratR.neg (ratR.mul (zs t m).2 ratR.zero)), ratR.add (ratR.mul (zs t m).1 ratR.zero) (ratR.mul (zs t m).2 ratR.one))
    exact pe (by lib_ring) (by lib_ring)
  | n + 1 => by
    show (ratR.add (zs t (m + n)).1 (ratR.neg (ratR.mul t (zs t (m + n)).2)), ratR.add (zs t (m + n)).2 (ratR.mul t (zs t (m + n)).1)) =
      (ratR.add (ratR.mul (zs t m).1 (ratR.add (zs t n).1 (ratR.neg (ratR.mul t (zs t n).2)))) (ratR.neg (ratR.mul (zs t m).2 (ratR.add (zs t n).2 (ratR.mul t (zs t n).1)))),
        ratR.add (ratR.mul (zs t m).1 (ratR.add (zs t n).2 (ratR.mul t (zs t n).1))) (ratR.mul (zs t m).2 (ratR.add (zs t n).1 (ratR.neg (ratR.mul t (zs t n).2)))))
    rw [dbl t m n]
    dsimp only [cm]
    exact pe (by lib_ring) (by lib_ring)

/-- the first crossing below n, or none -/
theorem search (t : Q) : ∀ n, (∀ j, j ≤ n → nn (zs t j).1) ∨ ∃ M, M < n ∧ (∀ j, j ≤ M → nn (zs t j).1) ∧ ratO.le (zs t (M + 1)).1 ratR.zero
  | 0 => Or.inl (fun j hj => by
      cases j with
      | zero => exact one_nn
      | succ j => exact absurd hj (Nat.not_succ_le_zero j))
  | n + 1 => by
    cases search t n with
    | inr h =>
      obtain ⟨M, hM, h1, h2⟩ := h
      exact Or.inr ⟨M, Nat.lt_succ_of_lt hM, h1, h2⟩
    | inl h =>
      cases ratO.le_total ratR.zero (zs t (n + 1)).1 with
      | inr k => exact Or.inr ⟨n, Nat.lt_succ_self n, h, k⟩
      | inl k =>
        refine Or.inl (fun j hj => ?_)
        cases Nat.lt_or_ge j (n + 1) with
        | inl l => exact h j (Nat.le_of_lt_succ l)
        | inr l =>
          have e : j = n + 1 := Nat.le_antisymm hj l
          rw [e]
          exact k

/-- **the crossing** -/
theorem cross (t : Q) (ht : nn t) (H : Nat) (hH : ratO.le ratR.one (ratR.mul (cN ratR (H + 1)) t)) :
    ∃ M, M < (H + 1) + (H + 1) ∧ nn (zs t M).1 ∧ nn (zs t M).2 ∧ ratO.le (zs t (M + 1)).1 ratR.zero := by
  cases search t ((H + 1) + (H + 1)) with
  | inr h =>
    obtain ⟨M, hM, h1, h2⟩ := h
    exact ⟨M, hM, h1 M (Nat.le_refl M), (low t ht M h1).1, h2⟩
  | inl h =>
    have s : ∀ j, j ≤ H + 1 → nn (zs t j).1 := fun j hj => h j (Nat.le_trans hj (Nat.le_add_right _ _))
    have l := low t ht (H + 1) s
    have a0 := s (H + 1) (Nat.le_refl _)
    have d := dbl t (H + 1) (H + 1)
    have e : (H + 1) + H + 1 = (H + 1) + (H + 1) := rfl
    have s' : ∀ j, j ≤ (H + 1) + H → nn (zs t j).1 := fun j hj => h j (Nat.le_succ_of_le hj)
    refine ⟨(H + 1) + H, Nat.lt_succ_self _, s' _ (Nat.le_refl _), (low t ht _ s').1, ?_⟩
    rw [e, d]
    show ratO.le (ratR.add (ratR.mul (zs t (H + 1)).1 (zs t (H + 1)).1) (ratR.neg (ratR.mul (zs t (H + 1)).2 (zs t (H + 1)).2))) ratR.zero
    have l1 := l.1
    have l2 := l.2
    unfold nn at a0 l1 l2
    generalize (zs t (H + 1)).1 = a at a0 l1 l2 ⊢
    generalize (zs t (H + 1)).2 = b at a0 l1 l2 ⊢
    generalize ratR.mul (cN ratR (H + 1)) t = u at hH l2
    have g : nn (ratR.add b (ratR.neg a)) := by
      refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ l2 (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hH) a0)) (R2aAbs.leq ratR ratO _ _ ?_)
      lib_ring
    exact UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ g (UVRec.nn_add ratR ratO _ _ a0 l1)) (by lib_ring)

/-! ## the rotation -/

/-- 1/(1 + t²) -/
def ww (t : Q) : Q := invQ (ratR.add ratR.one (ratR.mul t t))

theorem w_pos (t : Q) : YMChain.Pos ratR ratO (ratR.add ratR.one (ratR.mul t t)) :=
  ⟨UVRec.nn_add ratR ratO _ _ one_nn (sq0 t), fun h => HaarGenS.one_ne (ratO.le_antisymm _ _ (by
    rw [← h]
    exact UVRec.of_cert ratR ratO _ _ _ (sq0 t) (by lib_ring)) one_nn)⟩

theorem w_mul (t : Q) : ratR.mul (ratR.add ratR.one (ratR.mul t t)) (ww t) = ratR.one := mul_invQ _ (w_pos t).2

theorem w_nn (t : Q) : nn (ww t) := (inv_pos _ (w_pos t)).1

/-- the rotation with half-angle tangent t -/
def rr (t : Q) : Q × Q := (ratR.mul (ww t) (ratR.add ratR.one (ratR.neg (ratR.mul t t))), ratR.mul (ww t) (ratR.add t t))

theorem rr_un (t : Q) : ratR.add (ratR.mul (rr t).1 (rr t).1) (ratR.mul (rr t).2 (rr t).2) = ratR.one := by
  have h := w_mul t
  unfold rr
  dsimp only
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul t t)) (ww t)) (ratR.mul (ratR.add ratR.one (ratR.mul t t)) (ww t))) ?_ ?_
  · generalize ww t = w
    lib_ring
  · rw [h]
    lib_ring

/-- the powers -/
def cp (r : Q × Q) : Nat → Q × Q
  | 0 => (ratR.one, ratR.zero)
  | m + 1 => cm (cp r m) r

theorem cp_eq (t : Q) : ∀ m, cp (rr t) m = (ratR.mul (pwR ratR (ww t) m) (ratR.add (ratR.mul (zs t m).1 (zs t m).1) (ratR.neg (ratR.mul (zs t m).2 (zs t m).2))),
    ratR.mul (pwR ratR (ww t) m) (ratR.add (ratR.mul (zs t m).1 (zs t m).2) (ratR.mul (zs t m).1 (zs t m).2)))
  | 0 => by
    show (ratR.one, ratR.zero) = (ratR.mul ratR.one (ratR.add (ratR.mul ratR.one ratR.one) (ratR.neg (ratR.mul ratR.zero ratR.zero))),
      ratR.mul ratR.one (ratR.add (ratR.mul ratR.one ratR.zero) (ratR.mul ratR.one ratR.zero)))
    exact pe (by lib_ring) (by lib_ring)
  | m + 1 => by
    show cm (cp (rr t) m) (rr t) = _
    rw [cp_eq t m]
    show _ = (ratR.mul (ratR.mul (pwR ratR (ww t) m) (ww t)) (ratR.add (ratR.mul (ratR.add (zs t m).1 (ratR.neg (ratR.mul t (zs t m).2))) (ratR.add (zs t m).1 (ratR.neg (ratR.mul t (zs t m).2))))
        (ratR.neg (ratR.mul (ratR.add (zs t m).2 (ratR.mul t (zs t m).1)) (ratR.add (zs t m).2 (ratR.mul t (zs t m).1))))),
      ratR.mul (ratR.mul (pwR ratR (ww t) m) (ww t)) (ratR.add (ratR.mul (ratR.add (zs t m).1 (ratR.neg (ratR.mul t (zs t m).2))) (ratR.add (zs t m).2 (ratR.mul t (zs t m).1)))
        (ratR.mul (ratR.add (zs t m).1 (ratR.neg (ratR.mul t (zs t m).2))) (ratR.add (zs t m).2 (ratR.mul t (zs t m).1)))))
    dsimp only [cm, rr]
    generalize (zs t m).1 = a
    generalize (zs t m).2 = b
    generalize pwR ratR (ww t) m = p
    generalize ww t = w
    exact pe (by lib_ring) (by lib_ring)

/-- (1+t²)^(−m) |z_m|² = 1 -/
theorem nm (t : Q) : ∀ m, ratR.mul (pwR ratR (ww t) m) (ratR.add (ratR.mul (zs t m).1 (zs t m).1) (ratR.mul (zs t m).2 (zs t m).2)) = ratR.one
  | 0 => by
    show ratR.mul ratR.one (ratR.add (ratR.mul ratR.one ratR.one) (ratR.mul ratR.zero ratR.zero)) = ratR.one
    lib_ring
  | m + 1 => by
    have h := nm t m
    have k := w_mul t
    show ratR.mul (ratR.mul (pwR ratR (ww t) m) (ww t)) (ratR.add (ratR.mul (ratR.add (zs t m).1 (ratR.neg (ratR.mul t (zs t m).2))) (ratR.add (zs t m).1 (ratR.neg (ratR.mul t (zs t m).2))))
        (ratR.mul (ratR.add (zs t m).2 (ratR.mul t (zs t m).1)) (ratR.add (zs t m).2 (ratR.mul t (zs t m).1)))) = ratR.one
    generalize (zs t m).1 = a at h ⊢
    generalize (zs t m).2 = b at h ⊢
    generalize pwR ratR (ww t) m = p at h ⊢
    generalize ww t = w at k ⊢
    refine Eq.trans (b := ratR.mul (ratR.mul p (ratR.add (ratR.mul a a) (ratR.mul b b))) (ratR.mul (ratR.add ratR.one (ratR.mul t t)) w)) (by lib_ring) ?_
    rw [h, k]
    lib_ring

/-- **the flux −1 from M rotations r and one that is at least as close to 1** -/
theorem rot_cross (t : Q) (ht : nn t) (H : Nat) (hH : ratO.le ratR.one (ratR.mul (cN ratR (H + 1)) t)) :
    ∃ M, M < (H + 1) + (H + 1) ∧ ratO.le (ratR.add (cp (rr t) M).1 (rr t).1) ratR.zero := by
  obtain ⟨M, hM, a0, b0, h⟩ := cross t ht H hH
  refine ⟨M, hM, ?_⟩
  have h1 := nm t M
  have h2 := w_mul t
  have p0 : nn (pwR ratR (ww t) M) := ExpProdTail.pw_nn ratR ratO _ (w_nn t) one_nn M
  have w0 := w_nn t
  rw [cp_eq t M]
  change ratO.le (ratR.add (zs t M).1 (ratR.neg (ratR.mul t (zs t M).2))) ratR.zero at h
  unfold rr
  dsimp only
  unfold nn at *
  generalize (zs t M).1 = a at *
  generalize (zs t M).2 = b at *
  generalize pwR ratR (ww t) M = p at *
  generalize ww t = w at *
  have n := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ p0 w0) (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ h) (UVRec.nn_add ratR ratO _ _ a0 (ratO.mul_nonneg _ _ ht b0)))
  refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ n n) ?_
  refine Eq.trans (b := ratR.neg (ratR.add (ratR.mul (ratR.mul p (ratR.add (ratR.mul a a) (ratR.neg (ratR.mul b b)))) (ratR.mul (ratR.add ratR.one (ratR.mul t t)) w))
    (ratR.mul (ratR.mul w (ratR.add ratR.one (ratR.neg (ratR.mul t t)))) (ratR.mul p (ratR.add (ratR.mul a a) (ratR.mul b b)))))) ?_ (by lib_ring)
  rw [h1, h2]
  lib_ring

/-- **r is close to 1** -/
theorem r_small (t : Q) : ratO.le (ratR.add ratR.one (ratR.neg (rr t).1)) (ratR.add (ratR.mul t t) (ratR.mul t t)) := by
  have h := w_mul t
  have w0 := w_nn t
  unfold rr
  dsimp only
  unfold nn at w0
  generalize ww t = w at *
  have q := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (sq0 t) (sq0 t)) w0
  refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ q q) ?_
  refine Eq.trans (b := ratR.add (ratR.add (ratR.mul (ratR.mul t t) (ratR.mul (ratR.add ratR.one (ratR.mul t t)) w)) (ratR.mul (ratR.mul t t) (ratR.mul (ratR.add ratR.one (ratR.mul t t)) w)))
    (ratR.neg (ratR.add (ratR.mul (ratR.add ratR.one (ratR.mul t t)) w) (ratR.neg (ratR.mul w (ratR.add ratR.one (ratR.neg (ratR.mul t t)))))))) ?_ (by lib_ring)
  rw [h]
  lib_ring

end RotCross

#print axioms RotCross.low
#print axioms RotCross.dbl
#print axioms RotCross.cross
#print axioms RotCross.cp_eq
#print axioms RotCross.rot_cross
#print axioms RotCross.r_small
