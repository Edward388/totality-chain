/-
  ym/GridBe — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 16): the number of grid points near a small field.
  η > 0 with 192 η² ≤ 1.  The small fields are the x with coordinates at most 2 η, the grid has the points b h − 4 η, b < 8 a, with a h = η, a = q e.
    pk_ev    ym/BumpPick.pk_tl with an even degree, so that the bump is ≥ 0 everywhere
    Rf       the sum over the 4 a points of the grid from − 2 η to 2 η around the centre 0
    rf_lo    a³ 8 (1 − 3 η²)^M ≤ Rf
    rf_up    the sum over 14 a points around 0 is at most (1 + δ) Rf
  The sums around other small fields are in ym/GridCnt.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BumpPick

namespace GridBe

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open BlockSum GridCmp GridBump BumpIn GridCount BumpTail BumpPick
open RadMom (ab)
open YMChain (Pos)

/-! ## an even degree -/

theorem pw_dbl (x : Q) (M : Nat) : PolyCut.pw ratR x (M + M) = PolyCut.pw ratR (ratR.mul x x) M := by
  rw [BallMass.pw_ad, SmallVol.pw_mu]

theorem pw_even (x : Q) (M : Nat) : ratO.le ratR.zero (PolyCut.pw ratR x (M + M)) := by
  rw [BallMass.pw_ad]
  exact SphPos.sq0 _

theorem pk_ev (K0 : Nat) (A B δ : Q) (c : Nat) (A0 : ratO.le ratR.zero A) (B0 : Pos ratR ratO B) (AB : Pos ratR ratO (ratR.add B (ratR.neg A)))
    (d0 : Pos ratR ratO δ) : ∃ M, K0 ≤ M ∧ ∀ N k, N ≤ c * k →
      ratO.le (ratR.add (cu N (PolyCut.pw ratR A (M + M))) (ratR.add (cu N (PolyCut.pw ratR A (M + M))) (cu N (PolyCut.pw ratR A (M + M)))))
        (ratR.mul δ (cu k (PolyCut.pw ratR B (M + M)))) := by
  have ABs : Pos ratR ratO (ratR.add (ratR.mul B B) (ratR.neg (ratR.mul A A))) := by
    have e : ratR.add (ratR.mul B B) (ratR.neg (ratR.mul A A)) = ratR.mul (ratR.add B (ratR.neg A)) (ratR.add B A) := by lib_ring
    rw [e]
    exact B2Box.pos_mul ratR ratO _ _ AB (BallMass.pos_up _ _ B0 (of_cert ratR ratO _ _ _ A0 (by lib_ring)))
  obtain ⟨M, hK, h⟩ := pk_tl K0 (ratR.mul A A) (ratR.mul B B) δ c (ratO.mul_nonneg _ _ A0 A0) (B2Box.pos_mul ratR ratO _ _ B0 B0) ABs d0
  refine ⟨M, hK, fun N k hN => ?_⟩
  rw [pw_dbl, pw_dbl]
  exact h N k hN

/-! ## small tools -/

theorem s3_cg (F G : Nat → Nat → Nat → Q) (h : ∀ a b c, F a b c = G a b c) (n : Nat) : GridCmp.s3 ratR F n = GridCmp.s3 ratR G n := by
  have k : ∀ (f g : Nat → Q), (∀ i, f i = g i) → ∀ n, sN ratR f n = sN ratR g n := fun f g h n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      show ratR.add (sN ratR f n) (f n) = ratR.add (sN ratR g n) (g n)
      rw [ih, h n]
  exact k _ _ (fun a => k _ _ (fun b => k _ _ (fun c => h a b c) n) n) n

theorem ix {q j N i : Nat} (hj : j < N) (hi : i < q) : q * j + i < q * N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (q * j)) (Nat.mul_le_mul_left q hj)

theorem ga_far (u v w c : Q) (h : ratO.le ratR.zero (ratR.mul (ratR.add u (ratR.neg c)) (ratR.add u c))) :
    ratO.le (ga u v w) (ratR.add ratR.one (ratR.neg (ratR.mul c c))) ∧ ratO.le (ga v u w) (ratR.add ratR.one (ratR.neg (ratR.mul c c))) ∧
      ratO.le (ga v w u) (ratR.add ratR.one (ratR.neg (ratR.mul c c))) := by
  have a := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ h (SphPos.sq0 v)) (SphPos.sq0 w)
  unfold ga
  exact ⟨of_cert ratR ratO _ _ _ a (by lib_ring), of_cert ratR ratO _ _ _ a (by lib_ring), of_cert ratR ratO _ _ _ a (by lib_ring)⟩

section
variable (η h : Q) (a : Nat)

/-- a h = η -/
def Ah : Prop := ratR.mul (cN ratR a) h = η

theorem ca (g : Ah η h a) (j : Nat) : ratR.mul (cN ratR (a * j)) h = ratR.mul (cN ratR j) η := by
  rw [SU2CharExp.cN_mul, ← g]
  lib_ring

theorem n1 : cN ratR 1 = ratR.one := by decide
theorem nS (j : Nat) : cN ratR (j + 1) = ratR.add ratR.one (cN ratR j) := rfl

theorem c2 (g : Ah η h a) : ratR.mul (cN ratR (a * 2)) h = ratR.add η η := by
  rw [ca η h a g, nS, n1]
  lib_ring
theorem c4 (g : Ah η h a) : ratR.mul (cN ratR (a * 4)) h = ratR.add (ratR.add η η) (ratR.add η η) := by
  rw [ca η h a g, nS, nS, nS, n1]
  lib_ring
theorem c6 (g : Ah η h a) : ratR.mul (cN ratR (a * 6)) h = ratR.add (ratR.add (ratR.add η η) (ratR.add η η)) (ratR.add η η) := by
  rw [ca η h a g, nS, nS, nS, nS, nS, n1]
  lib_ring
theorem c8 (g : Ah η h a) : ratR.mul (cN ratR (a * 8)) h = ratR.add (ratR.add (ratR.add η η) (ratR.add η η)) (ratR.add (ratR.add η η) (ratR.add η η)) := by
  rw [ca η h a g, nS, nS, nS, nS, nS, nS, nS, n1]
  lib_ring

variable (h0 : ratO.le ratR.zero h)

include h0 in
theorem ih (i L : Nat) (k : i ≤ L) : ratO.le ratR.zero (ratR.mul (cN ratR i) h) ∧ ratO.le (ratR.mul (cN ratR i) h) (ratR.mul (cN ratR L) h) :=
  ⟨ratO.mul_nonneg _ _ (cn_nn i) h0, of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (cn_le k)) h0) (by lib_ring)⟩

/-- 8 η -/
def D8 : Q := ratR.add (ratR.add (ratR.add η η) (ratR.add η η)) (ratR.add (ratR.add η η) (ratR.add η η))
/-- 6 η -/
def D6 : Q := ratR.add (ratR.add (ratR.add η η) (ratR.add η η)) (ratR.add η η)

/-- **the reference sum** -/
def Rf (M : Nat) : Q := sg M h (ratR.add η η) (ratR.add η η) (ratR.add η η) (a * 4)

variable (g : Ah η h a) (e0 : Pos ratR ratO η)
  (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one)

/-- 1 − 4 η² and 1 − 3 η² -/
def Aq : Q := ratR.add ratR.one (ratR.neg (ratR.mul (ratR.add η η) (ratR.add η η)))
def Bq : Q := ratR.add ratR.one (ratR.neg (ratR.add (ratR.add (ratR.mul η η) (ratR.mul η η)) (ratR.mul η η)))

include h3 in
theorem A0 : ratO.le ratR.zero (Aq η) := by
  -- 192 = 4 + 2 · 64 + 7² + 3² + 1 + 1
  have s := SphPos.sq0 η
  have d := SphPos.sq0 (D8 η)
  have s3 := SphPos.sq0 (ratR.add (ratR.add η η) η)
  have s7 := SphPos.sq0 (ratR.add (ratR.add (ratR.add η η) (ratR.add η η)) (ratR.add (ratR.add η η) η))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h3) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ d d)
    (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s7 s3) (nn_add ratR ratO _ _ s s)))) ?_
  unfold Aq D8
  lib_ring

include e0 in
theorem AB : Pos ratR ratO (ratR.add (Bq η) (ratR.neg (Aq η))) := by
  have e : ratR.add (Bq η) (ratR.neg (Aq η)) = ratR.mul η η := by
    unfold Aq Bq
    lib_ring
  rw [e]
  exact B2Box.pos_mul ratR ratO _ _ e0 e0

include e0 h3 in
theorem B0 : Pos ratR ratO (Bq η) := BallMass.pos_up _ _ (AB η e0) (of_cert ratR ratO _ _ _ (A0 η h3) (by lib_ring))

include h0 g h3 e0 in
/-- the points near the centre -/
theorem rf_lo (M : Nat) : ratO.le (cu (a * 2) (PolyCut.pw ratR (Bq η) (M + M))) (Rf η h a (M + M)) := by
  have en : a + a * 2 + a = a * 4 := by lib_nat
  unfold Rf sg
  rw [← en]
  refine co_3 _ (fun _ _ _ => pw_even _ M) _ a (a * 2) a (fun i j k hi hj hk => ?_)
  have v : ∀ i, i < a * 2 → ab ratR ratO (pt h (ratR.add η η) (a + i)) η := fun i hi => by
    have b := ih h h0 i (a * 2) (Nat.le_of_lt hi)
    rw [c2 η h a g] at b
    have e : pt h (ratR.add η η) (a + i) = ratR.add (ratR.mul (cN ratR i) h) (ratR.neg η) := by
      unfold pt
      rw [SU2Char.cN_add]
      have g' : ratR.mul (cN ratR a) h = η := g
      have e1 : ratR.mul (ratR.add (cN ratR a) (cN ratR i)) h = ratR.add (ratR.mul (cN ratR a) h) (ratR.mul (cN ratR i) h) := by lib_ring
      rw [e1, g']
      lib_ring
    rw [e]
    exact ⟨of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b.2) (by lib_ring), of_cert ratR ratO _ _ _ b.1 (by lib_ring)⟩
  have s := fun x (hx : ab ratR ratO x η) => to_sub ratR ratO _ _ (TrunProd.ab_mul2 _ _ _ _ hx hx).1
  refine (pw_m _ _ (B0 η e0 h3).1 ?_ (M + M)).1
  unfold ga Bq
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (s _ (v i hi)) (s _ (v j hj))) (s _ (v k hk))) (by lib_ring)

include h0 g in
/-- the coordinates of the 14 a points -/
theorem p14 (i : Nat) (hi : i < a * 4 + a * 4 + a * 6) : ab ratR ratO (pt h (D6 η) i) (D8 η) := by
  have b := ih h h0 i _ (Nat.le_of_lt hi)
  have e : ratR.mul (cN ratR (a * 4 + a * 4 + a * 6)) h = ratR.add (D8 η) (D6 η) := by
    rw [SU2Char.cN_add, SU2Char.cN_add]
    have e1 : ratR.mul (ratR.add (ratR.add (cN ratR (a * 4)) (cN ratR (a * 4))) (cN ratR (a * 6))) h =
        ratR.add (ratR.add (ratR.mul (cN ratR (a * 4)) h) (ratR.mul (cN ratR (a * 4)) h)) (ratR.mul (cN ratR (a * 6)) h) := by lib_ring
    rw [e1, c4 η h a g, c6 η h a g]
    unfold D8 D6
    lib_ring
  rw [e] at b
  have n0 : ratO.le ratR.zero η := by
    have t : ratR.mul (cN ratR a) h = η := g
    rw [← t]
    exact ratO.mul_nonneg _ _ (cn_nn a) h0
  unfold pt
  refine ⟨of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b.2) (by lib_ring), of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b.1 (nn_add ratR ratO _ _ n0 n0)) ?_⟩
  unfold D8 D6
  lib_ring

include h0 g in
/-- the coordinates outside the middle -/
theorem p_ot (i : Nat) (hi : Ot (a * 4) (a * 4) (a * 6) i) :
    ratO.le ratR.zero (ratR.mul (ratR.add (pt h (D6 η) i) (ratR.neg (ratR.add η η))) (ratR.add (pt h (D6 η) i) (ratR.add η η))) := by
  have n0 : ratO.le ratR.zero η := by
    have t : ratR.mul (cN ratR a) h = η := g
    rw [← t]
    exact ratO.mul_nonneg _ _ (cn_nn a) h0
  have n4 := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ n0 n0) (nn_add ratR ratO _ _ n0 n0)
  cases hi with
  | inl k =>
    have b := (ih h h0 i _ (Nat.le_of_lt k)).2
    rw [c4 η h a g] at b
    have u := to_sub ratR ratO _ _ b
    unfold pt
    generalize ratR.mul (cN ratR i) h = y at u ⊢
    have m := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ u n4) u
    refine ratO.le_trans _ _ _ m (R2aAbs.leq ratR ratO _ _ ?_)
    unfold D6
    lib_ring
  | inr k =>
    obtain ⟨j, _, e⟩ := k
    have b := ratO.mul_nonneg _ _ (cn_nn j) h0
    have e1 : pt h (D6 η) i = ratR.add (ratR.add η η) (ratR.mul (cN ratR j) h) := by
      rw [e]
      unfold pt
      rw [SU2Char.cN_add, SU2Char.cN_add]
      have e2 : ratR.mul (ratR.add (ratR.add (cN ratR (a * 4)) (cN ratR (a * 4))) (cN ratR j)) h =
          ratR.add (ratR.add (ratR.mul (cN ratR (a * 4)) h) (ratR.mul (cN ratR (a * 4)) h)) (ratR.mul (cN ratR j) h) := by lib_ring
      rw [e2, c4 η h a g]
      unfold D6
      lib_ring
    rw [e1]
    generalize ratR.mul (cN ratR j) h = y at b ⊢
    refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ b (nn_add ratR ratO _ _ b n4)) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring

include h0 g h3 e0 in
/-- **the tail around the centre** -/
theorem rf_up (M : Nat) (δ : Q) (d0 : ratO.le ratR.zero δ)
    (hs : ratO.le (ratR.add (cu (a * 4 + a * 4 + a * 6) (PolyCut.pw ratR (Aq η) (M + M))) (ratR.add (cu (a * 4 + a * 4 + a * 6) (PolyCut.pw ratR (Aq η) (M + M)))
      (cu (a * 4 + a * 4 + a * 6) (PolyCut.pw ratR (Aq η) (M + M))))) (ratR.mul δ (cu (a * 2) (PolyCut.pw ratR (Bq η) (M + M))))) :
    ratO.le (sg (M + M) h (D6 η) (D6 η) (D6 η) (a * 4 + a * 4 + a * 6)) (ratR.mul (ratR.add ratR.one δ) (Rf η h a (M + M))) := by
  have a1 := A0 η h3
  have eA : ratR.add ratR.one (ratR.neg (ratR.mul (ratR.add η η) (ratR.add η η))) = Aq η := rfl
  have n := pw_m (Aq η) (Aq η) a1 (ratO.le_refl _) (M + M)
  have t := tl_3 (fun i j k => bp (M + M) (pt h (D6 η) i) (pt h (D6 η) j) (pt h (D6 η) k)) (PolyCut.pw ratR (Aq η) (M + M)) n.2 (a * 4) (a * 4) (a * 6)
    (fun i j k hi hj hk => (pw_m _ _ (ga_01 _ _ _ (D8 η) (p14 η h a h0 g i (ot_lt hi)) (p14 η h a h0 g j hj) (p14 η h a h0 g k hk) h3).1
      (ga_far _ _ _ _ (p_ot η h a h0 g i hi)).1 (M + M)).1)
    (fun i j k hi hj hk => (pw_m _ _ (ga_01 _ _ _ (D8 η) (p14 η h a h0 g i hi) (p14 η h a h0 g j (ot_lt hj)) (p14 η h a h0 g k hk) h3).1
      (ga_far _ _ _ _ (p_ot η h a h0 g j hj)).2.1 (M + M)).1)
    (fun i j k hi hj hk => (pw_m _ _ (ga_01 _ _ _ (D8 η) (p14 η h a h0 g i hi) (p14 η h a h0 g j hj) (p14 η h a h0 g k (ot_lt hk)) h3).1
      (ga_far _ _ _ _ (p_ot η h a h0 g k hk)).2.2 (M + M)).1)
  have e : ∀ i, pt h (D6 η) (a * 4 + i) = pt h (ratR.add η η) i := fun i => by
    unfold pt
    rw [SU2Char.cN_add]
    have e2 : ratR.mul (ratR.add (cN ratR (a * 4)) (cN ratR i)) h = ratR.add (ratR.mul (cN ratR (a * 4)) h) (ratR.mul (cN ratR i) h) := by lib_ring
    rw [e2, c4 η h a g]
    unfold D6
    lib_ring
  have es : GridCmp.s3 ratR (fun i j k => bp (M + M) (pt h (D6 η) (a * 4 + i)) (pt h (D6 η) (a * 4 + j)) (pt h (D6 η) (a * 4 + k))) (a * 4) = Rf η h a (M + M) :=
    s3_cg _ _ (fun i j k => by rw [e, e, e]) _
  have t' : ratO.le (sg (M + M) h (D6 η) (D6 η) (D6 η) (a * 4 + a * 4 + a * 6)) (ratR.add (GridCmp.s3 ratR (fun i j k => bp (M + M) (pt h (D6 η) (a * 4 + i)) (pt h (D6 η) (a * 4 + j)) (pt h (D6 η) (a * 4 + k))) (a * 4)) _) := t
  rw [es] at t'
  have lo := ratO.mul_nonneg _ _ d0 (to_sub ratR ratO _ _ (rf_lo η h a h0 g e0 h3 M))
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ t') (to_sub ratR ratO _ _ hs)) lo) (by lib_ring)
where
  ot_lt {t n r i : Nat} (k : Ot t n r i) : i < t + n + r := by
    cases k with
    | inl k => exact Nat.lt_of_lt_of_le k (Nat.le_trans (Nat.le_add_right t n) (Nat.le_add_right _ r))
    | inr k =>
      obtain ⟨j, hj, e⟩ := k
      rw [e]
      exact Nat.add_lt_add_left hj _
end

end GridBe
#print axioms GridBe.pw_dbl
#print axioms GridBe.pw_even
#print axioms GridBe.pk_ev
#print axioms GridBe.s3_cg
#print axioms GridBe.ix
#print axioms GridBe.ga_far
#print axioms GridBe.ca
#print axioms GridBe.n1
#print axioms GridBe.nS
#print axioms GridBe.c2
#print axioms GridBe.c4
#print axioms GridBe.c6
#print axioms GridBe.c8
#print axioms GridBe.ih
#print axioms GridBe.A0
#print axioms GridBe.AB
#print axioms GridBe.B0
#print axioms GridBe.rf_lo
#print axioms GridBe.p14
#print axioms GridBe.p_ot
#print axioms GridBe.rf_up
