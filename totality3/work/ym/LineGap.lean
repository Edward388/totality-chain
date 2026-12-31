/-
  ym/LineGap — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route e, part 4): one step of the tree with a base which is not
  flat.
    fo_G     for a plaquette whose sides in the direction of the walk have y = 1, the part of first order of the form is x₁·v₂ − P·v₄
    cur      so |x₁·v₂ − v₄|² ≤ 2 |x₁·v₂ − P·v₄|² + 8 |P_v|² |v₄|²: the covariant difference by the curl
    mxi      the largest of finitely many numbers
    line     **along a walk of m steps with |D A(z_i)|² ≤ 2 g + 8 p |A(z_i)|², 32 m² p ≤ 1 and |A|² ≤ b at the end: |A|² ≤ 8 m² g + 4 b on the
             whole walk**
  The holonomies do not enter: the constants are the same for commuting and for not commuting ones.  The base plaquettes have to be within
  1/(32 m²) of 1, which follows from a small energy (ym/BaseNear).  The three directions of the tree are not put together here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkGap

namespace LineGap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap (H4 V3 qn qm qc nr cr)
open SheetSum (qo qa qg)
open RectStokes
open SU2Char (cN cN_add)
open CurlMove (m1 plq)
open PlaqBack (fo rd)
open AdGap (rot df3)
open CovGap (it dd)

/-- twice a number -/
def db (x : Q) : Q := ratR.add x x

/-- the terms of first order of a plaquette, two sides 1 -/
theorem alg (x P W : H4 Q) (y2 y4 : H4 Q) :
    (qa ratR (qa ratR (qa ratR (qa ratR (qa ratR (m1 ratR (qo ratR)) (m1 ratR (cj ratR x y2))) (m1 ratR (cj ratR W (qc ratR (qo ratR))))) (m1 ratR (cj ratR P (qc ratR y4)))) (m1 ratR P))
      (qg ratR (qa ratR (qa ratR (qa ratR (qa ratR (m1 ratR (qo ratR)) (m1 ratR (cj ratR x (qo ratR)))) (m1 ratR (cj ratR W (qc ratR (qo ratR))))) (m1 ratR (cj ratR P (qc ratR (qo ratR))))) (m1 ratR P)))).v =
      df3 ratR (rot ratR x y2.v) (rot ratR P y4.v) := by
  generalize m1 ratR (cj ratR W (qc ratR (qo ratR))) = r
  apply CovGap.v3_ext <;>
  · cases x with | mk x0 v =>
    cases v
    cases P with | mk p0 v =>
    cases v
    cases y2 with | mk y0 v =>
    cases v
    cases y4 with | mk z0 v =>
    cases v
    cases r with | mk r0 v =>
    cases v
    dsimp only [AdGap.rot, AdGap.df3, CurlMove.m1, SheetSum.qa, SheetSum.qg, SheetSum.qo, RectStokes.cj, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
    lib_ring

/-- **the curl when the sides along the walk are 1** -/
theorem fo_G (x y : Nat → H4 Q) (ux : ∀ l, qn ratR (x l) = ratR.one) (p : Nat × Nat × Nat × Nat) (y1 : y p.1 = qo ratR) (y3 : y p.2.2.1 = qo ratR) :
    (qa ratR (fo ratR x (rd ratR x y) p) (qg ratR (fo ratR x (rd ratR x (fun _ => qo ratR)) p))).v =
      df3 ratR (rot ratR (x p.1) (y p.2.1).v) (rot ratR (plq ratR x p) (y p.2.2.2).v) := by
  rw [LinkGap.fo_y x y ux p, LinkGap.fo_y x (fun _ => qo ratR) ux p, y1, y3]
  exact alg _ _ _ _ _

/-- **the covariant difference by the curl** -/
theorem cur (P : H4 Q) (uP : qn ratR P = ratR.one) (a v : V3 Q) (g p : Q) (hg : ratO.le (nr ratR (df3 ratR a (rot ratR P v))) g) (hp : ratO.le (nr ratR P.v) p) :
    ratO.le (nr ratR (df3 ratR a v)) (ratR.add (db g) (db (db (db (ratR.mul p (nr ratR v)))))) := by
  have s := LinkGap.src (df3 ratR a v) (df3 ratR a (rot ratR P v)) (df3 ratR v (rot ratR P v)) (by
    generalize rot ratR P v = w
    apply CovGap.v3_ext <;>
    · cases a
      cases v
      cases w
      dsimp only [AdGap.df3, TwistGap.ad, TwistGap.ng]
      lib_ring)
  have e : nr ratR (df3 ratR v (rot ratR P v)) = nr ratR (df3 ratR (rot ratR P v) v) := by
    generalize rot ratR P v = w
    cases v
    cases w
    dsimp only [AdGap.df3, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
    lib_ring
  rw [e, AdGap.ad_sq ratR P v uP] at s
  -- |P_v × v|² ≤ |P_v|² |v|²
  have c : ratO.le (nr ratR (cr ratR P.v v)) (ratR.mul (nr ratR P.v) (nr ratR v)) := of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO (TwistGap.dot ratR P.v v)) (by
    generalize P.v = u
    cases u
    cases v
    dsimp only [TwistGap.nr, TwistGap.dot, TwistGap.cr]
    lib_ring)
  have c1 := to_sub ratR ratO _ _ c
  have c2 := ratO.mul_nonneg _ _ (TwistGap.nr0 ratR ratO v) (to_sub ratR ratO _ _ hp)
  have c3 := nn_add ratR ratO _ _ c1 c2
  have g1 := to_sub ratR ratO _ _ hg
  have c4 := nn_add ratR ratO _ _ c3 c3
  have c8 := nn_add ratR ratO _ _ c4 c4
  refine ratO.le_trans _ _ _ s (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ g1 g1) (nn_add ratR ratO _ _ c8 c8)) ?_)
  unfold db AdGap.f4
  generalize nr ratR (df3 ratR a (rot ratR P v)) = x1
  generalize nr ratR (cr ratR P.v v) = x2
  generalize nr ratR P.v = x3
  generalize nr ratR v = x4
  lib_ring

/-- the largest number -/
theorem mxi (f : Nat → Q) : ∀ m, ∃ i, i ≤ m ∧ ∀ j, j ≤ m → ratO.le (f j) (f i)
  | 0 => ⟨0, Nat.le_refl 0, fun j h => by
    cases Nat.eq_zero_of_le_zero h
    exact ratO.le_refl _⟩
  | m + 1 => by
    obtain ⟨i, hi, h⟩ := mxi f m
    cases ratO.le_total (f i) (f (m + 1)) with
    | inl g => exact ⟨m + 1, Nat.le_refl _, fun j hj => match Nat.lt_or_ge j (m + 1) with
      | .inl k => ratO.le_trans _ _ _ (h j (Nat.le_of_lt_succ k)) g
      | .inr k => by
        cases Nat.le_antisymm hj k
        exact ratO.le_refl _⟩
    | inr g => exact ⟨i, Nat.le_succ_of_le hi, fun j hj => match Nat.lt_or_ge j (m + 1) with
      | .inl k => h j (Nat.le_of_lt_succ k)
      | .inr k => by
        cases Nat.le_antisymm hj k
        exact g⟩

theorem it_ad {A : Type} (σ : A → A) (z : A) (i : Nat) : ∀ j, it σ j (it σ i z) = it σ (i + j) z
  | 0 => rfl
  | j + 1 => congrArg σ (it_ad σ z i j)

/-- **one step of the tree, the error absorbed** -/
theorem line {A : Type} (σ : A → A) (U : A → H4 Q) (uU : ∀ z, qn ratR (U z) = ratR.one) (F : A → V3 Q) (z : A) (m : Nat) (g p b : Q)
    (g0 : ratO.le ratR.zero g) (p0 : ratO.le ratR.zero p)
    (h : ∀ i, i < m → ratO.le (dd σ U F (it σ i z)) (ratR.add (db g) (db (db (db (ratR.mul p (nr ratR (F (it σ i z)))))))))
    (hb : ratO.le (nr ratR (F (it σ m z))) b) (hs : ratO.le (db (db (db (db (db (ratR.mul (ratR.mul (cN ratR m) (cN ratR m)) p)))))) ratR.one) :
    ∀ j, j ≤ m → ratO.le (nr ratR (F (it σ j z))) (ratR.add (db (db (db (ratR.mul (ratR.mul (cN ratR m) (cN ratR m)) g)))) (db (db b))) := by
  obtain ⟨i, hi, hx⟩ := mxi (fun i => nr ratR (F (it σ i z))) m
  obtain ⟨k, e⟩ := ConcHalf.le_ex i m hi
  have M0 : ratO.le ratR.zero (nr ratR (F (it σ i z))) := TwistGap.nr0 ratR ratO _
  have l := LinkGap.lev σ U uU F (it σ i z) k (ratR.add (db g) (db (db (db (ratR.mul p (nr ratR (F (it σ i z)))))))) b (fun j hj => by
    have lt : i + j < m := by
      rw [e]
      exact Nat.add_lt_add_left hj i
    rw [it_ad]
    have a := h (i + j) lt
    have c := ratO.mul_nonneg _ _ p0 (to_sub ratR ratO _ _ (hx (i + j) (Nat.le_of_lt lt)))
    have c2 := nn_add ratR ratO _ _ c c
    have c4 := nn_add ratR ratO _ _ c2 c2
    refine ratO.le_trans _ _ _ a (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ c4 c4) ?_)
    unfold db
    generalize nr ratR (F (it σ (i + j) z)) = x1
    generalize nr ratR (F (it σ i z)) = x2
    lib_ring) (by
    rw [it_ad, ← e]
    exact hb)
  have ce : cN ratR m = ratR.add (cN ratR i) (cN ratR k) := by
    rw [e]
    exact cN_add ratR i k
  have ci := B2Box.cN_nn ratR ratO IntBox.one_nn' i
  have ck := B2Box.cN_nn ratR ratO IntBox.one_nn' k
  -- the square of m against the one of k
  have d0 := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ ci ck) (ratO.mul_nonneg _ _ ci ck)) (ratO.mul_nonneg _ _ ci ci)
  have pm := ratO.mul_nonneg _ _ p0 M0
  have pm2 := nn_add ratR ratO _ _ pm pm
  have pm4 := nn_add ratR ratO _ _ pm2 pm2
  have t0 := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ g0 g0) (nn_add ratR ratO _ _ pm4 pm4)
  have w := ratO.mul_nonneg _ _ d0 t0
  have l' := nn_add ratR ratO _ _ (to_sub ratR ratO _ _ l) (nn_add ratR ratO _ _ w w)
  have s := ratO.mul_nonneg _ _ M0 (to_sub ratR ratO _ _ hs)
  intro j hj
  refine ratO.le_trans _ _ _ (hx j hj) (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ l' l') s) ?_)
  rw [ce]
  unfold db
  generalize nr ratR (F (it σ i z)) = x
  generalize cN ratR i = c
  generalize cN ratR k = c'
  lib_ring

end LineGap
#print axioms LineGap.alg
#print axioms LineGap.fo_G
#print axioms LineGap.cur
#print axioms LineGap.mxi
#print axioms LineGap.it_ad
#print axioms LineGap.line
