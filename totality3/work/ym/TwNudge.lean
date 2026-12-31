/-
  ym/TwNudge — T45, CL1-b3 (Band0, region of BandP, step 47m-15s): the twist of a ring replaced by a near one.
  A ring of length m + 1 with the complex field f_x = a_x + i b_x, x ≤ m, closes with f_{m+1} = w f_0, w = c + i s, c² + s² = 1.  Only the last link knows w.
    lk      |x + (w' − w) y|² ≤ |x|² + δ (6 |x|² + 8 |y|²) if |c' − c|, |s' − s| ≤ δ ≤ 1
    nudge   **E_{w'}(f) ≤ E_w(f) + 32 δ Σ_{x ≤ m} |f_x|²**, with a constant which does not contain the length
  Together with ym/TwCirc this is for the diagonal form of a ring of length 2^j over the rational numbers up to any error; the repetition is not carried out here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TwCirc

namespace TwNudge

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open PivFun (su)
open ModeSum (su_ext su_one su_nn)
open TwCirc

/-- 2 d x y ≤ 3 δ (x² + y²) for − δ ≤ d ≤ δ -/
theorem crs (δ d x y : Q) (δ0 : ratO.le ratR.zero δ) (h1 : ratO.le d δ) (h2 : ratO.le (ratR.neg δ) d) :
    ratO.le (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul d (ratR.mul x y))) (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) ratR.one) (ratR.mul δ (ratR.add (ratR.mul x x) (ratR.mul y y)))) := by
  have a := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h1) (TwistGap.sq0 ratR ratO (ratR.add x y))
  have b := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h2) (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO x) (TwistGap.sq0 ratR ratO y))
  have c := ratO.mul_nonneg _ _ δ0 (TwistGap.sq0 ratR ratO (ratR.add x (ratR.neg y)))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a (nn_add ratR ratO _ _ b c)) ?_
  lib_ring

/-- d² ≤ δ -/
theorem dsq (δ d : Q) (δ0 : ratO.le ratR.zero δ) (δ1 : ratO.le δ ratR.one) (h1 : ratO.le d δ) (h2 : ratO.le (ratR.neg δ) d) : ratO.le (ratR.mul d d) δ := by
  have a := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h1) (to_sub ratR ratO _ _ h2)
  have b := ratO.mul_nonneg _ _ δ0 (to_sub ratR ratO _ _ δ1)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
  lib_ring

def two : Q := ratR.add ratR.one ratR.one
def six : Q := ratR.add two (ratR.add two two)
def eit : Q := ratR.add six two

/-- **one link** -/
theorem lk (δ p q U V x y : Q) (δ0 : ratO.le ratR.zero δ) (δ1 : ratO.le δ ratR.one) (p1 : ratO.le p δ) (p2 : ratO.le (ratR.neg δ) p) (q1 : ratO.le q δ) (q2 : ratO.le (ratR.neg δ) q) :
    ratO.le (n2 (ratR.add U (ratR.add (ratR.mul p x) (ratR.neg (ratR.mul q y)))) (ratR.add V (ratR.add (ratR.mul p y) (ratR.mul q x))))
      (ratR.add (n2 U V) (ratR.mul δ (ratR.add (ratR.mul six (n2 U V)) (ratR.mul eit (n2 x y))))) := by
  have a1 := to_sub ratR ratO _ _ (crs δ p U x δ0 p1 p2)
  have a2 := to_sub ratR ratO _ _ (crs δ q U (ratR.neg y) δ0 q1 q2)
  have a3 := to_sub ratR ratO _ _ (crs δ p V y δ0 p1 p2)
  have a4 := to_sub ratR ratO _ _ (crs δ q V x δ0 q1 q2)
  have n0 : ratO.le ratR.zero (n2 x y) := nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO x) (TwistGap.sq0 ratR ratO y)
  have b1 := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (dsq δ p δ0 δ1 p1 p2)) n0
  have b2 := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (dsq δ q δ0 δ1 q1 q2)) n0
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a1 a2) (nn_add ratR ratO _ _ a3 a4)) (nn_add ratR ratO _ _ b1 b2)) ?_
  unfold n2 eit six two
  lib_ring

/-- |u − v|² ≤ 2 |u|² + 2 |v|² -/
theorem par (u u' v v' : Q) : ratO.le (n2 (ratR.add u (ratR.neg v)) (ratR.add u' (ratR.neg v'))) (ratR.mul two (ratR.add (n2 u u') (n2 v v'))) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO (ratR.add u v)) (TwistGap.sq0 ratR ratO (ratR.add u' v'))) ?_
  unfold n2 two
  lib_ring

/-- **the ring with the near twist** -/
theorem nudge (m : Nat) (δ c s c' s' : Q) (δ0 : ratO.le ratR.zero δ) (δ1 : ratO.le δ ratR.one) (h : ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one)
    (p1 : ratO.le (ratR.add c' (ratR.neg c)) δ) (p2 : ratO.le (ratR.neg δ) (ratR.add c' (ratR.neg c))) (q1 : ratO.le (ratR.add s' (ratR.neg s)) δ) (q2 : ratO.le (ratR.neg δ) (ratR.add s' (ratR.neg s)))
    (a b a' b' : Nat → Q) (ea : ∀ x, x < m + 1 → a' x = a x) (eb : ∀ x, x < m + 1 → b' x = b x)
    (ta : a (m + 1) = ratR.add (ratR.mul c (a 0)) (ratR.neg (ratR.mul s (b 0)))) (tb : b (m + 1) = ratR.add (ratR.mul c (b 0)) (ratR.mul s (a 0)))
    (ta' : a' (m + 1) = ratR.add (ratR.mul c' (a 0)) (ratR.neg (ratR.mul s' (b 0)))) (tb' : b' (m + 1) = ratR.add (ratR.mul c' (b 0)) (ratR.mul s' (a 0))) :
    ratO.le (en (m + 1) a' b') (ratR.add (en (m + 1) a b) (ratR.mul (ratR.mul (ratR.mul two (ratR.mul two eit)) δ) (su (m + 1) (fun x => n2 (a x) (b x))))) := by
  have n0 : ∀ u v : Q, ratO.le ratR.zero (n2 u v) := fun u v => nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO u) (TwistGap.sq0 ratR ratO v)
  have r : su m (fun x => n2 (df a' x) (df b' x)) = su m (fun x => n2 (df a x) (df b x)) := su_ext m _ _ (fun x hx => by
    unfold df
    rw [ea x (Nat.lt_succ_of_lt hx), eb x (Nat.lt_succ_of_lt hx), ea (x + 1) (Nat.succ_lt_succ hx), eb (x + 1) (Nat.succ_lt_succ hx)])
  have o0 := su_one (m + 1) (fun x => n2 (a x) (b x)) (fun x _ => n0 _ _) 0 (Nat.succ_pos m)
  have om := su_one (m + 1) (fun x => n2 (a x) (b x)) (fun x _ => n0 _ _) m (Nat.lt_succ_self m)
  have l := lk δ (ratR.add c' (ratR.neg c)) (ratR.add s' (ratR.neg s)) (df a m) (df b m) (a 0) (b 0) δ0 δ1 p1 p2 q1 q2
  have w := par (a (m + 1)) (b (m + 1)) (a m) (b m)
  have k : n2 (a (m + 1)) (b (m + 1)) = n2 (a 0) (b 0) := by
    rw [ta, tb]
    unfold n2
    generalize a 0 = x
    generalize b 0 = y
    have e : ratR.add (ratR.mul (ratR.add (ratR.mul c x) (ratR.neg (ratR.mul s y))) (ratR.add (ratR.mul c x) (ratR.neg (ratR.mul s y)))) (ratR.mul (ratR.add (ratR.mul c y) (ratR.mul s x)) (ratR.add (ratR.mul c y) (ratR.mul s x))) =
        ratR.mul (ratR.add (ratR.mul c c) (ratR.mul s s)) (ratR.add (ratR.mul x x) (ratR.mul y y)) := by lib_ring
    rw [e, h, ratR.one_mul]
  have da : df a' m = ratR.add (df a m) (ratR.add (ratR.mul (ratR.add c' (ratR.neg c)) (a 0)) (ratR.neg (ratR.mul (ratR.add s' (ratR.neg s)) (b 0)))) := by
    unfold df
    rw [ea m (Nat.lt_succ_self m), ta, ta']
    generalize a 0 = x
    generalize b 0 = y
    generalize a m = z
    lib_ring
  have db : df b' m = ratR.add (df b m) (ratR.add (ratR.mul (ratR.add c' (ratR.neg c)) (b 0)) (ratR.mul (ratR.add s' (ratR.neg s)) (a 0))) := by
    unfold df
    rw [eb m (Nat.lt_succ_self m), tb, tb']
    generalize a 0 = x
    generalize b 0 = y
    generalize b m = z
    lib_ring
  show ratO.le (ratR.add (n2 (df a' m) (df b' m)) (su m (fun x => n2 (df a' x) (df b' x)))) (ratR.add (ratR.add (n2 (df a m) (df b m)) (su m (fun x => n2 (df a x) (df b x)))) (ratR.mul (ratR.mul (ratR.mul two (ratR.mul two eit)) δ) (su (m + 1) (fun x => n2 (a x) (b x)))))
  rw [r, da, db]
  rw [k] at w
  have w : ratO.le (n2 (df a m) (df b m)) (ratR.mul two (ratR.add (n2 (a 0) (b 0)) (n2 (a m) (b m)))) := w
  generalize su (m + 1) (fun x => n2 (a x) (b x)) = T at o0 om ⊢
  generalize su m (fun x => n2 (df a x) (df b x)) = R
  generalize n2 (ratR.add (df a m) (ratR.add (ratR.mul (ratR.add c' (ratR.neg c)) (a 0)) (ratR.neg (ratR.mul (ratR.add s' (ratR.neg s)) (b 0))))) (ratR.add (df b m) (ratR.add (ratR.mul (ratR.add c' (ratR.neg c)) (b 0)) (ratR.mul (ratR.add s' (ratR.neg s)) (a 0)))) = L at l ⊢
  generalize n2 (df a m) (df b m) = D at l w ⊢
  generalize n2 (a 0) (b 0) = N0 at l w o0
  generalize n2 (a m) (b m) = N1 at w om
  have o1 := GaussPos.one_nn ratR ratO
  have t0 : ratO.le ratR.zero two := nn_add ratR ratO _ _ o1 o1
  have s0 : ratO.le ratR.zero six := nn_add ratR ratO _ _ t0 (nn_add ratR ratO _ _ t0 t0)
  have e0 : ratO.le ratR.zero eit := nn_add ratR ratO _ _ s0 t0
  -- D ≤ 2 (N0 + N1), so 6 D + 8 N0 ≤ 20 N0 + 12 N1 ≤ 32 T
  have z1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ δ0 s0) (to_sub ratR ratO _ _ w)
  have z2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ δ0 (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ s0 t0) e0)) (to_sub ratR ratO _ _ o0)
  have z3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ δ0 (ratO.mul_nonneg _ _ s0 t0)) (to_sub ratR ratO _ _ om)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ l) (nn_add ratR ratO _ _ z1 (nn_add ratR ratO _ _ z2 z3))) ?_
  unfold eit six two
  lib_ring

end TwNudge
#print axioms TwNudge.crs
#print axioms TwNudge.dsq
#print axioms TwNudge.lk
#print axioms TwNudge.par
#print axioms TwNudge.nudge
