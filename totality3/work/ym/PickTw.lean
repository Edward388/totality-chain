/-
  ym/PickTw — T45, CL1-b3 (Band0, region of BandP, step 47m-15ae): every twist in the upper half circle is near a power of the point g of ym/GoodPt.
    grow     1 − Re g^(2^i) at least doubles with i as long as Re g^(2^i) ≥ 0; so the step ω = g^(2^(j+2)) is short, |ω − 1|² ≤ 4 / 2^e
    ivt      the first number n at which Re ω^n goes below the given number
    pick     **for every δ > 0 there are η > 0 and e, such that for each g with Good (j + e + 1) g and g^(2^(j+e+2)) near − 1 up to η and each point (c, d) of the
             circle with d ≥ 0 there is m ≤ 2^e with (g^m)^(2^(j+2)) near (c, d) up to δ**
  η and e depend neither on j nor on (c, d).  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GoodPt
import ym.CutSharp

namespace PickTw

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing RadMom
open UVRec (to_sub of_cert nn_add)
open HalfOb RingForm PowTree OnePt GoodPt
open NumSys (nj)

/-- 1 − Re z -/
def E (z : Q × Q) : Q := ratR.add ratR.one (ratR.neg z.1)

theorem e_sq (z : Q × Q) (h : C1 z) (h0 : ratO.le ratR.zero z.1) : ratO.le (ratR.add (E z) (E z)) (E (sq z)) := by
  have a := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (co1 _ _ h).1) h0
  unfold C1 at h
  have q : ratR.add (E (sq z)) (ratR.neg (ratR.add (E z) (E z))) = ratR.add (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg z.1)) z.1) (ratR.mul (ratR.add ratR.one (ratR.neg z.1)) z.1)) (ratR.add (ratR.add (ratR.mul z.1 z.1) (ratR.mul z.2 z.2)) (ratR.neg ratR.one)) := by
    unfold E sq
    dsimp only
    lib_ring
  rw [h] at q
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a a) (q.trans (by lib_ring))

theorem grow (g : Q × Q) (hg : C1 g) (i : Nat) : ∀ e, (∀ k, k < e → ratO.le ratR.zero (dq (i + k) g).1) → ratO.le (ratR.mul (SU2Char.cN ratR (nj e 1)) (E (dq i g))) (E (dq (i + e) g))
  | 0, _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul (ratR.add ratR.one ratR.zero) (E (dq i g)) = E (dq i g)
    lib_ring)
  | e + 1, h => by
    have a := grow g hg i e (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have b := e_sq (dq (i + e) g) (c1_d g hg _) (h e (Nat.lt_succ_self e))
    refine ratO.le_trans _ _ _ ?_ b
    show ratO.le (ratR.mul (SU2Char.cN ratR (nj e 1 + nj e 1)) (E (dq i g))) _
    rw [SU2Char.cN_add]
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ a)) (by lib_ring)

theorem ivt (c : Q) (f : Nat → Q) (h : ratO.le c (f 0)) : ∀ M, (∃ n, n < M ∧ ratO.le c (f n) ∧ ratO.le (f (n + 1)) c) ∨ ratO.le c (f M)
  | 0 => Or.inr h
  | M + 1 => by
    cases ivt c f h M with
    | inl x =>
      obtain ⟨n, a, b⟩ := x
      exact Or.inl ⟨n, Nat.lt_succ_of_lt a, b⟩
    | inr x =>
      cases ratO.le_total c (f (M + 1)) with
      | inl y => exact Or.inr y
      | inr y => exact Or.inl ⟨M, Nat.lt_succ_self M, x, y⟩

/-- one step of the powers -/
theorem step_l (w z : Q × Q) (hw : C1 w) (hz : C1 z) (η : Q) (h0 : ratO.le ratR.zero η) (h : ratO.le (ratR.add (E w) (E w)) (ratR.mul η η)) : ab ratR ratO (ratR.add (cm w z).1 (ratR.neg z.1)) η := by
  refine SphPos.sq_ab _ _ h0 (ratO.le_trans _ _ _ ?_ h)
  unfold C1 at hw hz
  have q : ratR.add (ratR.mul (ratR.add (ratR.mul z.1 z.1) (ratR.mul z.2 z.2)) (ratR.add (ratR.add (ratR.add (ratR.mul w.1 w.1) (ratR.mul w.2 w.2)) ratR.one) (ratR.neg (ratR.add w.1 w.1)))) (ratR.neg (ratR.mul (ratR.add (cm w z).1 (ratR.neg z.1)) (ratR.add (cm w z).1 (ratR.neg z.1)))) =
      ratR.mul (ratR.add (ratR.mul z.1 w.2) (ratR.mul z.2 (ratR.add w.1 (ratR.neg ratR.one)))) (ratR.add (ratR.mul z.1 w.2) (ratR.mul z.2 (ratR.add w.1 (ratR.neg ratR.one)))) := by
    unfold cm
    dsimp only
    lib_ring
  rw [hw, hz] at q
  refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO _) (Eq.trans ?_ q)
  unfold E
  lib_ring

theorem sqd (x y B : Q) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y) (a : ratO.le (ratR.add (ratR.mul x x) (ratR.neg (ratR.mul y y))) B) (b : ratO.le (ratR.add (ratR.mul y y) (ratR.neg (ratR.mul x x))) B) :
    ratO.le (ratR.mul (ratR.add x (ratR.neg y)) (ratR.add x (ratR.neg y))) B := by
  cases ratO.le_total y x with
  | inl h =>
    have k := ratO.mul_nonneg _ _ hy (to_sub ratR ratO _ _ h)
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (nn_add ratR ratO _ _ k k)) (by lib_ring)
  | inr h =>
    have k := ratO.mul_nonneg _ _ hx (to_sub ratR ratO _ _ h)
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b) (nn_add ratR ratO _ _ k k)) (by lib_ring)

/-- near real parts give near points in the upper half -/
theorem up_near (δ η : Q) (hδ : ratO.le ratR.zero δ) (h1 : ratO.le η δ) (h2 : ratO.le (ratR.add η η) (ratR.mul δ δ)) (z w : Q × Q) (hz : C1 z) (hw : C1 w) (z0 : ratO.le ratR.zero z.2) (w0 : ratO.le ratR.zero w.2)
    (h : ab ratR ratO (ratR.add w.1 (ratR.neg z.1)) η) : Nr δ z.1 z.2 w.1 w.2 := by
  refine TreeFit.nr_ab _ _ _ _ _ (ab_le ratR ratO _ _ _ h h1) (SphPos.sq_ab _ _ hδ (sqd _ _ _ w0 z0 ?_ ?_))
  all_goals
    have a := HomPos.ab_mul2 _ _ _ _ (co1 _ _ hz) h
    have b := HomPos.ab_mul2 _ _ _ _ (co1 _ _ hw) h
    have t := ab_add ratR ratO _ _ _ _ a b
    unfold C1 at hz hw
    have q : ratR.add (ratR.add (ratR.mul z.1 (ratR.add w.1 (ratR.neg z.1))) (ratR.mul w.1 (ratR.add w.1 (ratR.neg z.1)))) (ratR.add (ratR.mul w.2 w.2) (ratR.neg (ratR.mul z.2 z.2))) = ratR.add (ratR.add (ratR.mul w.1 w.1) (ratR.mul w.2 w.2)) (ratR.neg (ratR.add (ratR.mul z.1 z.1) (ratR.mul z.2 z.2))) := by lib_ring
    rw [hz, hw] at q
    generalize ratR.add (ratR.mul z.1 (ratR.add w.1 (ratR.neg z.1))) (ratR.mul w.1 (ratR.add w.1 (ratR.neg z.1))) = s at q t
    generalize ratR.mul w.2 w.2 = u at q ⊢
    generalize ratR.mul z.2 z.2 = v at q ⊢
  · -- u − v = − s ≤ 2 η
    have e : ratR.add u (ratR.neg v) = ratR.neg s := TwCirc.eq_of_sub _ _ (Eq.trans (by lib_ring) (q.trans (by lib_ring)))
    rw [e]
    exact ratO.le_trans _ _ _ t.2 (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h2) (by lib_ring))
  · have e : ratR.add v (ratR.neg u) = s := by
      refine Eq.trans (b := ratR.add s (ratR.neg (ratR.add s (ratR.add u (ratR.neg v))))) (by lib_ring) ?_
      rw [q]
      lib_ring
    rw [e]
    exact ratO.le_trans _ _ _ t.1 (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h2) (by lib_ring))

theorem nj_ge : ∀ N, N ≤ nj N 1
  | 0 => Nat.zero_le _
  | N + 1 => Nat.add_le_add (nj_ge N) (nj_1 N)

theorem cN_mo (a b : Nat) (h : a ≤ b) : ratO.le (SU2Char.cN ratR a) (SU2Char.cN ratR b) := by
  obtain ⟨i, hi⟩ := BoxModes.exi a b h
  rw [← hi, SU2Char.cN_add]
  exact of_cert ratR ratO _ _ _ (SU2CharExp.cN_nn ratR ratO (GaussPos.one_nn ratR ratO) i) (by lib_ring)

/-- a power of two above the number 4 / x -/
theorem big (x : Q) (hx : YMChain.Pos ratR ratO x) : ∃ e, ratO.le (SU2Char.cN ratR 4) (ratR.mul (SU2Char.cN ratR (nj e 1)) x) := by
  obtain ⟨N, hN⟩ := CutSharp.arch (ratR.mul (SU2Char.cN ratR 4) (invQ x))
  have i : ratR.mul x (invQ x) = ratR.one := mul_invQ _ hx.2
  have a := ratO.le_trans _ _ _ hN (cN_mo N _ (nj_ge N))
  refine ⟨N, of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hx.1 (to_sub ratR ratO _ _ a)) ?_⟩
  refine Eq.trans (b := ratR.add (ratR.mul (SU2Char.cN ratR (nj N 1)) x) (ratR.neg (ratR.mul (SU2Char.cN ratR 4) (ratR.mul x (invQ x))))) ?_ (by lib_ring)
  rw [i]
  lib_ring

set_option maxHeartbeats 1000000 in
/-- **the choice of the power** -/
theorem pick (δ : Q) (hδ : YMChain.Pos ratR ratO δ) : ∃ η, YMChain.Pos ratR ratO η ∧ ratO.le η δ ∧ ∃ e, ∀ (j : Nat) (g : Q × Q), Good (j + (e + 1)) g →
    Nr η (ratR.neg ratR.one) ratR.zero (dq (j + (e + 1) + 1) g).1 (dq (j + (e + 1) + 1) g).2 → ∀ z : Q × Q, C1 z → ratO.le ratR.zero z.2 →
    ∃ m, m ≤ nj e 1 ∧ Nr δ z.1 z.2 (dq (j + 2) (cp g m)).1 (dq (j + 2) (cp g m)).2 := by
  have o1 := GaussPos.one_nn ratR ratO
  obtain ⟨h, ph, qh⟩ := hlf _ (HomPos.pos_mul _ _ hδ hδ)
  obtain ⟨η, pη, h1, h2⟩ := SphPos.qmin δ h hδ ph
  have h2' : ratO.le (ratR.add η η) (ratR.mul δ δ) := by
    rw [← qh]
    exact nn2 _ _ h2
  obtain ⟨e, he⟩ := big _ (HomPos.pos_mul _ _ pη pη)
  refine ⟨η, pη, h1, e, fun j g hg hn z hz z0 => ?_⟩
  have pw : ∀ m, dq (j + 2) (cp g m) = cp (dq (j + 2) g) m := fun m => by
    rw [dq_cp, dq_cp, cp_mul, cp_mul, Nat.mul_comm]
  have cw := c1_d g hg.1 (j + 2)
  have eL : j + (e + 1) + 1 = j + 2 + e := by lib_nat
  have last : cp (dq (j + 2) g) (nj e 1) = dq (j + (e + 1) + 1) g := by
    rw [eL, dq_cp g (j + 2), cp_mul, dq_cp g (j + 2 + e), ← nj_nj (j + 2) e, nj_mul (j + 2) (nj e 1), Nat.mul_comm]
  have im : ∀ n, n ≤ nj e 1 → ratO.le ratR.zero (cp (dq (j + 2) g) n).2 := fun n hn => by
    rw [dq_cp, cp_mul]
    refine im0 _ g hg _ ?_
    rw [eL, ← nj_nj (j + 2) e, nj_mul (j + 2) (nj e 1), Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hn
  -- the length of one step
  have sm : ratO.le (ratR.add (E (dq (j + 2) g)) (E (dq (j + 2) g))) (ratR.mul η η) := by
    have a := grow g hg.1 (j + 2) e (fun k hk => (hg.2.1 (j + 2 + k) (by
      have x : j + (e + 1) + 1 = j + 2 + e := eL
      rw [x]
      exact Nat.add_lt_add_left hk _)).1)
    have b := (co1 _ _ (c1_d g hg.1 (j + 2 + e))).2
    have b' : ratO.le (E (dq (j + 2 + e) g)) (ratR.add ratR.one ratR.one) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b) (by
      unfold E
      lib_ring)
    have c := nn2 _ _ (ratO.le_trans _ _ _ a b')
    have he' : ratO.le (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (ratR.mul (SU2Char.cN ratR (nj e 1)) (ratR.mul η η)) := he
    refine B3Box.cancelN ratR ratO (SU2Char.cN ratR (nj e 1)) _ _ (ActLog.cN_pos _ (nj_1 e)) ?_
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c) (to_sub ratR ratO _ _ he')) (by lib_ring)
  have cn := c1_p _ cw
  have z1 := co1 _ _ hz
  have fin : ∀ n, n ≤ nj e 1 → ab ratR ratO (ratR.add (cp (dq (j + 2) g) n).1 (ratR.neg z.1)) η → ∃ m, m ≤ nj e 1 ∧ Nr δ z.1 z.2 (dq (j + 2) (cp g m)).1 (dq (j + 2) (cp g m)).2 := fun n h h' => by
    refine ⟨n, h, ?_⟩
    rw [pw]
    exact up_near δ η hδ.1 h1 h2' z _ hz (cn n) z0 (im n h) h'
  cases ivt z.1 (fun n => (cp (dq (j + 2) g) n).1) z1.1 (nj e 1) with
  | inl x =>
    obtain ⟨n, hn, a, b⟩ := x
    have s := step_l (dq (j + 2) g) (cp (dq (j + 2) g) n) cw (cn n) η pη.1 sm
    have b' : ratO.le (cm (dq (j + 2) g) (cp (dq (j + 2) g) n)).1 z.1 := b
    refine fin n (Nat.le_of_lt hn) ⟨?_, ?_⟩
    · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ s.2) (to_sub ratR ratO _ _ b')) (by lib_ring)
    · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) pη.1) (by lib_ring)
  | inr x =>
    refine fin _ (Nat.le_refl _) ⟨?_, ?_⟩
    · rw [last]
      exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hn.1.1) (to_sub ratR ratO _ _ z1.2)) (by lib_ring)
    · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ x) pη.1) (by lib_ring)

end PickTw
#print axioms PickTw.e_sq
#print axioms PickTw.grow
#print axioms PickTw.ivt
#print axioms PickTw.step_l
#print axioms PickTw.sqd
#print axioms PickTw.up_near
#print axioms PickTw.nj_ge
#print axioms PickTw.cN_mo
#print axioms PickTw.big
#print axioms PickTw.pick
