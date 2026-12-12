/-
  stmt/clay/AngleR — T45C-b5b: the angle of a small real sine value.
  clampQ b x clips a rational to [−b, b] by exact sign decisions (|clampQ b x| ≤ b, clamp_abs), and moves x by at
  most e when |x| ≤ b + e (clamp_close).  Hence for a real s with |s| ≤ 1/6 (as reals: |s_n| ≤ 1/6 + e eventually,
  for every e > 0) the clipped sequence is the same real (clamp_eqv), is Cauchy (cauchy_of_eqv), and satisfies the
  bisection hypothesis of stmt/clay/Angle (|3 s_n| ≤ 1/2).  angle_small: for X in the Lie algebra of SU(2) with
  |delta| ≤ 1 there is a real θ with |θ_n| ≤ 1/2 and S(θ) = s as reals (S = RExpE.sS).  Lean 4 core only, no axioms.
-/
import stmt.clay.Angle

namespace Open.YangMillsC.AngleR

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.PowSU2 Open.YangMillsC.CosSin Open.YangMillsC.Bisect Open.YangMillsC.RExpE Open.YangMillsC.Angle

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos

/-- clip x to [−b, b] -/
def clampQ (b x : Q) : Q :=
  cond (sgnB (ratR.add x b)) (cond (sgnB (sub ratR b x)) x b) (ratR.neg b)

theorem clamp_abs {b : Q} (hb : ratPos.nn b) (x : Q) : Cl b (clampQ b x) ratR.zero := by
  unfold clampQ
  cases h1 : sgnB (ratR.add x b) with
  | false => exact abs_neg (abs_self hb)
  | true =>
    cases h2 : sgnB (sub ratR b x) with
    | false => exact abs_self hb
    | true =>
      have p1 := sgnB_t _ h1
      have p2 := sgnB_t _ h2
      constructor
      · show ratPos.nn (sub ratR b (sub ratR x ratR.zero))
        rw [show sub ratR b (sub ratR x ratR.zero) = sub ratR b x by unfold sub; lib_ring]; exact p2
      · show ratPos.nn (sub ratR b (sub ratR ratR.zero x))
        rw [show sub ratR b (sub ratR ratR.zero x) = ratR.add x b by unfold sub; lib_ring]; exact p1

theorem clamp_close {b e x : Q} (he : ratPos.nn e) (hx : Cl (ratR.add b e) x ratR.zero) : Cl e (clampQ b x) x := by
  unfold clampQ
  have hx1 : ratPos.nn (sub ratR (ratR.add b e) (sub ratR x ratR.zero)) := hx.1
  have hx2 : ratPos.nn (sub ratR (ratR.add b e) (sub ratR ratR.zero x)) := hx.2
  cases h1 : sgnB (ratR.add x b) with
  | false =>
    have q := sgnB_f _ h1
    constructor
    · show ratPos.nn (sub ratR e (sub ratR (ratR.neg b) x))
      rw [show sub ratR e (sub ratR (ratR.neg b) x) = sub ratR (ratR.add b e) (sub ratR ratR.zero x) by
        unfold sub; lib_ring]
      exact hx2
    · show ratPos.nn (sub ratR e (sub ratR x (ratR.neg b)))
      rw [show sub ratR e (sub ratR x (ratR.neg b)) = ratR.add e (ratR.neg (ratR.add x b)) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ he q
  | true =>
    cases h2 : sgnB (sub ratR b x) with
    | false =>
      have q := sgnB_f _ h2
      constructor
      · show ratPos.nn (sub ratR e (sub ratR b x))
        rw [show sub ratR e (sub ratR b x) = ratR.add e (ratR.neg (sub ratR b x)) by unfold sub; lib_ring]
        exact ratPos.nn_add _ _ he q
      · show ratPos.nn (sub ratR e (sub ratR x b))
        rw [show sub ratR e (sub ratR x b) = sub ratR (ratR.add b e) (sub ratR x ratR.zero) by unfold sub; lib_ring]
        exact hx1
    | true => exact close_refl ratR ratPos he x

/-- |s| ≤ b as a real -/
def AbsLe (b : Q) (s : RS) : Prop :=
  ∀ e, PosE ratR ratPos e → ∃ N, ∀ n, N ≤ n → Cl (ratR.add b e) (s n) ratR.zero

theorem clamp_eqv (b : Q) (s : RS) (h : AbsLe b s) : REq (fun n => clampQ b (s n)) s := by
  intro e he
  obtain ⟨N, hN⟩ := h e he
  exact ⟨N, fun n hn => clamp_close he.1 (hN n hn)⟩

theorem cauchy_of_eqv {s t : RS} (hs : RCauchy s) (h : REq t s) : RCauchy t := by
  intro e he
  have hh := half_pos ratR ratPos ratOF he
  have hq := half_pos ratR ratPos ratOF hh
  obtain ⟨N1, h1⟩ := hs _ hh
  obtain ⟨N2, h2⟩ := h _ hq
  refine ⟨N1 + N2, fun m n hm hn => ?_⟩
  have a := h2 m (le_r hm)
  have b := h2 n (le_r hn)
  have c := h1 m n (le_l hm) (le_l hn)
  have d := close_tri ratR ratPos (close_tri ratR ratPos a c) (close_symm ratR ratPos b)
  have k : ratR.add (ratR.add (half ratR ratPos ratOF (half ratR ratPos ratOF e)) (half ratR ratPos ratOF e))
      (half ratR ratPos ratOF (half ratR ratPos ratOF e)) = e := by
    rw [show ratR.add (ratR.add (half ratR ratPos ratOF (half ratR ratPos ratOF e)) (half ratR ratPos ratOF e))
      (half ratR ratPos ratOF (half ratR ratPos ratOF e)) =
      ratR.add (ratR.add (half ratR ratPos ratOF (half ratR ratPos ratOF e)) (half ratR ratPos ratOF (half ratR ratPos ratOF e)))
        (half ratR ratPos ratOF e) by lib_ring]
    rw [half_add ratR ratPos ratOF hh, half_add ratR ratPos ratOF he]
  rw [k] at d
  exact d

/-- 1/6 -/
def c6 : Q := ratR.mul hf (invQ three)

theorem nn_c6 : ratPos.nn c6 := ⟨1, rfl⟩

theorem three_c6 : ratR.mul three c6 = hf := rfl

/-- **the angle of a small sine value** -/
theorem angle_small (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (s : RS) (hsC : RCauchy s) (hsm : AbsLe c6 s) :
    ∃ θ : RS, RCauchy θ ∧ (∀ n, Cl hf (θ n) ratR.zero) ∧ REq (sS X θ) s := by
  let t : RS := fun n => clampQ c6 (s n)
  have hte : REq t s := clamp_eqv c6 s hsm
  have htC : RCauchy t := cauchy_of_eqv hsC hte
  have ht3 : ∀ n, Cl hf (ratR.mul three (t n)) ratR.zero := by
    intro n
    have h := close_mul ratR ratPos ratOF h10 (abs_self (a := three) ⟨3, rfl⟩) (clamp_abs nn_c6 (s n))
    rw [three_c6] at h
    exact h
  have hs := hs_small X hd t ht3
  exact ⟨theta X t, theta_cauchy X hd t htC hs, theta_abs X hd t hs,
    eqv_trans ratR ratPos ratOF (theta_sS X hd t hs) hte⟩

end Open.YangMillsC.AngleR

#print axioms Open.YangMillsC.AngleR.clamp_abs
#print axioms Open.YangMillsC.AngleR.clamp_close
#print axioms Open.YangMillsC.AngleR.clamp_eqv
#print axioms Open.YangMillsC.AngleR.cauchy_of_eqv
#print axioms Open.YangMillsC.AngleR.nn_c6
#print axioms Open.YangMillsC.AngleR.three_c6
#print axioms Open.YangMillsC.AngleR.angle_small
