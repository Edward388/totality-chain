/-
  stmt/clay/CosEq — T45C-b5b: the angle of a point (c, s) of the unit circle with c ≥ 0 and |s| ≤ 1/6.
  For X in the Lie algebra of SU(2) with det X = 1 (dl X = 1, so C² + S² = 1 by RPyth) and reals c, s with
  c² + s² = 1, c ≥ 0, |s| ≤ 1/6, the angle θ of stmt/clay/AngleR (S(θ) = s, |θ_n| ≤ 1/2) also has C(θ) = c:
  C ≥ 3/4 (CosPos) and c ≥ −1/4 eventually give C + c ≥ 1/2, and |C − c| ≤ 2 |C² − c²| (sq_diff), while
  C² − c² = (C² + S² − 1) − (S² − s²) − (c² + s² − 1) → 0 (|S| ≤ 1 by the slope bound, S_bnd).
  angle_point: ∃ θ real, |θ_n| ≤ 1/2, C(θ) = c and S(θ) = s.  Lean 4 core only, no axioms.
-/
import stmt.clay.AngleR
import stmt.clay.CosPos

namespace Open.YangMillsC.CosEq

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.PowSU2 Open.YangMillsC.CosSin Open.YangMillsC.Pyth Open.YangMillsC.SinSlope Open.YangMillsC.RExpE
  Open.YangMillsC.Bisect Open.YangMillsC.Angle Open.YangMillsC.AngleR Open.YangMillsC.CosPos

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos

/-- |C − c| ≤ 2 |C² − c²| when C + c ≥ 1/2 -/
theorem sq_diff {C c E : Q} (hE : ratPos.nn E) (hu : Le hf (ratR.add C c))
    (h : Cl E (sub ratR (ratR.mul C C) (ratR.mul c c)) ratR.zero) : Cl (ratR.mul (LibCauchy.two ratR) E) C c := by
  have k := hf_two
  have h1 : ratPos.nn (sub ratR E (sub ratR (sub ratR (ratR.mul C C) (ratR.mul c c)) ratR.zero)) := h.1
  have h2 : ratPos.nn (sub ratR E (sub ratR ratR.zero (sub ratR (ratR.mul C C) (ratR.mul c c)))) := h.2
  have hu' : ratPos.nn (sub ratR (ratR.add C c) hf) := hu
  have h2E : ratPos.nn (ratR.mul (LibCauchy.two ratR) E) := ratPos.nn_mul _ _ ⟨2, rfl⟩ hE
  have z : ∀ d : Q, ratR.mul d (sub ratR (ratR.mul hf (LibCauchy.two ratR)) ratR.one) = ratR.zero := by
    intro d; rw [k]; unfold sub; lib_ring
  cases hs : sgnB (sub ratR C c) with
  | true =>
    have q := sgnB_t _ hs
    constructor
    · show ratPos.nn (sub ratR (ratR.mul (LibCauchy.two ratR) E) (sub ratR C c))
      have e : sub ratR (ratR.mul (LibCauchy.two ratR) E) (sub ratR C c) =
          ratR.add (ratR.add (ratR.mul (LibCauchy.two ratR) (sub ratR E (sub ratR (sub ratR (ratR.mul C C) (ratR.mul c c)) ratR.zero)))
            (ratR.mul (LibCauchy.two ratR) (ratR.mul (sub ratR C c) (sub ratR (ratR.add C c) hf))))
            (ratR.mul (sub ratR C c) (sub ratR (ratR.mul hf (LibCauchy.two ratR)) ratR.one)) := by
        unfold sub LibCauchy.two; lib_ring
      rw [e, z, show ∀ a : Q, ratR.add a ratR.zero = a from fun a => by lib_ring]
      exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ ⟨2, rfl⟩ h1) (ratPos.nn_mul _ _ ⟨2, rfl⟩ (ratPos.nn_mul _ _ q hu'))
    · show ratPos.nn (sub ratR (ratR.mul (LibCauchy.two ratR) E) (sub ratR c C))
      rw [show sub ratR (ratR.mul (LibCauchy.two ratR) E) (sub ratR c C) =
        ratR.add (ratR.mul (LibCauchy.two ratR) E) (sub ratR C c) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ h2E q
  | false =>
    have q' := sgnB_f _ hs
    have q : ratPos.nn (sub ratR c C) := by
      rw [show sub ratR c C = ratR.neg (sub ratR C c) by unfold sub; lib_ring]; exact q'
    constructor
    · show ratPos.nn (sub ratR (ratR.mul (LibCauchy.two ratR) E) (sub ratR C c))
      rw [show sub ratR (ratR.mul (LibCauchy.two ratR) E) (sub ratR C c) =
        ratR.add (ratR.mul (LibCauchy.two ratR) E) (sub ratR c C) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ h2E q
    · show ratPos.nn (sub ratR (ratR.mul (LibCauchy.two ratR) E) (sub ratR c C))
      have e : sub ratR (ratR.mul (LibCauchy.two ratR) E) (sub ratR c C) =
          ratR.add (ratR.add (ratR.mul (LibCauchy.two ratR) (sub ratR E (sub ratR ratR.zero (sub ratR (ratR.mul C C) (ratR.mul c c)))))
            (ratR.mul (LibCauchy.two ratR) (ratR.mul (sub ratR c C) (sub ratR (ratR.add C c) hf))))
            (ratR.mul (sub ratR c C) (sub ratR (ratR.mul hf (LibCauchy.two ratR)) ratR.one)) := by
        unfold sub LibCauchy.two; lib_ring
      rw [e, z, show ∀ a : Q, ratR.add a ratR.zero = a from fun a => by lib_ring]
      exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ ⟨2, rfl⟩ h2) (ratPos.nn_mul _ _ ⟨2, rfl⟩ (ratPos.nn_mul _ _ q hu'))

/-- |S_(m+1)| ≤ 1 when |θ_(m+1)| ≤ 1/2 -/
theorem S_bnd (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x : Q} (hx : Cl hf x ratR.zero) (m : Nat) :
    Cl ratR.one (qsumR (be X x) (m + 2)) ratR.zero := by
  have sl := slope X hd hx zero_hf hx m
  rw [show qsumR (be X ratR.zero) (m + 2) = ratR.zero from B_zero X (m + 2)] at sl
  have w1 := one_sub_W m
  apply close_of_sub ratR ratPos
  have b : Cl (ratR.add (ratR.mul (qsumR tw m) hf) hf) (sub ratR (qsumR (be X x) (m + 2)) ratR.zero) ratR.zero := by
    have c := close_add ratR ratPos sl hx
    rw [show ratR.add (sub ratR (qsumR (be X x) (m + 2)) x) x = sub ratR (qsumR (be X x) (m + 2)) ratR.zero by
        unfold sub; lib_ring,
      show ratR.add (sub ratR ratR.zero ratR.zero) ratR.zero = ratR.zero by unfold sub; lib_ring] at c
    exact c
  refine close_mono ratR ratPos ?_ b
  show ratPos.nn (sub ratR ratR.one (ratR.add (ratR.mul (qsumR tw m) hf) hf))
  rw [show sub ratR ratR.one (ratR.add (ratR.mul (qsumR tw m) hf) hf) =
    ratR.add (ratR.mul hf (sub ratR ratR.one (qsumR tw m))) (sub ratR ratR.one (ratR.add hf hf)) by unfold sub; lib_ring,
    show ratR.add hf hf = ratR.one from rfl, show sub ratR ratR.one ratR.one = ratR.zero by unfold sub; lib_ring]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ nn_hf w1) nn_zero'

/-- c ≥ 0 as a real -/
def NonNegR (c : RS) : Prop := ∀ e, PosE ratR ratPos e → ∃ N, ∀ n, N ≤ n → Le (ratR.neg e) (c n)

theorem q4_pos : PosE ratR ratPos (ratR.mul hf hf) := ⟨⟨1, rfl⟩, fun h => absurd (congrArg Q.num h) (by decide)⟩
theorem c6_pos : PosE ratR ratPos c6 := ⟨nn_c6, fun h => absurd (congrArg Q.num h) (by decide)⟩

set_option maxRecDepth 20000 in
/-- **the angle of a point of the unit circle near (1, 0)** -/
theorem angle_point (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (h1 : dl X = ratR.one) (c s : RS) (hsC : RCauchy s)
    (hcs : REq (fun n => ratR.add (ratR.mul (c n) (c n)) (ratR.mul (s n) (s n))) (fun _ => ratR.one))
    (hc : NonNegR c) (hsm : AbsLe c6 s) :
    ∃ θ : RS, RCauchy θ ∧ (∀ n, Cl hf (θ n) ratR.zero) ∧ REq (cS X θ) c ∧ REq (sS X θ) s := by
  obtain ⟨θ, hθC, hθa, hθS⟩ := angle_small X hd s hsC hsm
  refine ⟨θ, hθC, hθa, ?_, hθS⟩
  have hp := RPyth.rpyth X hd θ (fun n => abs_hf_one (hθa n))
  intro e he
  -- e1 = e / 16
  let e1 := half ratR ratPos ratOF (half ratR ratPos ratOF (half ratR ratPos ratOF (half ratR ratPos ratOF e)))
  have he1 : PosE ratR ratPos e1 :=
    half_pos ratR ratPos ratOF (half_pos ratR ratPos ratOF (half_pos ratR ratPos ratOF (half_pos ratR ratPos ratOF he)))
  obtain ⟨N1, hN1⟩ := hp _ he1
  obtain ⟨N2, hN2⟩ := hθS _ he1
  obtain ⟨N3, hN3⟩ := hcs _ he1
  obtain ⟨N4, hN4⟩ := hc _ q4_pos
  obtain ⟨N5, hN5⟩ := hsm _ c6_pos
  refine ⟨N1 + (N2 + (N3 + (N4 + (N5 + 1)))), fun n hn => ?_⟩
  have g1 : N1 ≤ n := le_l hn
  have g2 : N2 ≤ n := le_l (le_r hn)
  have g3 : N3 ≤ n := le_l (le_r (le_r hn))
  have g4 : N4 ≤ n := le_l (le_r (le_r (le_r hn)))
  have g5 : N5 ≤ n := le_l (le_r (le_r (le_r (le_r hn))))
  have g6 : 1 ≤ n := le_r (le_r (le_r (le_r (le_r hn))))
  cases n with
  | zero => exact absurd g6 (Nat.not_succ_le_zero 0)
  | succ m =>
    have p1 : Cl e1 (ratR.add (ratR.mul (cS X θ (m + 1)) (cS X θ (m + 1)))
        (ratR.mul (dl X) (ratR.mul (sS X θ (m + 1)) (sS X θ (m + 1))))) ratR.one := hN1 (m + 1) g1
    rw [h1] at p1
    have p2 : Cl e1 (sS X θ (m + 1)) (s (m + 1)) := hN2 (m + 1) g2
    have p3 : Cl e1 (ratR.add (ratR.mul (c (m + 1)) (c (m + 1))) (ratR.mul (s (m + 1)) (s (m + 1)))) ratR.one :=
      hN3 (m + 1) g3
    have p4 : Le (ratR.neg (ratR.mul hf hf)) (c (m + 1)) := hN4 (m + 1) g4
    have p5 : Cl (ratR.add c6 c6) (s (m + 1)) ratR.zero := hN5 (m + 1) g5
    have Sb : Cl ratR.one (sS X θ (m + 1)) ratR.zero := S_bnd X hd (hθa (m + 1)) m
    have Cl0 := cS_low X hd θ hθa (m + 1)
    -- C + c ≥ 1/2
    have hu : Le hf (ratR.add (cS X θ (m + 1)) (c (m + 1))) := by
      show ratPos.nn (sub ratR (ratR.add (cS X θ (m + 1)) (c (m + 1))) hf)
      rw [show sub ratR (ratR.add (cS X θ (m + 1)) (c (m + 1))) hf =
        ratR.add (ratR.add (sub ratR (cS X θ (m + 1)) (sub ratR ratR.one (ratR.mul hf hf)))
          (sub ratR (c (m + 1)) (ratR.neg (ratR.mul hf hf))))
          (sub ratR (sub ratR ratR.one (ratR.add (ratR.mul hf hf) (ratR.mul hf hf))) hf) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ Cl0 p4) ⟨0, rfl⟩
    -- S² − s²
    have q1 := close_add ratR ratPos Sb p5
    rw [show ratR.add ratR.zero ratR.zero = ratR.zero by lib_ring] at q1
    have q2 := close_mul ratR ratPos ratOF h10 q1 (close_sub ratR ratPos p2)
    rw [show ratR.mul (ratR.add (sS X θ (m + 1)) (s (m + 1))) (sub ratR (sS X θ (m + 1)) (s (m + 1))) =
      sub ratR (ratR.mul (sS X θ (m + 1)) (sS X θ (m + 1))) (ratR.mul (s (m + 1)) (s (m + 1))) by unfold sub; lib_ring] at q2
    -- C² − c²
    have r1 := close_sub ratR ratPos p1
    have r3 := close_sub ratR ratPos p3
    have r := close_add ratR ratPos (close_add ratR ratPos r1 (close_neg ratR ratPos q2)) (close_neg ratR ratPos r3)
    rw [show ratR.add (ratR.add ratR.zero (ratR.neg ratR.zero)) (ratR.neg ratR.zero) = ratR.zero by lib_ring,
      show ratR.add (ratR.add (sub ratR (ratR.add (ratR.mul (cS X θ (m + 1)) (cS X θ (m + 1)))
          (ratR.mul ratR.one (ratR.mul (sS X θ (m + 1)) (sS X θ (m + 1))))) ratR.one)
          (ratR.neg (sub ratR (ratR.mul (sS X θ (m + 1)) (sS X θ (m + 1))) (ratR.mul (s (m + 1)) (s (m + 1))))))
          (ratR.neg (sub ratR (ratR.add (ratR.mul (c (m + 1)) (c (m + 1))) (ratR.mul (s (m + 1)) (s (m + 1)))) ratR.one)) =
        sub ratR (ratR.mul (cS X θ (m + 1)) (cS X θ (m + 1))) (ratR.mul (c (m + 1)) (c (m + 1))) by unfold sub; lib_ring] at r
    have hE : ratPos.nn (ratR.add (ratR.add e1 (ratR.mul (ratR.add ratR.one (ratR.add c6 c6)) e1)) e1) :=
      ratPos.nn_add _ _ (ratPos.nn_add _ _ he1.1 (ratPos.nn_mul _ _ (ratPos.nn_add _ _ nn_one' (ratPos.nn_add _ _ nn_c6 nn_c6)) he1.1)) he1.1
    have fin := sq_diff hE hu r
    refine close_mono ratR ratPos ?_ fin
    show ratPos.nn (sub ratR e (ratR.mul (LibCauchy.two ratR)
      (ratR.add (ratR.add e1 (ratR.mul (ratR.add ratR.one (ratR.add c6 c6)) e1)) e1)))
    have ee : sub ratR e (ratR.mul (LibCauchy.two ratR)
        (ratR.add (ratR.add e1 (ratR.mul (ratR.add ratR.one (ratR.add c6 c6)) e1)) e1)) =
        ratR.mul e (sub ratR ratR.one (ratR.mul (LibCauchy.two ratR)
          (ratR.mul (ratR.add (ratR.add ratR.one (ratR.add ratR.one (ratR.add c6 c6))) ratR.one)
            (half ratR ratPos ratOF (half ratR ratPos ratOF (half ratR ratPos ratOF (half ratR ratPos ratOF ratR.one))))))) := by
      show sub ratR e (ratR.mul (LibCauchy.two ratR)
        (ratR.add (ratR.add (half ratR ratPos ratOF (half ratR ratPos ratOF (half ratR ratPos ratOF (half ratR ratPos ratOF e))))
          (ratR.mul (ratR.add ratR.one (ratR.add c6 c6))
            (half ratR ratPos ratOF (half ratR ratPos ratOF (half ratR ratPos ratOF (half ratR ratPos ratOF e))))))
          (half ratR ratPos ratOF (half ratR ratPos ratOF (half ratR ratPos ratOF (half ratR ratPos ratOF e)))))) = _
      unfold half sub; lib_ring
    rw [ee]
    exact ratPos.nn_mul _ _ he.1 ⟨7, rfl⟩

end Open.YangMillsC.CosEq

#print axioms Open.YangMillsC.CosEq.sq_diff
#print axioms Open.YangMillsC.CosEq.S_bnd
#print axioms Open.YangMillsC.CosEq.q4_pos
#print axioms Open.YangMillsC.CosEq.c6_pos
#print axioms Open.YangMillsC.CosEq.angle_point
