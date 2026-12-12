/-
  stmt/clay/Normalize — T45C-b5c: the unit vector of a real point (a, b) with a ≥ m > 0.
  ge_of_sq: on rationals, x ≥ −M and x² ≥ 2 M² (M > 0) give x ≥ M (exact sign decision, sgnB).  With the square root
  of lib/CRSqrt (r ≥ 0, r² = a² + b² as reals) this gives r_n ≥ m/2 eventually (sqrt_low); the pointwise inverse of a
  Cauchy sequence bounded below by e > 0 is Cauchy (inv_cauchy); and c = a / r, s = b / r satisfy
      c² + s² = 1,  r c = a,  r s = b  (as reals),  c_n ≥ 0 eventually      (normalize).
  This is the half-angle step: (c, s) ↦ the unit vector of (1 + c, s).  Lean 4 core only, no axioms.
-/
import stmt.clay.AngleR
import lib.CRSqrt
import lib.CRealInv

namespace Open.YangMillsC.Normalize

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.Bisect Open.YangMillsC.AngleR

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos

theorem mul_ne {a b : Q} (ha : a ≠ ratR.zero) (hb : b ≠ ratR.zero) : ratR.mul a b ≠ ratR.zero := by
  intro h
  apply ha
  have i := ratOF.mul_inv b hb
  calc a = ratR.mul (ratR.mul a b) (ratOF.inv b) := by
        rw [show ratR.mul (ratR.mul a b) (ratOF.inv b) = ratR.mul a (ratR.mul b (ratOF.inv b)) by lib_ring, i]; lib_ring
    _ = ratR.zero := by rw [h]; lib_ring

theorem pos_mul {a b : Q} (ha : PosE ratR ratPos a) (hb : PosE ratR ratPos b) : PosE ratR ratPos (ratR.mul a b) :=
  ⟨ratPos.nn_mul _ _ ha.1 hb.1, mul_ne ha.2 hb.2⟩

theorem sq_nn (x : Q) : ratPos.nn (ratR.mul x x) := by
  cases rat_total x with
  | inl h => exact ratPos.nn_mul _ _ h h
  | inr h =>
    rw [show ratR.mul x x = ratR.mul (ratR.neg x) (ratR.neg x) by lib_ring]
    exact ratPos.nn_mul _ _ h h

/-- **x ≥ −M, x² ≥ 2 M², M > 0 ⇒ x ≥ M** -/
theorem ge_of_sq {x M : Q} (hM : PosE ratR ratPos M) (h1 : Le (ratR.neg M) x)
    (h2 : Le (ratR.mul (LibCauchy.two ratR) (ratR.mul M M)) (ratR.mul x x)) : Le M x := by
  cases hs : sgnB (sub ratR x M) with
  | true => exact sgnB_t _ hs
  | false =>
    have q := sgnB_f _ hs
    have p1 : ratPos.nn (sub ratR x (ratR.neg M)) := h1
    have p2 : ratPos.nn (sub ratR (ratR.mul x x) (ratR.mul (LibCauchy.two ratR) (ratR.mul M M))) := h2
    have hz : ratPos.nn (ratR.neg (ratR.mul M M)) := by
      rw [show ratR.neg (ratR.mul M M) = ratR.add (ratR.mul (ratR.neg (sub ratR x M)) (sub ratR x (ratR.neg M)))
        (sub ratR (ratR.mul x x) (ratR.mul (LibCauchy.two ratR) (ratR.mul M M))) by unfold sub LibCauchy.two; lib_ring]
      exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ q p1) p2
    have z := rat_antisymm _ (ratPos.nn_mul _ _ hM.1 hM.1) hz
    exact absurd z (mul_ne hM.2 hM.2)

/-! ## the pointwise inverse -/

theorem inv_cauchy (r : RS) (hr : RCauchy r) {e : Q} (he : PosE ratR ratPos e)
    (hlow : ∃ N, ∀ n, N ≤ n → Le e (r n)) : RCauchy (fun n => invQ (r n)) := by
  intro ε hε
  obtain ⟨N0, h0⟩ := hlow
  obtain ⟨N1, h1⟩ := hr _ (pos_mul hε (pos_mul he he))
  refine ⟨N0 + N1, fun m n hm hn => ?_⟩
  exact LibCRealInv.inv_close ratR ratPos ratOF he hε (h0 m (le_l hm)) (h0 n (le_l hn)) (h1 m n (le_r hm) (le_r hn))

/-! ## the square root with a lower bound -/

theorem sqrt_low (a b : RS) (ha : RCauchy a) (hb : RCauchy b) {m : Q} (hm : PosE ratR ratPos m)
    (hlow : ∃ N, ∀ n, N ≤ n → Le m (a n)) :
    ∃ r : RS, RCauchy r ∧ (∃ N, ∀ n, N ≤ n → Le (ratR.mul m hf) (r n)) ∧
      REq (fun n => ratR.mul (r n) (r n)) (fun n => ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) := by
  have hq : RCauchy (fun n => ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) :=
    cauchy_add ratR ratPos ratOF (cauchy_mul ratR ratPos ratOF h10 ha ha) (cauchy_mul ratR ratPos ratOF h10 hb hb)
  let x : LibCReal.CR ratR ratPos := ⟨_, hq⟩
  have hx : LibCRealOrd.NonNeg ratR ratPos x := fun e he => ⟨0, fun n _ => by
    show ratPos.nn (sub ratR (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) (ratR.neg e))
    rw [show sub ratR (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) (ratR.neg e) =
      ratR.add (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) e by unfold sub; lib_ring]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (sq_nn _) (sq_nn _)) he.1⟩
  obtain ⟨y, hy0, hyy⟩ := LibCRSqrt.cr_sqrt x hx
  refine ⟨y.1, y.2, ?_, hyy⟩
  -- the lower bound
  have hM : PosE ratR ratPos (ratR.mul m hf) := pos_mul hm ⟨nn_hf, fun h => absurd (congrArg Q.num h) (by decide)⟩
  have hE : PosE ratR ratPos (ratR.mul (ratR.mul m hf) (ratR.mul m hf)) := pos_mul hM hM
  obtain ⟨N0, h0⟩ := hlow
  obtain ⟨N1, h1⟩ := hy0 _ hM
  obtain ⟨N2, h2⟩ := hyy _ hE
  refine ⟨N0 + (N1 + N2), fun n hn => ?_⟩
  have g0 := h0 n (le_l hn)
  have g1 : Le (ratR.neg (ratR.mul m hf)) (y.1 n) := h1 n (le_l (le_r hn))
  have g2 : Cl (ratR.mul (ratR.mul m hf) (ratR.mul m hf)) (ratR.mul (y.1 n) (y.1 n))
      (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) := h2 n (le_r (le_r hn))
  apply ge_of_sq hM g1
  -- y² ≥ a² + b² − (m/2)² ≥ m² − m²/4 ≥ 2 (m/2)²
  have hmn : ratPos.nn m := hm.1
  have ga : ratPos.nn (sub ratR (a n) m) := g0
  have k := hf_two
  show ratPos.nn (sub ratR (ratR.mul (y.1 n) (y.1 n)) (ratR.mul (LibCauchy.two ratR) (ratR.mul (ratR.mul m hf) (ratR.mul m hf))))
  have e : sub ratR (ratR.mul (y.1 n) (y.1 n)) (ratR.mul (LibCauchy.two ratR) (ratR.mul (ratR.mul m hf) (ratR.mul m hf))) =
      ratR.add (ratR.add (sub ratR (ratR.mul (ratR.mul m hf) (ratR.mul m hf))
          (sub ratR (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) (ratR.mul (y.1 n) (y.1 n))))
        (ratR.add (ratR.mul (sub ratR (a n) m) (ratR.add (a n) m)) (ratR.mul (b n) (b n))))
        (ratR.add (ratR.mul (ratR.mul m m) (ratR.mul hf hf))
          (ratR.mul (ratR.mul m m) (sub ratR ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
          (ratR.mul hf hf))))) := by
    unfold sub LibCauchy.two; lib_ring
  have e2 : ratR.mul (ratR.mul m m) (sub ratR ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
      (ratR.mul hf hf))) = ratR.zero := by
    rw [show ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul hf hf) =
      ratR.mul (ratR.mul hf (LibCauchy.two ratR)) (ratR.mul hf (LibCauchy.two ratR)) by unfold LibCauchy.two; lib_ring, k]
    unfold sub; lib_ring
  rw [e, e2]
  have am : ratPos.nn (ratR.add (a n) m) := by
    rw [show ratR.add (a n) m = ratR.add (sub ratR (a n) m) (ratR.add m m) by unfold sub; lib_ring]
    exact ratPos.nn_add _ _ ga (ratPos.nn_add _ _ hmn hmn)
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ g2.2 (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ga am) (sq_nn _)))
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (sq_nn m) (sq_nn hf)) nn_zero')

/-! ## the unit vector -/

theorem eqv_ev {s t : RS} (h : ∃ N, ∀ n, N ≤ n → s n = t n) : REq s t := fun e he => by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn => by rw [hN n hn]; exact close_refl ratR ratPos he.1 _⟩

theorem inv_r (x : Q) (h : x ≠ ratR.zero) (y : Q) : ratR.mul (ratR.mul x y) (invQ x) = y := by
  have i := ratOF.mul_inv x h
  calc ratR.mul (ratR.mul x y) (invQ x) = ratR.mul y (ratR.mul x (ratOF.inv x)) := by
        show ratR.mul (ratR.mul x y) (ratOF.inv x) = _; lib_ring
    _ = y := by rw [i]; lib_ring

/-- **the unit vector of (a, b), a ≥ m > 0** -/
theorem normalize (a b : RS) (ha : RCauchy a) (hb : RCauchy b) {m : Q} (hm : PosE ratR ratPos m)
    (hlow : ∃ N, ∀ n, N ≤ n → Le m (a n)) :
    ∃ r c s : RS, RCauchy r ∧ RCauchy c ∧ RCauchy s ∧
      REq (fun n => ratR.add (ratR.mul (c n) (c n)) (ratR.mul (s n) (s n))) (fun _ => ratR.one) ∧
      REq (fun n => ratR.mul (r n) (c n)) a ∧ REq (fun n => ratR.mul (r n) (s n)) b ∧
      (∃ N, ∀ n, N ≤ n → ratPos.nn (c n)) ∧ (∃ N, ∀ n, N ≤ n → Le (ratR.mul m hf) (r n)) := by
  obtain ⟨r, hrC, ⟨N0, hN0⟩, hrr⟩ := sqrt_low a b ha hb hm hlow
  have hM : PosE ratR ratPos (ratR.mul m hf) := pos_mul hm ⟨nn_hf, fun h => absurd (congrArg Q.num h) (by decide)⟩
  have hiC := inv_cauchy r hrC hM ⟨N0, hN0⟩
  have rne : ∀ n, N0 ≤ n → r n ≠ ratR.zero := fun n hn => LibCRealInv.ne_ge ratR ratPos ratOF hM (hN0 n hn)
  let ir : RS := fun n => invQ (r n)
  refine ⟨r, fun n => ratR.mul (a n) (ir n), fun n => ratR.mul (b n) (ir n), hrC,
    cauchy_mul ratR ratPos ratOF h10 ha hiC, cauchy_mul ratR ratPos ratOF h10 hb hiC, ?_, ?_, ?_, ?_, ⟨N0, hN0⟩⟩
  · -- c² + s² = (a² + b²) ir² ≈ r² ir² = 1
    have hq : RCauchy (fun n => ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) :=
      cauchy_add ratR ratPos ratOF (cauchy_mul ratR ratPos ratOF h10 ha ha) (cauchy_mul ratR ratPos ratOF h10 hb hb)
    have hii := cauchy_mul ratR ratPos ratOF h10 hiC hiC
    have m1 := eqv_mul ratR ratPos ratOF h10 hq hii (eqv_symm ratR ratPos hrr) (eqv_refl ratR ratPos (mulS ratR ir ir))
    have p1 : REq (fun n => ratR.add (ratR.mul (ratR.mul (a n) (ir n)) (ratR.mul (a n) (ir n)))
        (ratR.mul (ratR.mul (b n) (ir n)) (ratR.mul (b n) (ir n))))
        (mulS ratR (fun n => ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) (mulS ratR ir ir)) :=
      eqv_ev ⟨0, fun n _ => by
        show ratR.add (ratR.mul (ratR.mul (a n) (invQ (r n))) (ratR.mul (a n) (invQ (r n))))
            (ratR.mul (ratR.mul (b n) (invQ (r n))) (ratR.mul (b n) (invQ (r n)))) =
          ratR.mul (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) (ratR.mul (invQ (r n)) (invQ (r n)))
        lib_ring⟩
    have p2 : REq (mulS ratR (fun n => ratR.mul (r n) (r n)) (mulS ratR ir ir)) (fun _ => ratR.one) :=
      eqv_ev ⟨N0, fun n hn => by
        show ratR.mul (ratR.mul (r n) (r n)) (ratR.mul (invQ (r n)) (invQ (r n))) = ratR.one
        have i := ratOF.mul_inv (r n) (rne n hn)
        calc _ = ratR.mul (ratR.mul (r n) (ratOF.inv (r n))) (ratR.mul (r n) (ratOF.inv (r n))) := by
              show _ = ratR.mul (ratR.mul (r n) (invQ (r n))) (ratR.mul (r n) (invQ (r n))); lib_ring
          _ = ratR.one := by rw [i]; lib_ring⟩
    exact eqv_trans ratR ratPos ratOF p1 (eqv_trans ratR ratPos ratOF m1 p2)
  · exact eqv_ev ⟨N0, fun n hn => by
      show ratR.mul (r n) (ratR.mul (a n) (invQ (r n))) = a n
      rw [show ratR.mul (r n) (ratR.mul (a n) (invQ (r n))) = ratR.mul (ratR.mul (r n) (a n)) (invQ (r n)) by lib_ring]
      exact inv_r _ (rne n hn) _⟩
  · exact eqv_ev ⟨N0, fun n hn => by
      show ratR.mul (r n) (ratR.mul (b n) (invQ (r n))) = b n
      rw [show ratR.mul (r n) (ratR.mul (b n) (invQ (r n))) = ratR.mul (ratR.mul (r n) (b n)) (invQ (r n)) by lib_ring]
      exact inv_r _ (rne n hn) _⟩
  · obtain ⟨N1, hN1⟩ := hlow
    refine ⟨N0 + N1, fun n hn => ?_⟩
    have ga : ratPos.nn (sub ratR (a n) m) := hN1 n (le_r hn)
    have an : ratPos.nn (a n) := by
      rw [show a n = ratR.add (sub ratR (a n) m) m by unfold sub; lib_ring]; exact ratPos.nn_add _ _ ga hm.1
    exact ratPos.nn_mul _ _ an (LibCRealInv.inv_le ratR ratPos ratOF hM (hN0 n (le_l hn))).1

end Open.YangMillsC.Normalize

#print axioms Open.YangMillsC.Normalize.mul_ne
#print axioms Open.YangMillsC.Normalize.pos_mul
#print axioms Open.YangMillsC.Normalize.sq_nn
#print axioms Open.YangMillsC.Normalize.ge_of_sq
#print axioms Open.YangMillsC.Normalize.inv_cauchy
#print axioms Open.YangMillsC.Normalize.sqrt_low
#print axioms Open.YangMillsC.Normalize.eqv_ev
#print axioms Open.YangMillsC.Normalize.inv_r
#print axioms Open.YangMillsC.Normalize.normalize
