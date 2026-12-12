/-
  stmt/clay/CxNorm — T45C-b5d: the unit vector of a complex number a + i b bounded away from 0.
  sqrt_low2: if a² + b² ≥ m² > 0 eventually then a² + b² has a Cauchy square root r ≥ m/2 (lib CRSqrt);
  cx_normalize: then (c, s) = (a, b)/r is a unit point with r c = a, r s = b (the version of
  Normalize.normalize with a bound on the modulus instead of the real part).  Lean 4 core only, no axioms.
-/
import stmt.clay.Normalize

namespace Open.YangMillsC.CxNorm

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.Bisect Open.YangMillsC.AngleR Open.YangMillsC.Normalize

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos

theorem sqrt_low2 (a b : RS) (ha : RCauchy a) (hb : RCauchy b) {m : Q} (hm : PosE ratR ratPos m)
    (hlow : ∃ N, ∀ n, N ≤ n → Le (ratR.mul m m) (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n)))) :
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
  have gq : ratPos.nn (sub ratR (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) (ratR.mul m m)) := g0
  have k := hf_two
  show ratPos.nn (sub ratR (ratR.mul (y.1 n) (y.1 n)) (ratR.mul (LibCauchy.two ratR) (ratR.mul (ratR.mul m hf) (ratR.mul m hf))))
  have e : sub ratR (ratR.mul (y.1 n) (y.1 n)) (ratR.mul (LibCauchy.two ratR) (ratR.mul (ratR.mul m hf) (ratR.mul m hf))) =
      ratR.add (ratR.add (sub ratR (ratR.mul (ratR.mul m hf) (ratR.mul m hf))
          (sub ratR (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) (ratR.mul (y.1 n) (y.1 n))))
        (sub ratR (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n))) (ratR.mul m m)))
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
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ g2.2 gq)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (sq_nn m) (sq_nn hf)) nn_zero')

/-- **the unit vector of a complex number a + i b with a² + b² ≥ m² > 0** -/
theorem cx_normalize (a b : RS) (ha : RCauchy a) (hb : RCauchy b) {m : Q} (hm : PosE ratR ratPos m)
    (hlow : ∃ N, ∀ n, N ≤ n → Le (ratR.mul m m) (ratR.add (ratR.mul (a n) (a n)) (ratR.mul (b n) (b n)))) :
    ∃ r c s : RS, RCauchy r ∧ RCauchy c ∧ RCauchy s ∧
      REq (fun n => ratR.add (ratR.mul (c n) (c n)) (ratR.mul (s n) (s n))) (fun _ => ratR.one) ∧
      REq (fun n => ratR.mul (r n) (c n)) a ∧ REq (fun n => ratR.mul (r n) (s n)) b ∧
      (∃ N, ∀ n, N ≤ n → Le (ratR.mul m hf) (r n)) := by
  obtain ⟨r, hrC, ⟨N0, hN0⟩, hrr⟩ := sqrt_low2 a b ha hb hm hlow
  have hM : PosE ratR ratPos (ratR.mul m hf) := pos_mul hm ⟨nn_hf, fun h => absurd (congrArg Q.num h) (by decide)⟩
  have hiC := inv_cauchy r hrC hM ⟨N0, hN0⟩
  have rne : ∀ n, N0 ≤ n → r n ≠ ratR.zero := fun n hn => LibCRealInv.ne_ge ratR ratPos ratOF hM (hN0 n hn)
  let ir : RS := fun n => invQ (r n)
  refine ⟨r, fun n => ratR.mul (a n) (ir n), fun n => ratR.mul (b n) (ir n), hrC,
    cauchy_mul ratR ratPos ratOF h10 ha hiC, cauchy_mul ratR ratPos ratOF h10 hb hiC, ?_, ?_, ?_, ⟨N0, hN0⟩⟩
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
end Open.YangMillsC.CxNorm

#print axioms Open.YangMillsC.CxNorm.sqrt_low2
#print axioms Open.YangMillsC.CxNorm.cx_normalize
