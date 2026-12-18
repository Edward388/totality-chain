/-
  ns/Plane2DS.lean — T37 goal G795cnB2-c (two-dimensional enstrophy, the scheme keeps the class): a field u is
  two-dimensional with stream coefficients psi when u q = sperp q (psi q) for every q and psi vanishes off the
  plane q_3 = 0 (ns/Triad2D, ns/Enst2D). One step of the scheme of ns/GalerkinQ,
      step R nu h u k = (1 + h nu |k|^2)^(-1) (u k + h nonlin R u k)   on the box, 0 off the box,
  is again two-dimensional, with the explicit stream coefficients stepPsi (ns/Plane2DN: the nonlinearity is of the
  form psi k-perp at planar modes and vanishes off the plane). So every run of the scheme from two-dimensional
  data stays two-dimensional, the hypothesis of ns/Enst2DOrth.enst_orth at every step.
    sperp_cz           0 k-perp = 0
    sperp_lin          c (a k-perp + h (b k-perp)) = (c (a + h b)) k-perp
    TwoD               the class
    TwoD.off           a two-dimensional field vanishes off the plane
    stepPsi            the stream coefficients after one step
    step_twoD          the statement
    run_twoD           every run stays two-dimensional
  Lean 4 core plus ns/Plane2DN. Proofs by hand.
-/
import ns.Plane2DN

namespace Plane2DS
open LibRat LibRing GalerkinQ CrossBasis ModeBesselZ Triad2D Plane2D Plane2DN

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem sperp_cz (k : K3) : sperp k cz = vz :=
  CNZero.v_ext _ _
    (show M (N (qI k.2.1)) ratR.zero = ratR.zero by lib_ring) (show M (N (qI k.2.1)) ratR.zero = ratR.zero by lib_ring)
    (show M (qI k.1) ratR.zero = ratR.zero by lib_ring) (show M (qI k.1) ratR.zero = ratR.zero by lib_ring)
    rfl rfl

/-- **c (a k-perp + h (b k-perp)) = (c (a + h b)) k-perp.** -/
theorem sperp_lin (k : K3) (c h : Q) (a b : Cx) :
    vsc c (vadd (sperp k a) (vsc h (sperp k b))) = sperp k (csc c (cadd a (csc h b))) :=
  CNZero.v_ext _ _
    (show M c (A (M (N (qI k.2.1)) a.re) (M h (M (N (qI k.2.1)) b.re)))
        = M (N (qI k.2.1)) (M c (A a.re (M h b.re))) by lib_ring)
    (show M c (A (M (N (qI k.2.1)) a.im) (M h (M (N (qI k.2.1)) b.im)))
        = M (N (qI k.2.1)) (M c (A a.im (M h b.im))) by lib_ring)
    (show M c (A (M (qI k.1) a.re) (M h (M (qI k.1) b.re))) = M (qI k.1) (M c (A a.re (M h b.re))) by lib_ring)
    (show M c (A (M (qI k.1) a.im) (M h (M (qI k.1) b.im))) = M (qI k.1) (M c (A a.im (M h b.im))) by lib_ring)
    (show M c (A ratR.zero (M h ratR.zero)) = ratR.zero by lib_ring)
    (show M c (A ratR.zero (M h ratR.zero)) = ratR.zero by lib_ring)

/-- The two-dimensional class: u = psi k-perp, psi = 0 off the plane. -/
def TwoD (u : K3 → V) (ψ : K3 → Cx) : Prop := ∀ q, u q = sperp q (ψ q) ∧ (q.2.2 ≠ 0 → ψ q = cz)

theorem TwoD.horiz {u : K3 → V} {ψ : K3 → Cx} (h : TwoD u ψ) (q : K3) : (u q).z = cz := by
  rw [(h q).1]
  rfl

theorem TwoD.off {u : K3 → V} {ψ : K3 → Cx} (h : TwoD u ψ) (q : K3) (hq : q.2.2 ≠ 0) : u q = vz := by
  rw [(h q).1, (h q).2 hq]
  exact sperp_cz q

/-- The stream coefficients after one step. -/
def stepPsi (R : Nat) (ν h : Q) (u : K3 → V) (ψ : K3 → Cx) (k : K3) : Cx :=
  if inBox R k then
    (match Int.decEq k.2.2 0 with
     | isTrue _ => csc (invQ (addQ oneQ (mulQ h (mulQ ν (k2 k)))))
         (cadd (ψ k) (csc h (csc (negQ oneQ) (psiOf k (vsum (box R) (tm R u k))))))
     | isFalse _ => cz)
  else cz

/-- **One step keeps the two-dimensional class.** -/
theorem step_twoD (R : Nat) (ν h : Q) (u : K3 → V) (ψ : K3 → Cx) (hu : TwoD u ψ) :
    TwoD (step R ν h u) (stepPsi R ν h u ψ) := by
  intro k
  unfold stepPsi
  show (if inBox R k then vsc (invQ (addQ oneQ (mulQ h (mulQ ν (k2 k))))) (vadd (u k) (vsc h (nonlin R u k))) else vz)
      = _ ∧ _
  cases hb : inBox R k with
  | false => exact ⟨(sperp_cz k).symm, fun _ => rfl⟩
  | true =>
    cases Int.decEq k.2.2 0 with
    | isTrue e =>
      refine ⟨?_, fun hne => absurd e hne⟩
      show vsc _ (vadd (u k) (vsc h (nonlin R u k))) = _
      rw [(hu k).1, nonlin_plane R u hu.horiz k (HalfBasis.k_nz R k hb) e]
      exact sperp_lin k _ h _ _
    | isFalse e =>
      refine ⟨?_, fun _ => rfl⟩
      show vsc _ (vadd (u k) (vsc h (nonlin R u k))) = sperp k cz
      rw [hu.off k e, nonlin_off R u (fun q hq => hu.off q hq) k e, sperp_cz]
      exact CNZero.v_ext _ _
        (show M _ (A ratR.zero (M h ratR.zero)) = ratR.zero by lib_ring)
        (show M _ (A ratR.zero (M h ratR.zero)) = ratR.zero by lib_ring)
        (show M _ (A ratR.zero (M h ratR.zero)) = ratR.zero by lib_ring)
        (show M _ (A ratR.zero (M h ratR.zero)) = ratR.zero by lib_ring)
        (show M _ (A ratR.zero (M h ratR.zero)) = ratR.zero by lib_ring)
        (show M _ (A ratR.zero (M h ratR.zero)) = ratR.zero by lib_ring)

/-- The stream coefficients of the run. -/
def runPsi (R : Nat) (ν h : Q) (u0 : K3 → V) (ψ0 : K3 → Cx) : Nat → K3 → Cx
  | 0 => fun k => if inBox R k then ψ0 k else cz
  | t + 1 => stepPsi R ν h (run R ν h u0 t) (runPsi R ν h u0 ψ0 t)

/-- **Every run from two-dimensional data stays two-dimensional.** -/
theorem run_twoD (R : Nat) (ν h : Q) (u0 : K3 → V) (ψ0 : K3 → Cx) (h0 : TwoD u0 ψ0) :
    ∀ t, TwoD (run R ν h u0 t) (runPsi R ν h u0 ψ0 t)
  | 0 => by
    intro k
    show (if inBox R k then u0 k else vz) = sperp k (if inBox R k then ψ0 k else cz)
      ∧ (k.2.2 ≠ 0 → (if inBox R k then ψ0 k else cz) = cz)
    cases inBox R k with
    | true => exact h0 k
    | false => exact ⟨(sperp_cz k).symm, fun _ => rfl⟩
  | t + 1 => step_twoD R ν h _ _ (run_twoD R ν h u0 ψ0 h0 t)

end Plane2DS

#print axioms Plane2DS.sperp_cz
#print axioms Plane2DS.sperp_lin
#print axioms Plane2DS.TwoD.horiz
#print axioms Plane2DS.TwoD.off
#print axioms Plane2DS.step_twoD
#print axioms Plane2DS.run_twoD
