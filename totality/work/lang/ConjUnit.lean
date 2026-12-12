/-
  lang/ConjUnit — T49 (O3') (v3): **the conjugates of a norm-p element α ∈ P_1 at z in ℤ/p^n**.
  Y f = φ_z(σ_f α); ps a list of pairs whose second entries Fs run over the conjugations of the norm,
  N(α) = Π_(p ∈ ps) σ_(p.2) α ≡ p·1 (mod N; T55: the exact group-ring equation is unsatisfiable), Σ_b z^b = 0,
  and α ∈ P_1 (red Y 1 = 0). Then
    phz_nrm     φ_z(Π σ_f α) = Π Y f
    norm_pr     Π_(f ∈ Fs) Y f = p·1
    conj_unit   Y f0 flagged ⇒ Y g is a unit for every g ∈ Fs, g ≠ f0   (NormPk.exact_one_pk + FlagPos.unflag + UnitPk)
    conj_P      Y 1 = p·U with U a unit (1 the first entry of Fs)  (NormPk.flagged_unit)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.NormPk
import lang.FlagPos
import lang.NormEval
import lang.PhzModN

namespace ConjUnit

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing

variable (J M k' n : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
  (hk : M + 1 = (J + 1 + 1) * k') (hPn : pw (ring M) (ExactP2.P J M) n = (ring M).zero) (hlt : J + 1 + 1 < M + 1)
  (m : Nat) (z : Zp M) (hz : pw (ring M) z (m + 1) = (ring M).one) (α : V Int (m + 1))

/-- the conjugate σ_f α evaluated at z. -/
def Y (f : Zp m) : Zp M := CycEis.phz (ring M) m z (CycGal.gsig LibInt.intR m f α)

/-- the conjugation indices of a norm list. -/
def Fs (ps : List (Zp m × Zp m)) : List (Zp m) := ps.map (fun p => p.2)

include hz in
theorem phz_nrm : ∀ ps : List (Zp m × Zp m),
    CycEis.phz (ring M) m z (NormEval.nrm m α ps) = ExactOne.pr (ring M) ((Fs m ps).map (Y M m z α))
  | [] => CycEis.phz_one (ring M) m z
  | p :: ps => by
    show CycEis.phz (ring M) m z ((gring LibInt.intR m).mul (CycGal.gsig LibInt.intR m p.2 α) (NormEval.nrm m α ps))
      = (ring M).mul (Y M m z α p.2) (ExactOne.pr (ring M) ((Fs m ps).map (Y M m z α)))
    rw [CycEis.phz_mul (ring M) m z hz, phz_nrm ps]
    rfl

include hz in
theorem norm_pr (ps : List (Zp m × Zp m))
    (hN : ModN.ModN m (NormEval.nrm m α ps) (nsm (gring LibInt.intR m) (J + 1 + 1) (gring LibInt.intR m).one))
    (hs : sumK (ring M) (fun b : Zp m => pw (ring M) z b.val) (L m) = (ring M).zero) :
    ExactOne.pr (ring M) ((Fs m ps).map (Y M m z α)) = ExactP2.P J M := by
  rw [← phz_nrm M m z hz α ps, PhzModN.phz_modn (ring M) m z hs _ _ hN, NormEval.phz_nsm]
  rfl

include hpr hk hPn hlt hz in
/-- **every other conjugate is a unit**: f0 flagged (red Y f0 = 0) ⇒ Y g is a unit for g ≠ f0 in Fs. -/
theorem conj_unit (ps : List (Zp m × Zp m))
    (hN : ModN.ModN m (NormEval.nrm m α ps) (nsm (gring LibInt.intR m) (J + 1 + 1) (gring LibInt.intR m).one))
    (hs : sumK (ring M) (fun b : Zp m => pw (ring M) z b.val) (L m) = (ring M).zero)
    (f0 : Zp m) (h0 : RedP2.red J M (Y M m z α f0) = (ring (J + 1)).zero) (h1m : f0 ∈ Fs m ps)
    (g : Zp m) (hgm : g ∈ Fs m ps) (hg1 : f0 ≠ g) : ∃ w, (ring M).mul (Y M m z α g) w = (ring M).one :=
  UnitPk.unit_pk J M k' n hpr hk hPn (Y M m z α g) (of_decide_eq_false
    (FlagPos.unflag (ExactP2.d J M) (Y M m z α) (Fs m ps)
      (NormPk.exact_one_pk J M k' n hpr hk hPn hlt _ (norm_pr J M m z hz α ps hN hs))
      f0 g h1m hgm hg1 (decide_eq_true h0)))

include hpr hk hPn hlt hz in
/-- **the conjugate at 1 is p times a unit**. -/
theorem conj_P (p0 : Zp m × Zp m) (ps : List (Zp m × Zp m)) (h1 : p0.2 = (ring m).one)
    (hN : ModN.ModN m (NormEval.nrm m α (p0 :: ps)) (nsm (gring LibInt.intR m) (J + 1 + 1) (gring LibInt.intR m).one))
    (hs : sumK (ring M) (fun b : Zp m => pw (ring M) z b.val) (L m) = (ring M).zero)
    (h0 : RedP2.red J M (Y M m z α (ring m).one) = (ring (J + 1)).zero) :
    ∃ U w, Y M m z α (ring m).one = (ring M).mul (ExactP2.P J M) U ∧ (ring M).mul U w = (ring M).one := by
  have hx := norm_pr J M m z hz α (p0 :: ps) hN hs
  have hx' : ExactOne.pr (ring M) (Y M m z α (ring m).one :: (Fs m ps).map (Y M m z α)) = ExactP2.P J M := by
    rw [← h1]; exact hx
  exact NormPk.flagged_unit J M k' n hpr hk hPn hlt _ _ hx' h0

end ConjUnit

#print axioms ConjUnit.phz_nrm
#print axioms ConjUnit.norm_pr
#print axioms ConjUnit.conj_unit
#print axioms ConjUnit.conj_P
