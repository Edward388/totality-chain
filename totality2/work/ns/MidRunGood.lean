/-
  ns/MidRunGood.lean — T37 goal G795cnR3-S3c (the midpoint run keeps good states): the midpoint Picard step
  midNext a b = (d_k a_k + h N(mid a b)_k) / c_k on the box (ns/MidNext) is good (zero off the box, real,
  divergence free) when a and b are: the coefficients c_k, d_k depend on |k|^2 only, the nonlinear term of a real
  field is real (ns/NonlinReal.nonlin_real) and is a Leray projection, hence orthogonal to k (ns/ProjDiv). So every
  Picard iterate midIt and every state of the midpoint run midRun from good data is good; this is the GoodState
  part of the existence cell MidRunR3T.MidRunExistsT.
    csc_cz, vconj_vz   small facts
    next_good          midNext of good states is good
    it_good            the Picard iterates are good
    run_good           the midpoint run is good
    run_good_s         the same for Open.NS.GoodState
  Lean 4 core plus ns/MidRun, ns/MidGood, ns/MfieldReal, ns/TriZero. Proofs by hand.
-/
import ns.MidRun
import ns.MidGood
import ns.MfieldReal
import ns.TriZero
import stmt.NSCNR2

namespace MidRunGood
open LibRat LibRing GalerkinQ GalerkinCN MidNext MidIter

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem csc_cz (r : Q) : csc r cz = cz := by
  have e : M r ratR.zero = ratR.zero := by lib_ring
  show (⟨M r ratR.zero, M r ratR.zero⟩ : Cx) = ⟨ratR.zero, ratR.zero⟩
  rw [e]

theorem vconj_vz : vconj vz = vz := by
  have e : N ratR.zero = ratR.zero := by lib_ring
  exact CNZero.v_ext _ _ rfl e rfl e rfl e

/-- **midNext of good states is good.** -/
theorem next_good (R : Nat) (h nu : Q) (a b : K3 → V) (ga : CNRun.Good R a) (gb : CNRun.Good R b) :
    CNRun.Good R (midNext R h nu a b) := by
  have ec : ∀ k, cM h nu (kneg k) = cM h nu k := fun k => by
    show A ratR.one (M (M h nu) (M GalerkinCN.halfQ (k2 (kneg k)))) = A ratR.one (M (M h nu) (M GalerkinCN.halfQ (k2 k)))
    rw [ProjReal.k2_neg]
  have ed : ∀ k, dM h nu (kneg k) = dM h nu k := fun k => by
    show A ratR.one (N (M (M h nu) (M GalerkinCN.halfQ (k2 (kneg k))))) = A ratR.one (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))
    rw [ProjReal.k2_neg]
  refine ⟨fun k hk => ?_, fun k => ?_, fun k hk => ?_⟩
  · show (if inBox R k = true then vsc (invQ (cM h nu k)) (vadd (vsc (dM h nu k) (a k)) (vsc h (nonlin R (mid a b) k)))
      else vz) = vz
    rw [hk]
    rfl
  · show vconj (if inBox R k = true then vsc (invQ (cM h nu k)) (vadd (vsc (dM h nu k) (a k)) (vsc h (nonlin R (mid a b) k)))
      else vz) = (if inBox R (kneg k) = true then vsc (invQ (cM h nu (kneg k))) (vadd (vsc (dM h nu (kneg k)) (a (kneg k)))
        (vsc h (nonlin R (mid a b) (kneg k)))) else vz)
    rw [TriZero.nbox R k]
    cases hb : inBox R k with
    | false => exact vconj_vz
    | true =>
      show vconj (vsc (invQ (cM h nu k)) (vadd (vsc (dM h nu k) (a k)) (vsc h (nonlin R (mid a b) k))))
        = vsc (invQ (cM h nu (kneg k))) (vadd (vsc (dM h nu (kneg k)) (a (kneg k))) (vsc h (nonlin R (mid a b) (kneg k))))
      rw [MfieldReal.vconj_vsc, MfieldReal.vconj_vadd, MfieldReal.vconj_vsc, MfieldReal.vconj_vsc, ga.2.1 k,
        NonlinReal.nonlin_real R (mid a b) (MidGood.mid_real R a b ga gb) k, ec k, ed k]
  · show kdot k (if inBox R k = true then vsc (invQ (cM h nu k)) (vadd (vsc (dM h nu k) (a k)) (vsc h (nonlin R (mid a b) k)))
      else vz) = cz
    rw [hk]
    show kdot k (vsc (invQ (cM h nu k)) (vadd (vsc (dM h nu k) (a k)) (vsc h (nonlin R (mid a b) k)))) = cz
    have hn : kdot k (nonlin R (mid a b) k) = cz := by
      show kdot k (vneg (proj k (vsum (box R) (fun p =>
        if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (mid a b p))) (mid a b (ksub k p)) else vz)))) = cz
      rw [MfieldReal.kdot_neg, ProjDiv.proj_div_box R k hk]
      exact csc_cz _
    rw [Nonlin2S.kdot_sc, Nonlin2.kdot_add, Nonlin2S.kdot_sc, Nonlin2S.kdot_sc, ga.2.2 k hk, hn, csc_cz, csc_cz]
    exact MidGood.cz_mid _

/-- **The Picard iterates of good data are good.** -/
theorem it_good (R : Nat) (h nu : Q) (a : K3 → V) (ga : CNRun.Good R a) : ∀ j, CNRun.Good R (midIt R h nu a j)
  | 0 => ga
  | j + 1 => next_good R h nu a _ ga (it_good R h nu a ga j)

/-- **The midpoint run from good data is good.** -/
theorem run_good (R : Nat) (h nu : Q) (J : Nat) (a0 : K3 → V) (g0 : CNRun.Good R a0) :
    ∀ t, CNRun.Good R (MidRun.midRun R h nu J a0 t)
  | 0 => g0
  | t + 1 => it_good R h nu _ (run_good R h nu J a0 g0 t) (J + 1)

/-- **The midpoint run from good data consists of good states (Open.NS.GoodState).** -/
theorem run_good_s (R : Nat) (h nu : Q) (J : Nat) (a0 : K3 → V) (g0 : Open.NS.GoodState R a0) (t : Nat) :
    Open.NS.GoodState R (MidRun.midRun R h nu J a0 t) :=
  run_good R h nu J a0 g0 t

end MidRunGood

#print axioms MidRunGood.csc_cz
#print axioms MidRunGood.vconj_vz
#print axioms MidRunGood.next_good
#print axioms MidRunGood.it_good
#print axioms MidRunGood.run_good
#print axioms MidRunGood.run_good_s
