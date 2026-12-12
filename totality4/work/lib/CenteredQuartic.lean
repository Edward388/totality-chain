/-
  lib/CenteredQuartic.lean — T46 shared library: the centred fourth moment dominates the squared variance.

    centered_quartic   (n · pairSq)² ≤ n · Σ_i (n x_i − p_1)⁴      (ordered ring, no sign conditions)
                       (Var² ≤ E[(X − EX)⁴], kurtosis ≥ 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CenteredSq
import lib.PsumVarLe
import lib.PsumPowMeanJ

namespace LibCenteredQuartic
open DetChain LibRing LibNewton YMChain LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem centered_quartic (l : List R) :
    O.le (K.mul (K.mul (castN K l.length) (pairSq K l)) (K.mul (castN K l.length) (pairSq K l)))
      (K.mul (castN K l.length)
        (psum K (l.map (fun x => K.add (K.mul (castN K l.length) x) (K.neg (psum K l 1)))) 4)) := by
  have h := LibPsumVarLe.psum_var_le K O
    ((l.map (fun x => K.add (K.mul (castN K l.length) x) (K.neg (psum K l 1)))).map (fun x => pw K x 2))
  rw [LibPsumPowMeanJ.psum_map_pw K 2 1, LibPsumPowMeanJ.psum_map_pw K 2 2,
    LibPsumPowMeanJ.length_map_, LibPsumPowMeanJ.length_map_] at h
  have h' : O.le
      (K.mul (psum K (l.map (fun x => K.add (K.mul (castN K l.length) x) (K.neg (psum K l 1)))) 2)
        (psum K (l.map (fun x => K.add (K.mul (castN K l.length) x) (K.neg (psum K l 1)))) 2))
      (K.mul (castN K l.length)
        (psum K (l.map (fun x => K.add (K.mul (castN K l.length) x) (K.neg (psum K l 1)))) 4)) := h
  rw [LibCenteredSq.centered_sq K l] at h'
  exact h'

end LibCenteredQuartic

#print axioms LibCenteredQuartic.centered_quartic
