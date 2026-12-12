/-
  lib/CsSnLimLip2.lean — T46 shared library: the cosine and sine limits are 32-Lipschitz on |x| ≤ 2, up to any e > 0,
  and near an approximate zero of the cosine limit the cosine limit stays small (ordered field, 1 ≠ 0).
    cs_lim_lip2             |x|, |y| ≤ 2, |x − y| ≤ d ⇒ |Cx − Cy| ≤ 32 d + e
    sn_lim_lip2             the same for the sine
    cs_near_zero            |Cx| ≤ a, |x − y| ≤ d ⇒ |Cy| ≤ a + 32 d + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnLim
import lib.CsSnLip2

namespace LibCsSnLimLip2
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSinCosSeries LibCsSnLim LibCsSnLip2 LibEtBound2

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **The cosine limit is 32-Lipschitz on |x| ≤ 2.** -/
theorem cs_lim_lip2 {x y d Cx Cy : R} (hx : Close K P (two K) x K.zero) (hy : Close K P (two K) y K.zero)
    (hd : Close K P d x y) (hCx : SConv K P (kSp K P) (cs K P F x) Cx) (hCy : SConv K P (kSp K P) (cs K P F y) Cy) :
    ∀ e, PosE K P e → Close K P (K.add (K.mul (K.mul d (S16 K)) (two K)) e) Cx Cy :=
  lim_close K P F (fun n => cs_lip2 K P F h10 hx hy hd n) hCx hCy

include h10 in
/-- **The sine limit is 32-Lipschitz on |x| ≤ 2.** -/
theorem sn_lim_lip2 {x y d Sx Sy : R} (hx : Close K P (two K) x K.zero) (hy : Close K P (two K) y K.zero)
    (hd : Close K P d x y) (hSx : SConv K P (kSp K P) (sn K P F x) Sx) (hSy : SConv K P (kSp K P) (sn K P F y) Sy) :
    ∀ e, PosE K P e → Close K P (K.add (K.mul (K.mul d (S16 K)) (two K)) e) Sx Sy :=
  lim_close K P F (fun n => sn_lip2 K P F h10 hx hy hd n) hSx hSy

include h10 in
/-- **Near an approximate zero the cosine limit stays small.** -/
theorem cs_near_zero {x y d a Cx Cy : R} (hx : Close K P (two K) x K.zero) (hy : Close K P (two K) y K.zero)
    (hd : Close K P d x y) (hCx : SConv K P (kSp K P) (cs K P F x) Cx) (hCy : SConv K P (kSp K P) (cs K P F y) Cy)
    (ha : Close K P a Cx K.zero) :
    ∀ e, PosE K P e → Close K P (K.add a (K.add (K.mul (K.mul d (S16 K)) (two K)) e)) Cy K.zero := fun e he =>
  close_tri K P (close_symm K P (cs_lim_lip2 K P F h10 hx hy hd hCx hCy e he)) ha |> fun c => by
    rw [show K.add (K.add (K.mul (K.mul d (S16 K)) (two K)) e) a = K.add a (K.add (K.mul (K.mul d (S16 K)) (two K)) e) by lib_ring] at c
    exact c

end LibCsSnLimLip2

#print axioms LibCsSnLimLip2.cs_lim_lip2
#print axioms LibCsSnLimLip2.sn_lim_lip2
#print axioms LibCsSnLimLip2.cs_near_zero
