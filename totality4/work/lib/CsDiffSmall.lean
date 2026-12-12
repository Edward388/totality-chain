/-
  lib/CsDiffSmall.lean — T46 shared library: the cosine difference formula for the limits, |m|, |d| ≤ 1, up to any e > 0
  (Archimedean ordered field, 1 ≠ 0).
    cs_diff_prod            cos(m − d) − cos(m + d) = 2 sin m sin d
    sn_diff_prod            sin(m + d) − sin(m − d) = 2 cos m sin d
    cs_diff_lower           sin m ≥ s, sin d ≥ t ≥ 0, s ≥ 0 ⇒ cos(m − d) − cos(m + d) ≥ 2 s t − e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsAddLim
import lib.CsSnLimSub

namespace LibCsDiffSmall
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibSinCosSeries LibCsAddLim LibCsSnLimSub

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **cos(m − d) − cos(m + d) = 2 sin m sin d** for the limits. -/
theorem cs_diff_prod (arch : ∀ x, ∃ n, le K P x (castN K n)) {m d Cm Cd Sm Sd Ca Cb : R}
    (hm : Close K P K.one m K.zero) (hd : Close K P K.one d K.zero)
    (hCm : SConv K P (kSp K P) (cs K P F m) Cm) (hCd : SConv K P (kSp K P) (cs K P F d) Cd)
    (hSm : SConv K P (kSp K P) (sn K P F m) Sm) (hSd : SConv K P (kSp K P) (sn K P F d) Sd)
    (hCa : SConv K P (kSp K P) (cs K P F (K.add m (K.neg d))) Ca) (hCb : SConv K P (kSp K P) (cs K P F (K.add m d)) Cb) :
    ∀ e, PosE K P e → Close K P e (sub K Ca Cb) (K.mul (two K) (K.mul Sm Sd)) := fun e he => by
  have hh := half_pos K P F he
  have c1 := cs_sub_lim K P F h10 arch hm hd hCm hCd hSm hSd hCa _ hh
  have c2 := close_neg K P (cs_add_lim K P F h10 arch hm hd hCm hCd hSm hSd hCb _ hh)
  have c := close_add K P c1 c2
  rw [half_add K P F he] at c
  rw [show K.add (K.add (K.mul Cm Cd) (K.mul Sm Sd)) (K.neg (K.add (K.mul Cm Cd) (K.neg (K.mul Sm Sd))))
    = K.mul (two K) (K.mul Sm Sd) by unfold two; lib_ring] at c
  rw [show sub K Ca Cb = K.add Ca (K.neg Cb) by unfold sub; rfl]
  exact c

include h10 in
/-- **Lower bound for the cosine difference.** -/
theorem cs_diff_lower (arch : ∀ x, ∃ n, le K P x (castN K n)) {m d Cm Cd Sm Sd Ca Cb s t : R}
    (hm : Close K P K.one m K.zero) (hd : Close K P K.one d K.zero)
    (hCm : SConv K P (kSp K P) (cs K P F m) Cm) (hCd : SConv K P (kSp K P) (cs K P F d) Cd)
    (hSm : SConv K P (kSp K P) (sn K P F m) Sm) (hSd : SConv K P (kSp K P) (sn K P F d) Sd)
    (hCa : SConv K P (kSp K P) (cs K P F (K.add m (K.neg d))) Ca) (hCb : SConv K P (kSp K P) (cs K P F (K.add m d)) Cb)
    (hs : P.nn s) (ht : P.nn t) (hsm : le K P s Sm) (htd : le K P t Sd) :
    ∀ e, PosE K P e → le K P (sub K (K.mul (two K) (K.mul s t)) e) (sub K Ca Cb) := fun e he => by
  have c := (cs_diff_prod K P F h10 arch hm hd hCm hCd hSm hSd hCa hCb e he).2
  have p := LibExpBound.le_mul2 K P hs ht hsm htd
  have q := P.nn_add _ _ c (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) p)
  show P.nn (sub K (sub K Ca Cb) (sub K (K.mul (two K) (K.mul s t)) e))
  rw [show K.add (sub K e (sub K (K.mul (two K) (K.mul Sm Sd)) (sub K Ca Cb))) (K.mul (two K) (sub K (K.mul Sm Sd) (K.mul s t)))
    = sub K (sub K Ca Cb) (sub K (K.mul (two K) (K.mul s t)) e) by unfold sub; lib_ring] at q
  exact q

include h10 in
/-- **sin(m + d) − sin(m − d) = 2 cos m sin d** for the limits. -/
theorem sn_diff_prod (arch : ∀ x, ∃ n, le K P x (castN K n)) {m d Cm Cd Sm Sd Sa Sb : R}
    (hm : Close K P K.one m K.zero) (hd : Close K P K.one d K.zero)
    (hCm : SConv K P (kSp K P) (cs K P F m) Cm) (hCd : SConv K P (kSp K P) (cs K P F d) Cd)
    (hSm : SConv K P (kSp K P) (sn K P F m) Sm) (hSd : SConv K P (kSp K P) (sn K P F d) Sd)
    (hSa : SConv K P (kSp K P) (sn K P F (K.add m (K.neg d))) Sa) (hSb : SConv K P (kSp K P) (sn K P F (K.add m d)) Sb) :
    ∀ e, PosE K P e → Close K P e (sub K Sb Sa) (K.mul (two K) (K.mul Cm Sd)) := fun e he => by
  have hh := half_pos K P F he
  have c1 := LibSnAddLim.sn_add_lim K P F h10 arch hm hd hCm hCd hSm hSd hSb _ hh
  have c2 := close_neg K P (sn_sub_lim K P F h10 arch hm hd hCm hCd hSm hSd hSa _ hh)
  have c := close_add K P c1 c2
  rw [half_add K P F he] at c
  rw [show K.add (K.add (K.mul Cm Sd) (K.mul Sm Cd)) (K.neg (K.add (K.mul Sm Cd) (K.neg (K.mul Cm Sd))))
    = K.mul (two K) (K.mul Cm Sd) by unfold two; lib_ring] at c
  rw [show sub K Sb Sa = K.add Sb (K.neg Sa) by unfold sub; rfl]
  exact c

end LibCsDiffSmall

#print axioms LibCsDiffSmall.cs_diff_prod
#print axioms LibCsDiffSmall.cs_diff_lower
#print axioms LibCsDiffSmall.sn_diff_prod
