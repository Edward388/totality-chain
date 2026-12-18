/-
  hodge/CauchyBr.lean — HODGE goal HC-T3c0 (Cauchy tools for complex numbers): a complex number given by Gaussian
  rational approximations (stmt/hodgef CauchyC: |z_m - z_n|^2 <= e^2) is Cauchy exactly when its real and imaginary
  parts are Cauchy sequences of rationals in the sense of lib/CauchySeq (|a_m - a_n| <= e). This bridge brings the
  sum and product tools of lib/CauchySeq and lib/CauchyMul to the coefficients of the Riemann sums of HC-T3.
    nn_of_posQ, posE_of, posQ_of     the two positivity notions
    abs_le_of_sq                     x^2 <= e^2, e > 0  gives  -e <= x <= e
    sq_le_of                         -h <= x <= h  gives  x^2 <= h^2
    cauchy_re, cauchy_im             CauchyC z  gives Cauchy re z, Cauchy im z
    cauchy_of                        Cauchy re z, Cauchy im z  give CauchyC z
  Lean 4 core plus hodge/QAbs, hodge/LoClamp, hodge/PpLip, ns/SerrinAgmon, lib/CauchySeq. Proofs by hand.
-/
import hodge.QAbs
import hodge.LoClamp
import hodge.PpLip
import ns.SerrinAgmon
import lib.CauchySeq

namespace CauchyBr
open Open.HodgeF LibRat Open.RQ LibRing LibCauchy

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_of_posQ (e : Q) (h : PosQ e) : ratPos.nn e := by
  show ∃ n, e.num = Int.ofNat n
  cases hx : e.num with
  | ofNat n => exact ⟨n, rfl⟩
  | negSucc k =>
    have h' : 0 < e.num := h
    rw [hx] at h'
    cases h'

theorem posE_of (e : Q) (h : PosQ e) : PosE ratR ratPos e := ⟨nn_of_posQ e h, QAbs.ne_of_pos e h⟩

theorem posQ_of (e : Q) (h : PosE ratR ratPos e) : PosQ e := QAbs.pos_of e h.1 h.2

/-- **From squares to values:** x^2 <= e^2 with e > 0 gives e - x >= 0 and e + x >= 0. -/
theorem abs_le_of_sq (x e : Q) (he : ratPos.nn e) (he0 : e ≠ zeroQ) (h : ratPos.nn (A (M e e) (N (M x x)))) :
    ratPos.nn (A e (N x)) ∧ ratPos.nn (A e x) := by
  have e2 : M (absQ x) (absQ x) = M x x := QAbs.abs_sq x
  have h' : ratPos.nn (A (M e e) (N (M (absQ x) (absQ x)))) := by
    rw [e2]
    exact h
  have l : ratPos.nn (A e (N (absQ x))) :=
    SerrinAgmon.le_of_sq ratR ratPos ratOF (absQ x) e (QAbs.abs_nn x) he he0 h'
  obtain ⟨g1, g2⟩ := LoClamp.abs_ge x
  exact ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ l g1), PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ l g2)⟩

/-- **From values to squares:** h - x >= 0 and h + x >= 0 give h^2 - x^2 >= 0. -/
theorem sq_le_of (x h : Q) (h1 : ratPos.nn (A h (N x))) (h2 : ratPos.nn (A h x)) :
    ratPos.nn (A (M h h) (N (M x x))) :=
  PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ h1 h2)

/-- **The real part of a complex Cauchy number is Cauchy.** -/
theorem cauchy_re (z : CR) (h : CauchyC z) : Cauchy ratR ratPos (fun n => (z n).1) := fun e he => by
  obtain ⟨N0, hN⟩ := h e (posQ_of e he)
  refine ⟨N0, fun m n hm hn => ?_⟩
  have q : ratPos.nn (A (M e e) (N (A (M (A (z m).1 (N (z n).1)) (A (z m).1 (N (z n).1)))
      (M (A (z m).2 (N (z n).2)) (A (z m).2 (N (z n).2)))))) := QLe.nn_sub_of_le (hN m n hm hn)
  have hr : ratPos.nn (A (M e e) (N (M (A (z m).1 (N (z n).1)) (A (z m).1 (N (z n).1))))) :=
    PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ q (ratPos.nn_sq (A (z m).2 (N (z n).2))))
  obtain ⟨a1, a2⟩ := abs_le_of_sq _ e he.1 he.2 hr
  refine ⟨?_, ?_⟩
  · show ratPos.nn (A e (N (A (z m).1 (N (z n).1))))
    exact a1
  · show ratPos.nn (A e (N (A (z n).1 (N (z m).1))))
    exact PpLip.nn_eq (by lib_ring) a2

/-- **The imaginary part of a complex Cauchy number is Cauchy.** -/
theorem cauchy_im (z : CR) (h : CauchyC z) : Cauchy ratR ratPos (fun n => (z n).2) := fun e he => by
  obtain ⟨N0, hN⟩ := h e (posQ_of e he)
  refine ⟨N0, fun m n hm hn => ?_⟩
  have q : ratPos.nn (A (M e e) (N (A (M (A (z m).1 (N (z n).1)) (A (z m).1 (N (z n).1)))
      (M (A (z m).2 (N (z n).2)) (A (z m).2 (N (z n).2)))))) := QLe.nn_sub_of_le (hN m n hm hn)
  have hr : ratPos.nn (A (M e e) (N (M (A (z m).2 (N (z n).2)) (A (z m).2 (N (z n).2))))) :=
    PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ q (ratPos.nn_sq (A (z m).1 (N (z n).1))))
  obtain ⟨a1, a2⟩ := abs_le_of_sq _ e he.1 he.2 hr
  refine ⟨?_, ?_⟩
  · show ratPos.nn (A e (N (A (z m).2 (N (z n).2))))
    exact a1
  · show ratPos.nn (A e (N (A (z n).2 (N (z m).2))))
    exact PpLip.nn_eq (by lib_ring) a2

theorem ex_c1 (h a b : Q) : A h (A a (N b)) = A h (N (A b (N a))) := by lib_ring

theorem ex_c2 (h a b : Q) : A h (A a (N b)) = A h (N (A b (N a))) := ex_c1 h a b

/-- **Real and imaginary parts Cauchy give a complex Cauchy number.** -/
theorem cauchy_of (z : CR) (hr : Cauchy ratR ratPos (fun n => (z n).1))
    (hi : Cauchy ratR ratPos (fun n => (z n).2)) : CauchyC z := fun e he => by
  have hE := posE_of e he
  have hh := half_pos ratR ratPos ratOF hE
  obtain ⟨N1, h1⟩ := hr _ hh
  obtain ⟨N2, h2⟩ := hi _ hh
  refine ⟨N1 + N2, fun m n hm hn => ?_⟩
  have c1 := h1 m n (le_l hm) (le_l hn)
  have c2 := h2 m n (le_r hm) (le_r hn)
  have s1 := sq_le_of (A (z m).1 (N (z n).1)) (half ratR ratPos ratOF e) (c1.1 : ratPos.nn (A (half ratR ratPos ratOF e) (N (A (z m).1 (N (z n).1)))))
    (PpLip.nn_eq (ex_c1 (half ratR ratPos ratOF e) (z m).1 (z n).1)
      (c1.2 : ratPos.nn (A (half ratR ratPos ratOF e) (N (A (z n).1 (N (z m).1))))))
  have s2 := sq_le_of (A (z m).2 (N (z n).2)) (half ratR ratPos ratOF e) (c2.1 : ratPos.nn (A (half ratR ratPos ratOF e) (N (A (z m).2 (N (z n).2)))))
    (PpLip.nn_eq (ex_c2 (half ratR ratPos ratOF e) (z m).2 (z n).2)
      (c2.2 : ratPos.nn (A (half ratR ratPos ratOF e) (N (A (z n).2 (N (z m).2))))))
  have hsq := ratPos.nn_sq (half ratR ratPos ratOF e)
  have ee : A (half ratR ratPos ratOF e) (half ratR ratPos ratOF e) = e := half_add ratR ratPos ratOF hE
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M e e) (N (A (M (A (z m).1 (N (z n).1)) (A (z m).1 (N (z n).1)))
      (M (A (z m).2 (N (z n).2)) (A (z m).2 (N (z n).2))))))
  rw [← ee]
  generalize half ratR ratPos ratOF e = hv at s1 s2 hsq ⊢
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ s1 s2)
    (ratPos.nn_add _ _ hsq hsq))

end CauchyBr

#print axioms CauchyBr.nn_of_posQ
#print axioms CauchyBr.posE_of
#print axioms CauchyBr.posQ_of
#print axioms CauchyBr.abs_le_of_sq
#print axioms CauchyBr.sq_le_of
#print axioms CauchyBr.cauchy_re
#print axioms CauchyBr.cauchy_im
#print axioms CauchyBr.ex_c1
#print axioms CauchyBr.ex_c2
#print axioms CauchyBr.cauchy_of
