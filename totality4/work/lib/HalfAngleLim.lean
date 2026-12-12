/-
  lib/HalfAngleLim.lean — T46 shared library: the half-angle point of lib/HalfAngleAlg up to ≈ (Cauchy sequences
  over an ordered field), so that approximate square roots and inverses can be used (agent3 T45C-b5c).
  With 2w = 1 exactly and Cauchy c, s, h, u:
    2h² ≈ 1 + c, c² + s² ≈ 1, h u ≈ 1  ⇒  (h, s u w)² ≈ (c, s) in the rotation algebra (precision-wise rmul).
  The proof is a polynomial certificate: h² − (suw)² − c = A1 (2h² − 1 − c) + A2 (c² + s² − 1) + A3 (hu − 1)
  + (1 − 2w)(…), with Cauchy multipliers A_i.
    sub_zero_of_eqv, eqv_of_sub_zero   X ≈ Y ⇔ X − Y ≈ 0
    mul_zero_eqv                      a Cauchy, d ≈ 0 ⇒ a d ≈ 0
    cert3                             G = a1 d1 + a2 d2 + a3 d3 pointwise, a_i Cauchy, d_i ≈ 0 ⇒ G ≈ 0
    half_lim_fst, half_lim_snd        the two components
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CauchyMul
import lib.CReal
import lib.HalfAngleAlg

namespace LibHalfAngleLim
open DetChain LibRing LibCS LibGron LibCauchy LibCReal

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F in
theorem sub_zero_of_eqv {X Y : Nat → R} (h : Eqv K P X Y) : Eqv K P (fun n => sub K (X n) (Y n)) (constS K.zero) :=
  eqv_trans K P F (eqv_add K P F h (eqv_refl K P (negS K Y))) (eqv_add_neg K P Y)

theorem eqv_of_sub_zero {X Y : Nat → R} (h : Eqv K P (fun n => sub K (X n) (Y n)) (constS K.zero)) : Eqv K P X Y :=
  fun e he => by
  obtain ⟨N, hN⟩ := h e he
  refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
  · have h1 : P.nn (sub K e (sub K (sub K (X n) (Y n)) K.zero)) := (hN n hn).1
    show P.nn (sub K e (sub K (X n) (Y n)))
    rw [show sub K e (sub K (X n) (Y n)) = sub K e (sub K (sub K (X n) (Y n)) K.zero) by unfold sub; lib_ring]
    exact h1
  · have h2 : P.nn (sub K e (sub K K.zero (sub K (X n) (Y n)))) := (hN n hn).2
    show P.nn (sub K e (sub K (Y n) (X n)))
    rw [show sub K e (sub K (Y n) (X n)) = sub K e (sub K K.zero (sub K (X n) (Y n))) by unfold sub; lib_ring]
    exact h2

include F h10 in
theorem mul_zero_eqv {a d : Nat → R} (ha : Cauchy K P a) (hd : Eqv K P d (constS K.zero)) :
    Eqv K P (mulS K a d) (constS K.zero) :=
  eqv_trans K P F (eqv_mul K P F h10 ha (cauchy_const K P K.zero) (eqv_refl K P a) hd)
    (eqv_of_pt K P (fun n => by show K.mul (a n) K.zero = K.zero; lib_ring))

include F h10 in
theorem cert3 {G a1 a2 a3 d1 d2 d3 : Nat → R}
    (hG : ∀ n, G n = K.add (K.mul (a1 n) (d1 n)) (K.add (K.mul (a2 n) (d2 n)) (K.mul (a3 n) (d3 n))))
    (c1 : Cauchy K P a1) (c2 : Cauchy K P a2) (c3 : Cauchy K P a3)
    (e1 : Eqv K P d1 (constS K.zero)) (e2 : Eqv K P d2 (constS K.zero)) (e3 : Eqv K P d3 (constS K.zero)) :
    Eqv K P G (constS K.zero) := by
  have t := eqv_add K P F (mul_zero_eqv K P F h10 c1 e1)
    (eqv_add K P F (mul_zero_eqv K P F h10 c2 e2) (mul_zero_eqv K P F h10 c3 e3))
  refine eqv_trans K P F (eqv_of_pt K P hG) (eqv_trans K P F t (eqv_of_pt K P (fun n => ?_)))
  show K.add K.zero (K.add K.zero K.zero) = K.zero; lib_ring

section half
variable {c s h u : Nat → R} {w : R} (hw : K.mul (two K) w = K.one)
  (hc : Cauchy K P c) (hs : Cauchy K P s) (hh : Cauchy K P h) (hu : Cauchy K P u)
  (H1 : Eqv K P (fun n => K.mul (two K) (K.mul (h n) (h n))) (fun n => K.add K.one (c n)))
  (H2 : Eqv K P (fun n => K.add (K.mul (c n) (c n)) (K.mul (s n) (s n))) (constS K.one))
  (H3 : Eqv K P (fun n => K.mul (h n) (u n)) (constS K.one))

/-- 1 − c as a sequence. -/
def omc (c : Nat → R) : Nat → R := addS K (constS K.one) (negS K c)

include F hw hc hh hu H1 H2 H3 h10 in
theorem half_lim_fst :
    Eqv K P (fun n => (LibHalfAngleAlg.rmul K (h n, K.mul (K.mul (s n) (u n)) w) (h n, K.mul (K.mul (s n) (u n)) w)).1) c := by
  have hw0 : sub K K.one (K.mul (two K) w) = K.zero := by rw [hw]; unfold sub; lib_ring
  have co : Cauchy K P (omc K c) := cauchy_add K P F (cauchy_const K P K.one) (cauchy_neg K P hc)
  have cuu : Cauchy K P (mulS K u u) := cauchy_mul K P F h10 hu hu
  refine eqv_of_sub_zero K P (cert3 K P F h10
    (a1 := addS K (constS w) (mulS K (mulS K (omc K c) (mulS K u u)) (constS (K.mul w w))))
    (a2 := negS K (mulS K (mulS K u u) (constS (K.mul w w))))
    (a3 := negS K (mulS K (mulS K (omc K c) (addS K (constS K.one) (mulS K h u))) (constS w)))
    (d1 := fun n => sub K (K.mul (two K) (K.mul (h n) (h n))) (K.add K.one (c n)))
    (d2 := fun n => sub K (K.add (K.mul (c n) (c n)) (K.mul (s n) (s n))) K.one)
    (d3 := fun n => sub K (K.mul (h n) (u n)) K.one)
    (fun n => ?_) ?_ ?_ ?_ (sub_zero_of_eqv K P F H1) (sub_zero_of_eqv K P F H2) (sub_zero_of_eqv K P F H3))
  · show sub K (sub K (K.mul (h n) (h n)) (K.mul (K.mul (K.mul (s n) (u n)) w) (K.mul (K.mul (s n) (u n)) w))) (c n)
      = K.add (K.mul (K.add w (K.mul (K.mul (K.add K.one (K.neg (c n))) (K.mul (u n) (u n))) (K.mul w w)))
          (sub K (K.mul (two K) (K.mul (h n) (h n))) (K.add K.one (c n))))
        (K.add (K.mul (K.neg (K.mul (K.mul (u n) (u n)) (K.mul w w)))
          (sub K (K.add (K.mul (c n) (c n)) (K.mul (s n) (s n))) K.one))
        (K.mul (K.neg (K.mul (K.mul (K.add K.one (K.neg (c n))) (K.add K.one (K.mul (h n) (u n)))) w))
          (sub K (K.mul (h n) (u n)) K.one)))
    have e : sub K (sub K (K.mul (h n) (h n)) (K.mul (K.mul (K.mul (s n) (u n)) w) (K.mul (K.mul (s n) (u n)) w))) (c n)
      = K.add (K.add (K.mul (K.add w (K.mul (K.mul (K.add K.one (K.neg (c n))) (K.mul (u n) (u n))) (K.mul w w)))
          (sub K (K.mul (two K) (K.mul (h n) (h n))) (K.add K.one (c n))))
        (K.add (K.mul (K.neg (K.mul (K.mul (u n) (u n)) (K.mul w w)))
          (sub K (K.add (K.mul (c n) (c n)) (K.mul (s n) (s n))) K.one))
        (K.mul (K.neg (K.mul (K.mul (K.add K.one (K.neg (c n))) (K.add K.one (K.mul (h n) (u n)))) w))
          (sub K (K.mul (h n) (u n)) K.one))))
        (K.mul (sub K K.one (K.mul (two K) w))
          (K.add (sub K (K.mul (h n) (h n)) (c n))
            (K.mul (K.mul (K.add K.one (K.neg (c n))) (K.mul (K.mul (h n) (h n)) (K.mul (u n) (u n)))) w))) := by
      unfold sub two; lib_ring
    rw [e, hw0]; lib_ring
  · exact cauchy_add K P F (cauchy_const K P w)
      (cauchy_mul K P F h10 (cauchy_mul K P F h10 co cuu) (cauchy_const K P _))
  · exact cauchy_neg K P (cauchy_mul K P F h10 cuu (cauchy_const K P _))
  · exact cauchy_neg K P (cauchy_mul K P F h10 (cauchy_mul K P F h10 co
      (cauchy_add K P F (cauchy_const K P K.one) (cauchy_mul K P F h10 hh hu))) (cauchy_const K P w))

include F hw hs H3 h10 in
theorem half_lim_snd :
    Eqv K P (fun n => (LibHalfAngleAlg.rmul K (h n, K.mul (K.mul (s n) (u n)) w) (h n, K.mul (K.mul (s n) (u n)) w)).2) s := by
  have hw0 : sub K K.one (K.mul (two K) w) = K.zero := by rw [hw]; unfold sub; lib_ring
  have z := mul_zero_eqv K P F h10 hs (sub_zero_of_eqv K P F H3)
  refine eqv_of_sub_zero K P (eqv_trans K P F (eqv_of_pt K P (fun n => ?_)) z)
  show sub K (K.add (K.mul (h n) (K.mul (K.mul (s n) (u n)) w)) (K.mul (K.mul (K.mul (s n) (u n)) w) (h n))) (s n)
    = K.mul (s n) (sub K (K.mul (h n) (u n)) K.one)
  have e : sub K (K.add (K.mul (h n) (K.mul (K.mul (s n) (u n)) w)) (K.mul (K.mul (K.mul (s n) (u n)) w) (h n))) (s n)
    = K.add (K.mul (s n) (sub K (K.mul (h n) (u n)) K.one))
      (K.mul (sub K K.one (K.mul (two K) w)) (K.neg (K.mul (K.mul (h n) (s n)) (u n)))) := by
    unfold sub two; lib_ring
  rw [e, hw0]; lib_ring

end half
end LibHalfAngleLim

#print axioms LibHalfAngleLim.sub_zero_of_eqv
#print axioms LibHalfAngleLim.eqv_of_sub_zero
#print axioms LibHalfAngleLim.mul_zero_eqv
#print axioms LibHalfAngleLim.cert3
#print axioms LibHalfAngleLim.half_lim_fst
#print axioms LibHalfAngleLim.half_lim_snd
