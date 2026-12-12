/-
  ns/StepStab3.lean — T37 cycle 922 (goal G614b, piece 2): the 3D form of StepStab, over any commutative ring with
  a nonnegative cone (ℚ included). For the projected step comb (ProjStep) with (1 + x_p)ι_p = 1:
    comb_sub      comb(a, G) − comb(b, H) = comb(a − b, G − H)          (the step is linear)
    mode_stab     |comb(d, G)|² ≤ (1 + h)|d|² + (h + h²)|G|²
    sum_stab      Σ_{p<N} |comb_p(d_p, G_p)|² ≤ (1 + h) Σ_p |d_p|² + (h + h²) Σ_p |G_p|²
  So two solutions a, b of the projected 3D scheme satisfy
    D_{t+1} ≤ (1 + h) D_t + (h + h²) Σ_p |P N_p(a_t) − P N_p(b_t)|²,   D_t = Σ_p |a_{t,p} − b_{t,p}|².

  Lean 4 core plus ns/StepStab (step_diff), ns/ProjStep (comb), ns/DyadicLarge (sum_le, le_add').
-/
import ns.StepStab
import ns.ProjStep

namespace StepStab3
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ProjStep StepStab

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

def sub3 (a b : V3 R) : V3 R := ⟨K.add a.x (K.neg b.x), K.add a.y (K.neg b.y), K.add a.z (K.neg b.z)⟩

theorem comb_sub (ι x h : R) (a b G H : V3 R) :
    sub3 K (comb K ι x h a G) (comb K ι x h b H) = comb K ι x h (sub3 K a b) (sub3 K G H) := by
  cases a with
  | mk a1 a2 a3 => cases b with
    | mk b1 b2 b3 => cases G with
      | mk g1 g2 g3 => cases H with
        | mk h1 h2 h3 =>
          show (⟨K.add (K.mul (K.add (K.mul (K.add K.one (K.neg x)) a1) (K.mul h g1)) ι)
                  (K.neg (K.mul (K.add (K.mul (K.add K.one (K.neg x)) b1) (K.mul h h1)) ι)),
                K.add (K.mul (K.add (K.mul (K.add K.one (K.neg x)) a2) (K.mul h g2)) ι)
                  (K.neg (K.mul (K.add (K.mul (K.add K.one (K.neg x)) b2) (K.mul h h2)) ι)),
                K.add (K.mul (K.add (K.mul (K.add K.one (K.neg x)) a3) (K.mul h g3)) ι)
                  (K.neg (K.mul (K.add (K.mul (K.add K.one (K.neg x)) b3) (K.mul h h3)) ι))⟩ : V3 R)
            = ⟨K.mul (K.add (K.mul (K.add K.one (K.neg x)) (K.add a1 (K.neg b1))) (K.mul h (K.add g1 (K.neg h1)))) ι,
               K.mul (K.add (K.mul (K.add K.one (K.neg x)) (K.add a2 (K.neg b2))) (K.mul h (K.add g2 (K.neg h2)))) ι,
               K.mul (K.add (K.mul (K.add K.one (K.neg x)) (K.add a3 (K.neg b3))) (K.mul h (K.add g3 (K.neg h3)))) ι⟩
          have e1 : K.add (K.mul (K.add (K.mul (K.add K.one (K.neg x)) a1) (K.mul h g1)) ι)
              (K.neg (K.mul (K.add (K.mul (K.add K.one (K.neg x)) b1) (K.mul h h1)) ι))
              = K.mul (K.add (K.mul (K.add K.one (K.neg x)) (K.add a1 (K.neg b1))) (K.mul h (K.add g1 (K.neg h1)))) ι := by lib_ring
          have e2 : K.add (K.mul (K.add (K.mul (K.add K.one (K.neg x)) a2) (K.mul h g2)) ι)
              (K.neg (K.mul (K.add (K.mul (K.add K.one (K.neg x)) b2) (K.mul h h2)) ι))
              = K.mul (K.add (K.mul (K.add K.one (K.neg x)) (K.add a2 (K.neg b2))) (K.mul h (K.add g2 (K.neg h2)))) ι := by lib_ring
          have e3 : K.add (K.mul (K.add (K.mul (K.add K.one (K.neg x)) a3) (K.mul h g3)) ι)
              (K.neg (K.mul (K.add (K.mul (K.add K.one (K.neg x)) b3) (K.mul h h3)) ι))
              = K.mul (K.add (K.mul (K.add K.one (K.neg x)) (K.add a3 (K.neg b3))) (K.mul h (K.add g3 (K.neg h3)))) ι := by lib_ring
          rw [e1, e2, e3]

theorem mode_stab (ι x h : R) (d G : V3 R) (hx : P.nn x) (hh : P.nn h) (hι : K.mul (K.add K.one x) ι = K.one) :
    Le K P (dot3 K (comb K ι x h d G) (comb K ι x h d G))
      (K.add (K.mul (K.add K.one h) (dot3 K d d)) (K.mul (K.add h (K.mul h h)) (dot3 K G G))) := by
  have s := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ (step_diff K P x ι h d.x G.x hx hh hι) (step_diff K P x ι h d.y G.y hx hh hι))
    (step_diff K P x ι h d.z G.z hx hh hι)
  cases s with
  | intro w hw =>
    refine ⟨w, hw.1, ?_⟩
    have t := hw.2
    show K.add (K.add (K.add (K.mul (K.mul (K.add (K.mul (K.add K.one (K.neg x)) d.x) (K.mul h G.x)) ι)
        (K.mul (K.add (K.mul (K.add K.one (K.neg x)) d.x) (K.mul h G.x)) ι))
        (K.mul (K.mul (K.add (K.mul (K.add K.one (K.neg x)) d.y) (K.mul h G.y)) ι)
        (K.mul (K.add (K.mul (K.add K.one (K.neg x)) d.y) (K.mul h G.y)) ι)))
        (K.mul (K.mul (K.add (K.mul (K.add K.one (K.neg x)) d.z) (K.mul h G.z)) ι)
        (K.mul (K.add (K.mul (K.add K.one (K.neg x)) d.z) (K.mul h G.z)) ι))) w
      = K.add (K.mul (K.add K.one h) (K.add (K.add (K.mul d.x d.x) (K.mul d.y d.y)) (K.mul d.z d.z)))
        (K.mul (K.add h (K.mul h h)) (K.add (K.add (K.mul G.x G.x) (K.mul G.y G.y)) (K.mul G.z G.z)))
    rw [t]; lib_ring

theorem sum_stab (ι x : Nat → R) (h : R) (d G : Nat → V3 R) (hx : ∀ p, P.nn (x p)) (hh : P.nn h)
    (hι : ∀ p, K.mul (K.add K.one (x p)) (ι p) = K.one) (N : Nat) :
    Le K P (sumN K (fun p => dot3 K (comb K (ι p) (x p) h (d p) (G p)) (comb K (ι p) (x p) h (d p) (G p))) N)
      (K.add (K.mul (K.add K.one h) (sumN K (fun p => dot3 K (d p) (d p)) N))
        (K.mul (K.add h (K.mul h h)) (sumN K (fun p => dot3 K (G p) (G p)) N))) := by
  have s := sum_le K P _ _ (fun p => mode_stab K P (ι p) (x p) h (d p) (G p) (hx p) hh (hι p)) N
  rw [sumN_add K, sumN_mul_left, sumN_mul_left] at s
  exact s

end Gen

end StepStab3

#print axioms StepStab3.comb_sub
#print axioms StepStab3.mode_stab
#print axioms StepStab3.sum_stab
