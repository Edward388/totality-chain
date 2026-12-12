/-
  lib/ARSPair.lean — T46 shared library (G2603, for agent1 (Rankin–Selberg GL₂ × GL₂, local)):
    poly4 c1 c2 c3 c4      (1, −c1, c2, −c3, c4, 0, …)
    cv4_shift              (poly4 ∗ g)(k + 4) = g(k+4) − c1 g(k+3) + c2 g(k+2) − c3 g(k+1) + c4 g(k)
    pair_rec               w_m = V_m(t, p) V_m(s, q) satisfies the recursion with roots αγ, αδ, βγ, βδ:
                           w_{k+4} − ts w_{k+3} + (ps² + qt² − 2pq) w_{k+2} − pq ts w_{k+1} + p²q² w_k = 0
    rs_pair                Q ∗ w = 1 − pq X²,  Q = (1 − αγX)(1 − αδX)(1 − βγX)(1 − βδX)
                           (local Rankin–Selberg factor of two GL₂ Hecke eigen-sequences with Satake parameters αβ = p, γδ = q)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym3L

namespace LibARSPair
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibASym3L

def poly4 (c1 c2 c3 c4 : Int) : Nat → Int
  | 0 => 1
  | 1 => -c1
  | 2 => c2
  | 3 => -c3
  | 4 => c4
  | _ + 5 => 0

theorem cv4_shift (c1 c2 c3 c4 : Int) (g : Nat → Int) (k : Nat) :
    cv intR (poly4 c1 c2 c3 c4) g (k + 4) = g (k + 4) - c1 * g (k + 3) + c2 * g (k + 2) - c3 * g (k + 1) + c4 * g k := by
  show 1 * g (k + 4) + (-c1 * g (k + 3) + (c2 * g (k + 2) + (-c3 * g (k + 1) +
    cv intR (fun i => poly4 c1 c2 c3 c4 (i + 4)) g k))) = _
  rw [cv_head k (fun i => poly4 c1 c2 c3 c4 (i + 4)) g (fun _ => rfl)]
  show 1 * g (k + 4) + (-c1 * g (k + 3) + (c2 * g (k + 2) + (-c3 * g (k + 1) + c4 * g k))) = _
  generalize g (k + 4) = A4; generalize g (k + 3) = A3; generalize g (k + 2) = A2; generalize g (k + 1) = A1
  generalize g k = A0
  lib_int

def w (t p s q : Int) (m : Nat) : Int := V t p m * V s q m

/-- **The product of two Hecke sequences satisfies the degree-four recursion.** -/
theorem pair_rec (t p s q : Int) (k : Nat) :
    w t p s q (k + 4) - t * s * w t p s q (k + 3) + (p * (s * s) + q * (t * t) - 2 * (p * q)) * w t p s q (k + 2)
      - p * q * (t * s) * w t p s q (k + 1) + p * p * (q * q) * w t p s q k = 0 := by
  unfold w
  have a2 : V t p (k + 2) = t * V t p (k + 1) - p * V t p k := rfl
  have a3 : V t p (k + 3) = t * V t p (k + 2) - p * V t p (k + 1) := rfl
  have a4 : V t p (k + 4) = t * V t p (k + 3) - p * V t p (k + 2) := rfl
  have b2 : V s q (k + 2) = s * V s q (k + 1) - q * V s q k := rfl
  have b3 : V s q (k + 3) = s * V s q (k + 2) - q * V s q (k + 1) := rfl
  have b4 : V s q (k + 4) = s * V s q (k + 3) - q * V s q (k + 2) := rfl
  rw [a4, a3, a2, b4, b3, b2]
  generalize V t p (k + 1) = A1; generalize V t p k = A0
  generalize V s q (k + 1) = B1; generalize V s q k = B0
  lib_int

def numPQ (c : Int) : Nat → Int
  | 0 => 1
  | 1 => 0
  | 2 => -c
  | _ + 3 => 0

/-- **Local Rankin–Selberg factor of GL₂ × GL₂.** -/
theorem rs_pair (t p s q : Int) : ∀ k,
    cv intR (poly4 (t * s) (p * (s * s) + q * (t * t) - 2 * (p * q)) (p * q * (t * s)) (p * p * (q * q))) (w t p s q) k
      = numPQ (p * q) k
  | 0 => by show 1 * (1 * 1) = (1 : Int); lib_int
  | 1 => by show 1 * (t * s) + (-(t * s) * (1 * 1)) = (0 : Int); lib_int
  | 2 => by
    show 1 * ((t * t - p * 1) * (s * s - q * 1)) + (-(t * s) * (t * s) +
      ((p * (s * s) + q * (t * t) - 2 * (p * q)) * (1 * 1))) = -(p * q)
    lib_int
  | 3 => by
    show 1 * ((t * (t * t - p * 1) - p * t) * (s * (s * s - q * 1) - q * s)) + (-(t * s) * ((t * t - p * 1) * (s * s - q * 1)) +
      ((p * (s * s) + q * (t * t) - 2 * (p * q)) * (t * s) + (-(p * q * (t * s)) * (1 * 1)))) = (0 : Int)
    lib_int
  | k + 4 => by
    rw [cv4_shift]
    show _ = (0 : Int)
    have h := pair_rec t p s q k
    rw [show k + 4 = k + 4 from rfl]
    generalize w t p s q (k + 4) = W4 at h ⊢
    generalize w t p s q (k + 3) = W3 at h ⊢
    generalize w t p s q (k + 2) = W2 at h ⊢
    generalize w t p s q (k + 1) = W1 at h ⊢
    generalize w t p s q k = W0 at h ⊢
    rw [← h]

end LibARSPair

#print axioms LibARSPair.cv4_shift
#print axioms LibARSPair.pair_rec
#print axioms LibARSPair.rs_pair
