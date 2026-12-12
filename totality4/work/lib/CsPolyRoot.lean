/-
  lib/CsPolyRoot.lean — T46 shared library: the cosine partial sums as coefficient-list polynomials, and a root of
  each partial sum c_{j+2} between 1 and 2 by bisection (ordered field with a sign test, Archimedean, 1 ≠ 0).
    mono k c                the list [0, …, 0, c] (k zeros):  ev = c x^k
    csL n                   coefficient list with ev (csL n) x = cs x n
    ev_mono, ev_csL
    cs_one_nn               cs 1 (j+1) ≥ 0
    cs_poly_root            −c_{j+2} changes sign on [1, 2] ⇒ a Cauchy-real root r of c_{j+2}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsPartialTwo
import lib.IVTRoot
import lib.ExpLip

namespace LibCsPolyRoot
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibPoly LibCxPoly LibIVTRoot LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibSnCsAlt LibCsPartialTwo

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def mono : Nat → R → List R
  | 0, c => [c]
  | k + 1, c => K.zero :: mono k c

theorem ev_mono (x : R) : ∀ k c, ev K (mono K k c) x = K.mul c (LibGeomCauchy.pw K x k)
  | 0, c => by show K.add c (K.mul x K.zero) = K.mul c K.one; lib_ring
  | k + 1, c => by
    show K.add K.zero (K.mul x (ev K (mono K k c) x)) = K.mul c (K.mul (LibGeomCauchy.pw K x k) x)
    rw [ev_mono x k c]; lib_ring

def csL : Nat → List R
  | 0 => []
  | n + 1 => addP K (csL n) (mono K (2 * n) (K.mul (sgn K n) (et K P F K.one (2 * n))))

theorem ev_csL (x : R) : ∀ n, ev K (csL K P F n) x = cs K P F x n
  | 0 => rfl
  | n + 1 => by
    show ev K (addP K (csL K P F n) (mono K (2 * n) (K.mul (sgn K n) (et K P F K.one (2 * n))))) x
      = K.add (cs K P F x n) (K.mul (sgn K n) (et K P F x (2 * n)))
    rw [ev_addP, ev_csL x n, ev_mono, LibExpLip.et_pw K P F x (2 * n)]; lib_ring

include h10 in
theorem cs_one_nn (j : Nat) : P.nn (cs K P F K.one (j + 1)) := by
  have r : le K P K.one K.one := by
    show P.nn (sub K K.one K.one); rw [show sub K K.one K.one = K.zero by unfold sub; lib_ring]; exact P.nn_zero
  have t := (cs_alt_bounds K P F h10 (LibOF.nn_one K P) r j).2
  have q := P.nn_add _ _ t (hv_nn K P F h10)
  have E := hv_hv K P F h10
  rw [show K.add (sub K (cs K P F K.one (j + 1)) (sub K K.one (K.mul (K.mul K.one K.one) (hv K P F)))) (hv K P F)
    = cs K P F K.one (j + 1) by unfold sub; lib_lc K [E] [K.one]] at q
  exact q

include h10 in
/-- **Each cosine partial sum c_{j+2} has a root (a Cauchy real), found by bisection on [1, 2].** -/
theorem cs_poly_root (sgn' : R → Bool) (sgn_t : ∀ x, sgn' x = true → P.nn x) (sgn_f : ∀ x, sgn' x = false → P.nn (K.neg x))
    (arch : ∀ x, ∃ n, le K P x (castN K n)) (j : Nat) :
    ∃ r : CR K P, (crR K P F h10).eqv
      (evS (crR K P F h10) ((mulC K (K.neg K.one) (csL K P F (j + 2))).map (ofR K P)) r) (crR K P F h10).zero := by
  apply ivt_root K P F h10 sgn' sgn_t sgn_f _ arch K.one (two K)
  · show P.nn (sub K (two K) K.one)
    rw [show sub K (two K) K.one = K.one by unfold two; unfold sub; lib_ring]; exact LibOF.nn_one K P
  · rw [ev_mulC, ev_csL]
    rw [show K.neg (K.mul (K.neg K.one) (cs K P F K.one (j + 2))) = cs K P F K.one (j + 2) by lib_ring]
    exact cs_one_nn K P F h10 (j + 1)
  · rw [ev_mulC, ev_csL]
    have t := cs_partial_two K P F h10 j
    have q := P.nn_add _ _ t (P.nn_mul _ _ (hv_nn K P F h10) (hv_nn K P F h10))
    rw [show K.add (sub K (K.neg (K.mul (hv K P F) (hv K P F))) (cs K P F (two K) (j + 2))) (K.mul (hv K P F) (hv K P F))
      = K.mul (K.neg K.one) (cs K P F (two K) (j + 2)) by unfold sub; lib_ring] at q
    exact q

end LibCsPolyRoot

#print axioms LibCsPolyRoot.ev_mono
#print axioms LibCsPolyRoot.ev_csL
#print axioms LibCsPolyRoot.cs_one_nn
#print axioms LibCsPolyRoot.cs_poly_root
