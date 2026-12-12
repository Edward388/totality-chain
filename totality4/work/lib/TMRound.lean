/-
  lib/TMRound.lean — T46 shared library, cycle 95: rounding of Taylor models (for fixed-point computation).

    ev_map_bound     |g c| ≤ δ for all c, |s| ≤ w ⇒ |Σ g(p_i) s^i| ≤ Σ δ w^i
    ev_sub_map       p(s) − (rnd p)(s) = (c ↦ c − rnd c)(p)(s)
    rep_round        if |c − rnd c| ≤ δ (all c) then (p, r) ⇒ (map rnd p, r + Σ_{i<|p|} δ w^i)
  (agent3 plan: "fixed-point naturals (num/2^P) … outward rounded to dyadics" — rounding the coefficients to the 2^{−P} grid only adds δ Σ wⁱ to the remainder.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TMOps

namespace LibTMR
open DetChain LibRing LibCS LibGron LibCauchy LibPoly LibTM

variable {R : Type} (K : CRing R) (P : Pos K) (htot : ∀ x, P.nn x ∨ P.nn (K.neg x))

theorem ev_const_nn {δ w : R} (hδ : P.nn δ) (hw : P.nn w) : ∀ p : List R, P.nn (ev K (p.map (fun _ => δ)) w)
  | [] => P.nn_zero
  | _ :: p => by
    show P.nn (K.add δ (K.mul w (ev K (p.map (fun _ => δ)) w)))
    exact P.nn_add _ _ hδ (P.nn_mul _ _ hw (ev_const_nn hδ hw p))

include htot in
theorem ev_map_bound (g : R → R) {δ w s : R} (hδ : P.nn δ) (hw : P.nn w) (hg : ∀ c, Close K P δ (g c) K.zero)
    (hs : Close K P w s K.zero) : ∀ p : List R,
    Close K P (ev K (p.map (fun _ => δ)) w) (ev K (p.map g) s) K.zero
  | [] => close_refl K P P.nn_zero K.zero
  | c :: p => by
    show Close K P (K.add δ (K.mul w (ev K (p.map (fun _ => δ)) w))) (K.add (g c) (K.mul s (ev K (p.map g) s))) K.zero
    have h := close_add K P (hg c) (close_mul_tot K P htot hs (ev_map_bound g hδ hw hg hs p) (ev_const_nn K P hδ hw p))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at h
    exact h

theorem ev_sub_map (rnd : R → R) (s : R) : ∀ p : List R,
    sub K (ev K p s) (ev K (p.map rnd) s) = ev K (p.map (fun c => K.add c (K.neg (rnd c)))) s
  | [] => by show sub K K.zero K.zero = K.zero; lib_ring
  | c :: p => by
    show sub K (K.add c (K.mul s (ev K p s))) (K.add (rnd c) (K.mul s (ev K (p.map rnd) s)))
      = K.add (K.add c (K.neg (rnd c))) (K.mul s (ev K (p.map (fun c => K.add c (K.neg (rnd c)))) s))
    rw [← ev_sub_map rnd s p]; lib_ring

include htot in
/-- **Rounding.** -/
theorem rep_round {f : R → R} {p : List R} {r w δ : R} (rnd : R → R) (hw : P.nn w) (hδ : P.nn δ)
    (hrnd : ∀ c, Close K P δ (K.add c (K.neg (rnd c))) K.zero) (hf : Rep K P f p r w) :
    Rep K P f (p.map rnd) (K.add r (ev K (p.map (fun _ => δ)) w)) w := by
  intro s hs
  have h1 := hf s hs
  have h2 := ev_map_bound K P htot (fun c => K.add c (K.neg (rnd c))) hδ hw hrnd hs p
  rw [← ev_sub_map K rnd s p] at h2
  exact close_tri K P h1 (close_of_sub K P h2)

end LibTMR

#print axioms LibTMR.ev_map_bound
#print axioms LibTMR.rep_round
