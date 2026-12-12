/-
  ns/L3Interp.lean — T37 cycle 167: two square-root free bounds for the critical L³ norm (R1 branch).

  Lean 4 core plus ns/SumCS (cs_sum), ns/AgmonTime (lsum_le, lsum_nn), ns/Riccati, lib/RingTac.
  For values u_i ≥ 0 on a grid (or Fourier weights):
    l3_l2l4     (Σ u³)² ≤ (Σ u²)(Σ u⁴)                (Hölder 3 = (2 + 4)/2, by Cauchy–Schwarz)
    l3_linf     u_i ≤ M  ⇒  Σ u³ ≤ M Σ u²            (L³³ ≤ ‖u‖_∞ ‖u‖²₂)
  With the energy bound on Σu² the critical norm is controlled by ‖u‖_∞ (or by L⁴): the R1-gap asks for a
  bound of Σu³ by the data alone, which neither inequality gives.
-/
import ns.AgmonTime

namespace L3Interp
open DetChain NSChain LibRing SumCS AgmonTime

variable {R : Type} (K : CRing R) {I : Type}

theorem l3_l2l4 (P : Cone K) (u : I → R) (l : List I) :
    Le K P (sq K (lsum K (fun i => K.mul (u i) (sq K (u i))) l))
      (K.mul (lsum K (fun i => sq K (u i)) l) (lsum K (fun i => sq K (sq K (u i))) l)) :=
  cs_sum K P u (fun i => sq K (u i)) l

theorem l3_linf (P : Cone K) (u : I → R) (M : R) (hu : ∀ i, Le K P (u i) M) (l : List I) :
    Le K P (lsum K (fun i => K.mul (u i) (sq K (u i))) l) (K.mul M (lsum K (fun i => sq K (u i)) l)) := by
  have s := lsum_le K P (fun i => K.mul (u i) (sq K (u i))) (fun i => K.mul M (sq K (u i))) (fun i => by
    have m := Riccati.le_mul_left K P (sq K (u i)) _ _ (P.nn_sq (u i)) (hu i)
    rw [show K.mul (sq K (u i)) (u i) = K.mul (u i) (sq K (u i)) by lib_ring,
        show K.mul (sq K (u i)) M = K.mul M (sq K (u i)) by lib_ring] at m
    exact m) l
  rw [lsum_mul_left K M (fun i => sq K (u i)) l] at s
  exact s

end L3Interp

#print axioms L3Interp.l3_l2l4
#print axioms L3Interp.l3_linf
