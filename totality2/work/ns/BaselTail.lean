/-
  ns/BaselTail.lean — T37 cycle 134: the tail of Σ 1/n² (piece of Agmon's inequality ‖u‖_∞² ≤ C‖∇u‖‖Δu‖ in
  3D, uniform in the truncation: the high modes cost 1/K).

  Lean 4 core plus ns/Basel (u_n = 1/(n+1), sq_le_diff, u_nn), ns/LatticeSum (tele_le).
    tail     Σ_{j<N} u_{K+j+1}² ≤ u_K        (Σ_{n>K} 1/(n+1)² ≤ 1/(K+1), every N)
-/
import ns.Basel

namespace BaselTail
open DetChain NSChain LibRing Basel

variable {R : Type} (K : CRing R)

theorem tail (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one) (Kk N : Nat) :
    Le K P (sumN K (fun j => K.mul (u (Kk + j + 1)) (u (Kk + j + 1))) N) (u Kk) :=
  LatticeSum.tele_le K P (fun j => u (Kk + j)) (fun j => K.mul (u (Kk + j)) (u (Kk + j)))
    (fun j => u_nn K P u hu (Kk + j)) (fun j => sq_le_diff K P u hu (Kk + j)) N

end BaselTail

#print axioms BaselTail.tail
