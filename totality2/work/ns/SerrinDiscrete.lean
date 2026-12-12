/-
  ns/SerrinDiscrete.lean — T37 cycle 145: a Prodi–Serrin-type discrete criterion.

  Lean 4 core plus the shared lib/Gronwall (comparison, le), lib/RingTac. If z_{k+1} ≤ (1 + a_k) z_k with
  a_k ≥ 0 (a_k = hC‖u_k‖²_∞/ν from the stretching estimate), then
      z_N ≤ Π_{k<N} (1 + a_k) · z_0
  so the enstrophy stays bounded on any interval where Σ_k a_k (i.e. ∫‖u‖²_∞ dt) is finite — the product
  is bounded by any bound on Π(1 + a_k), e.g. by Bernoulli-type estimates for small a_k.
-/
import lib.Gronwall

namespace SerrinDiscrete
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (P : Pos K)

def prodC (a : Nat → R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (K.add K.one (a n)) (prodC a n)

theorem serrin (z a : Nat → R) (ha : ∀ k, P.nn (a k)) (hone : P.nn K.one)
    (step : ∀ k, le K P (z (k + 1)) (K.mul (K.add K.one (a k)) (z k))) :
    ∀ N, le K P (z N) (K.mul (prodC K a N) (z 0)) := by
  have c := comparison K P z (fun N => K.mul (prodC K a N) (z 0)) (fun k => K.add K.one (a k)) (fun _ => K.zero)
    (fun k => P.nn_add _ _ hone (ha k))
    (fun k => by rw [show K.add (K.mul (K.add K.one (a k)) (z k)) K.zero = K.mul (K.add K.one (a k)) (z k) by lib_ring]; exact step k)
    (fun k => by show K.mul (K.mul (K.add K.one (a k)) (prodC K a k)) (z 0) = K.add (K.mul (K.add K.one (a k)) (K.mul (prodC K a k) (z 0))) K.zero; lib_ring)
    (by show le K P (z 0) (K.mul K.one (z 0)); unfold le; rw [show sub K (K.mul K.one (z 0)) (z 0) = K.zero by lib_ring]; exact P.nn_zero)
  exact c

end SerrinDiscrete

#print axioms SerrinDiscrete.serrin
