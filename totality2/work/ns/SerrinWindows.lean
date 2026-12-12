/-
  ns/SerrinWindows.lean — T37 cycle 164: continuation by windows of half budget.

  Lean 4 core plus ns/SerrinSum (serrin_sum, sumA), lib/Gronwall (gronwall_hom, pw), lib/RingTac.
    window    z ≥ 0, z_{k+1} ≤ (1 + a_k) z_k, 2 S_L ≤ 1  ⇒  z_L ≤ 2 z_0
    windows   if every window [jL, (j + 1)L) has budget 2 Σ a ≤ 1, then z_{JL} ≤ 2^J z_0
  With a_k = hc²‖u_k‖²_∞/(2ν): if ‖u‖_∞ is bounded on the run, windows of a fixed length L have budget ≤ 1/2 and
  the enstrophy grows at most like 2^{N/L} — Prodi–Serrin continuation in discrete form.
-/
import ns.SerrinSum

namespace SerrinWindows
open DetChain LibRing LibCS LibGron SerrinDiscrete SerrinSum

variable {R : Type} (K : CRing R) (P : Pos K)

def two : R := K.add K.one K.one

theorem window (z a : Nat → R) (ha : ∀ k, P.nn (a k)) (hone : P.nn K.one) (hz : ∀ k, P.nn (z k))
    (step : ∀ k, le K P (z (k + 1)) (K.mul (K.add K.one (a k)) (z k)))
    (L : Nat) (hS : P.nn (sub K K.one (K.add (sumA K a L) (sumA K a L)))) :
    le K P (z L) (K.mul (two K) (z 0)) := by
  have hS1 : P.nn (sub K K.one (sumA K a L)) := by
    rw [show sub K K.one (sumA K a L) = K.add (sub K K.one (K.add (sumA K a L) (sumA K a L))) (sumA K a L) by lib_ring]
    exact P.nn_add _ _ hS (sumA_nn K P a ha L)
  have s := serrin_sum K P z a ha hone (hz 0) step L hS1
  -- z_L ≤ 2 z_L (1 − S) ≤ 2 z_0
  have m := le_mul_left K P (P.nn_add _ _ hone hone) s
  have g : le K P (z L) (K.mul (two K) (K.mul (z L) (sub K K.one (sumA K a L)))) := by
    unfold le
    rw [show sub K (K.mul (two K) (K.mul (z L) (sub K K.one (sumA K a L)))) (z L)
        = K.mul (z L) (sub K K.one (K.add (sumA K a L) (sumA K a L))) by unfold two; lib_ring]
    exact P.nn_mul _ _ (hz L) hS
  exact le_trans K P g m

/-- **Windows of half budget.** -/
theorem windows (z a : Nat → R) (ha : ∀ k, P.nn (a k)) (hone : P.nn K.one) (hz : ∀ k, P.nn (z k))
    (step : ∀ k, le K P (z (k + 1)) (K.mul (K.add K.one (a k)) (z k))) (L : Nat)
    (hS : ∀ j, P.nn (sub K K.one (K.add (sumA K (fun k => a (j * L + k)) L) (sumA K (fun k => a (j * L + k)) L))))
    (J : Nat) : le K P (z (J * L)) (K.mul (pw K (two K) J) (z 0)) := by
  have hw : ∀ j, le K P (z ((j + 1) * L)) (K.mul (two K) (z (j * L))) := fun j => by
    have w := window K P (fun k => z (j * L + k)) (fun k => a (j * L + k)) (fun k => ha _) hone (fun k => hz _)
      (fun k => step (j * L + k)) L (hS j)
    rw [show (j + 1) * L = j * L + L by rw [Nat.succ_mul]]
    exact w
  have g := gronwall_hom K P (fun j => z (j * L)) (two K) (P.nn_add _ _ hone hone) hw J
  rw [show z (0 * L) = z 0 by rw [Nat.zero_mul]] at g
  exact g

end SerrinWindows

#print axioms SerrinWindows.window
#print axioms SerrinWindows.windows
