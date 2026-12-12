/-
  ns/TransferBound.lean — T37 cycle 248 (goal G6): the transfer hypothesis hT of CNSerrin from the triad sum.

  Lean 4 core plus ns/TriadLinf (stretch), ns/LocalContAgmon (toCone, le_of_Le), ns/SerrinAgmon (le_of_sq),
  lib/OField. If the transfer T of a step is dominated by the triad sum of magnitudes,
      T² ≤ (Σ_p a_p Σ_q b_q c_{σ(p,q)})²,   a ≥ 0,   Σ_q c_{σ(p,q)}² ≤ σ² for every p,   ρ² = Σ b²,
  then with X = Σ a (Wiener norm) and X, ρ, σ ≥ 0, Xρσ ≠ 0:
      T ≤ X ρ σ,   h T ≤ h (1·X) ρ σ                                             (transfer_bound)
  — the hypothesis hT of CNSerrin.cn_serrin with c = 1. The domination T² ≤ (Σ a S)² is the triangle inequality
  for the Fourier triad sum (|û_p·k_q||û_q·w_r| ≤ |û_p||k_q||û_q||w_r|, TriadBound), left as the per-truncation input.
-/
import ns.TriadLinf
import ns.LocalContAgmon

namespace TransferBound
open DetChain NSChain LibRing LibCS LibGron LibOF SerrinAgmon LocalContAgmon TriadLinf

variable {R : Type} (K : CRing R) {I : Type}

theorem le_of_sq_signed (P : Pos K) (F : OF K P) (T q : R) (hq : P.nn q) (hq0 : q ≠ K.zero)
    (h : le K P (K.mul T T) (K.mul q q)) : le K P T q := by
  cases F.total T with
  | inl hT => exact le_of_sq K P F T q hT hq hq0 h
  | inr hT =>
    unfold le
    rw [show sub K q T = K.add q (K.neg T) by rfl]
    exact P.nn_add _ _ hq hT

theorem transfer_bound (P : Pos K) (F : OF K P) (a b c : I → R) (σf : I → I → I) (l : List I)
    (T h X ρ σ : R) (hh : P.nn h) (ha : ∀ i, P.nn (a i))
    (hX : X = lsum K a l) (hρ : K.mul ρ ρ = lsum K (fun q => K.mul (b q) (b q)) l)
    (hC : ∀ p, le K P (lsum K (fun q => K.mul (c (σf p q)) (c (σf p q))) l) (K.mul σ σ))
    (hXn : P.nn X) (hρn : P.nn ρ) (hσn : P.nn σ) (h0 : K.mul (K.mul X ρ) σ ≠ K.zero)
    (hdom : le K P (K.mul T T)
      (K.mul (lsum K (fun p => K.mul (a p) (lsum K (fun q => K.mul (b q) (c (σf p q))) l)) l)
             (lsum K (fun p => K.mul (a p) (lsum K (fun q => K.mul (b q) (c (σf p q))) l)) l))) :
    le K P (K.mul h T) (K.mul h (K.mul (K.mul (K.mul K.one X) ρ) σ)) := by
  have st := le_of_Le K P _ _
    (stretch K (toCone K P) a b c σf (K.mul σ σ) l ha (fun p => Le_of_le K P _ _ (hC p)))
  have t := le_trans K P hdom st
  have e : K.mul (SumCS.sq K (lsum K a l)) (K.mul (lsum K (fun q => SumCS.sq K (b q)) l) (K.mul σ σ))
      = K.mul (K.mul (K.mul X ρ) σ) (K.mul (K.mul X ρ) σ) := by
    rw [hX] at *
    have : lsum K (fun q => SumCS.sq K (b q)) l = K.mul ρ ρ := by rw [hρ]; rfl
    rw [this]; unfold SumCS.sq; lib_ring
  rw [e] at t
  have r := le_of_sq_signed K P F T _ (P.nn_mul _ _ (P.nn_mul _ _ hXn hρn) hσn) h0 t
  have m := le_mul_left K P hh r
  rw [show K.mul (K.mul (K.mul K.one X) ρ) σ = K.mul (K.mul X ρ) σ by lib_ring]
  exact m

end TransferBound

#print axioms TransferBound.le_of_sq_signed
#print axioms TransferBound.transfer_bound
