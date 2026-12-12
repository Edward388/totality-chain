/-
  ns/EnstrophyStep.lean — T37 cycle 206 (goal G1, step 1): the Crank–Nicolson enstrophy step of a 3D truncation in
  the step form of LocalCont, with midpoint quantities.

  Lean 4 core plus ns/ForcedEnstrophy (step_identity), lib/Gronwall, NSChain, lib/RingTac. Modes i ∈ l,
  a′_i − a_i = h(−ν k_i s_i + N_i), s = a′ + a, weights w_i ≥ 0 (w = |k|² gives the enstrophy). No neutrality:
    enstrophy_identity   Z′ + hν Σ w k s² = Z + h Σ w s N               (the transfer T = Σ w s N stays)
    enstrophy_step       if h T ≤ h c X ρ σ with ρ² = Σ w s², σ² = Σ w k s² (TriadLinf.stretch), then
                         Z′ ≤ Z + h (c X ρ σ − ν σ²)
  The step of LocalCont with (r, s) evaluated at the midpoint a′ + a; ρ² ≤ 2(Z + Z′) links ρ to r (next step of G1).
-/
import ns.ForcedEnstrophy

namespace EnstrophyStep
open DetChain NSChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) {I : Type}

def Zw (w a : I → R) (l : List I) : R := lsum K (fun i => K.mul (w i) (K.mul (a i) (a i))) l

theorem enstrophy_identity (w a a' k Nn : I → R) (h nu : R) (l : List I)
    (step : ∀ i, sub K (a' i) (a i) = K.mul h (K.add (K.neg (K.mul nu (K.mul (k i) (K.add (a' i) (a i))))) (Nn i))) :
    K.add (Zw K w a' l)
        (K.mul (K.mul h nu) (lsum K (fun i => K.mul (w i) (K.mul (k i) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i))))) l))
      = K.add (Zw K w a l) (K.mul h (lsum K (fun i => K.mul (w i) (K.mul (K.add (a' i) (a i)) (Nn i))) l)) := by
  -- step_identity with the transfer as forcing and zero nonlinearity
  have id := ForcedEnstrophy.step_identity K w a a' k (fun _ => K.zero) Nn h nu l
    (fun i => by rw [step i]; lib_ring)
    (by
      have e := lsum_ext K (fun i => K.mul (w i) (K.mul (K.add (a' i) (a i)) K.zero)) (fun _ => K.zero)
        (fun i => by lib_ring) l
      rw [e]
      have z : ∀ l : List I, lsum K (fun _ => K.zero) l = K.zero := by
        intro l; induction l with
        | nil => rfl
        | cons x l ih => show K.add K.zero (lsum K (fun _ => K.zero) l) = K.zero; rw [ih]; lib_ring
      exact z l)
  exact id

/-- **Enstrophy step, LocalCont form.** -/
theorem enstrophy_step (P : Pos K) (w a a' k Nn : I → R) (h nu c X ρ σ : R) (l : List I)
    (step : ∀ i, sub K (a' i) (a i) = K.mul h (K.add (K.neg (K.mul nu (K.mul (k i) (K.add (a' i) (a i))))) (Nn i)))
    (hσ : K.mul σ σ = lsum K (fun i => K.mul (w i) (K.mul (k i) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i))))) l)
    (hT : le K P (K.mul h (lsum K (fun i => K.mul (w i) (K.mul (K.add (a' i) (a i)) (Nn i))) l))
      (K.mul h (K.mul (K.mul (K.mul c X) ρ) σ))) :
    le K P (Zw K w a' l) (K.add (Zw K w a l) (K.mul h (sub K (K.mul (K.mul (K.mul c X) ρ) σ) (K.mul nu (K.mul σ σ))))) := by
  have id := enstrophy_identity K w a a' k Nn h nu l step
  rw [← hσ] at id
  unfold le at hT ⊢
  have e : sub K (K.add (Zw K w a l) (K.mul h (sub K (K.mul (K.mul (K.mul c X) ρ) σ) (K.mul nu (K.mul σ σ)))))
        (Zw K w a' l)
      = K.add (sub K (K.mul h (K.mul (K.mul (K.mul c X) ρ) σ))
          (K.mul h (lsum K (fun i => K.mul (w i) (K.mul (K.add (a' i) (a i)) (Nn i))) l)))
        (sub K (K.add (Zw K w a l) (K.mul h (lsum K (fun i => K.mul (w i) (K.mul (K.add (a' i) (a i)) (Nn i))) l)))
          (K.add (Zw K w a' l) (K.mul (K.mul h nu) (K.mul σ σ)))) := by lib_ring
  rw [e, ← id, show sub K (K.add (Zw K w a' l) (K.mul (K.mul h nu) (K.mul σ σ)))
      (K.add (Zw K w a' l) (K.mul (K.mul h nu) (K.mul σ σ))) = K.zero by lib_ring]
  rw [show K.add (sub K (K.mul h (K.mul (K.mul (K.mul c X) ρ) σ))
      (K.mul h (lsum K (fun i => K.mul (w i) (K.mul (K.add (a' i) (a i)) (Nn i))) l))) K.zero
      = sub K (K.mul h (K.mul (K.mul (K.mul c X) ρ) σ))
      (K.mul h (lsum K (fun i => K.mul (w i) (K.mul (K.add (a' i) (a i)) (Nn i))) l)) by lib_ring]
  exact hT

end EnstrophyStep

#print axioms EnstrophyStep.enstrophy_identity
#print axioms EnstrophyStep.enstrophy_step
