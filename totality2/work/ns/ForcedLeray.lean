/-
  ns/ForcedLeray.lean — T37 cycle 120: the energy inequality with forcing, one Crank–Nicolson step.

  Lean 4 core plus the shared lib/OField (young), lib/Gronwall (le), NSChain (lsum), lib/RingTac.
  Modes i ∈ l, a′_i − a_i = h(−ν k_i s_i + N_i + f_i), s = a′ + a, Σ s N = 0 (energy-neutral nonlinearity),
  k_i = 1 + κ_i with κ_i ≥ 0 (lattice: |k|² ≥ 1), h, ν ≥ 0, ν ≠ 0:
    step_identity   E′ + hν Σ k s² = E + h Σ s f
    forced_step     2E′ + hν Σ k s² ≤ 2E + (h/ν) Σ f²           (Young with ε = ν)
-/
import lib.OField
import NSChain

namespace ForcedLeray
open DetChain NSChain LibRing LibCS LibGron LibOF

variable {R : Type} (K : CRing R) {I : Type}

theorem step_identity (a a' k Nn f : I → R) (h nu : R) (l : List I)
    (step : ∀ i, sub K (a' i) (a i) = K.mul h (K.add (K.add (K.neg (K.mul nu (K.mul (k i) (K.add (a' i) (a i))))) (Nn i)) (f i)))
    (neutral : lsum K (fun i => K.mul (K.add (a' i) (a i)) (Nn i)) l = K.zero) :
    K.add (lsum K (fun i => K.mul (a' i) (a' i)) l)
        (K.mul (K.mul h nu) (lsum K (fun i => K.mul (k i) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))) l))
      = K.add (lsum K (fun i => K.mul (a i) (a i)) l)
          (K.mul h (lsum K (fun i => K.mul (K.add (a' i) (a i)) (f i)) l)) := by
  -- per mode: a′² + hν k s² = a² + h s N + h s f
  have pm : ∀ i, K.add (K.mul (a' i) (a' i)) (K.mul (K.mul h nu) (K.mul (k i) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))))
      = K.add (K.add (K.mul (a i) (a i)) (K.mul h (K.mul (K.add (a' i) (a i)) (f i))))
          (K.mul h (K.mul (K.add (a' i) (a i)) (Nn i))) := by
    intro i
    have e : K.mul (a' i) (a' i) = K.add (K.mul (a i) (a i)) (K.mul (sub K (a' i) (a i)) (K.add (a' i) (a i))) := by lib_ring
    rw [e, step i]; lib_ring
  have sum_pm := lsum_ext K _ _ pm l
  rw [lsum_add, lsum_add, lsum_add, lsum_mul_left, lsum_mul_left, lsum_mul_left, neutral] at sum_pm
  rw [show K.add (lsum K (fun i => K.mul (a i) (a i)) l) (K.mul h (lsum K (fun i => K.mul (K.add (a' i) (a i)) (f i)) l))
      = K.add (K.add (lsum K (fun i => K.mul (a i) (a i)) l) (K.mul h (lsum K (fun i => K.mul (K.add (a' i) (a i)) (f i)) l)))
          (K.mul h K.zero) by lib_ring]
  exact sum_pm

theorem lsum_le' (P : Pos K) (u v : I → R) (h : ∀ i, le K P (u i) (v i)) :
    ∀ l : List I, le K P (lsum K u l) (lsum K v l)
  | [] => le_refl K P _
  | i :: l => le_add2 K P (h i) (lsum_le' P u v h l)

/-- **Forced step**: 2E′ + hνΣks² ≤ 2E + (h/ν)Σf². -/
theorem forced_step (P : Pos K) (F : OF K P) (a a' κ Nn f : I → R) (h nu : R) (l : List I)
    (hh : P.nn h) (hnu : P.nn nu) (hnu0 : nu ≠ K.zero) (hκ : ∀ i, P.nn (κ i))
    (step : ∀ i, sub K (a' i) (a i) = K.mul h (K.add (K.add (K.neg (K.mul nu (K.mul (K.add K.one (κ i)) (K.add (a' i) (a i))))) (Nn i)) (f i)))
    (neutral : lsum K (fun i => K.mul (K.add (a' i) (a i)) (Nn i)) l = K.zero) :
    le K P (K.add (K.add (lsum K (fun i => K.mul (a' i) (a' i)) l) (lsum K (fun i => K.mul (a' i) (a' i)) l))
              (K.mul (K.mul h nu) (lsum K (fun i => K.mul (K.add K.one (κ i)) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))) l)))
      (K.add (K.add (lsum K (fun i => K.mul (a i) (a i)) l) (lsum K (fun i => K.mul (a i) (a i)) l))
             (K.mul (K.mul h (F.inv nu)) (lsum K (fun i => K.mul (f i) (f i)) l))) := by
  have id := step_identity K a a' (fun i => K.add K.one (κ i)) Nn f h nu l step neutral
  -- Young per mode: 2 s f ≤ ν (1+κ) s² + f²/ν
  have y : ∀ i, le K P (K.mul (castZ K 2) (K.mul (K.add (a' i) (a i)) (f i)))
      (K.add (K.mul nu (K.mul (K.add K.one (κ i)) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))))
             (K.mul (K.mul (f i) (f i)) (F.inv nu))) := by
    intro i
    refine le_trans K P (young K P F nu (K.add (a' i) (a i)) (f i) hnu hnu0) (le_add K P _ ?_)
    unfold le
    rw [show sub K (K.mul nu (K.mul (K.add K.one (κ i)) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))))
        (K.mul nu (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i))))
        = K.mul nu (K.mul (κ i) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))) by lib_ring]
    exact P.nn_mul _ _ hnu (P.nn_mul _ _ (hκ i) (P.nn_sq _))
  have ys := le_mul_left K P hh (lsum_le' K P _ _ y l)
  unfold le at ys ⊢
  revert ys id
  rw [show lsum K (fun i => K.mul (castZ K 2) (K.mul (K.add (a' i) (a i)) (f i))) l
      = K.mul (castZ K 2) (lsum K (fun i => K.mul (K.add (a' i) (a i)) (f i)) l) from lsum_mul_left K _ _ l,
    show lsum K (fun i => K.add (K.mul nu (K.mul (K.add K.one (κ i)) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))))
        (K.mul (K.mul (f i) (f i)) (F.inv nu))) l
      = K.add (K.mul nu (lsum K (fun i => K.mul (K.add K.one (κ i)) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))) l))
          (K.mul (F.inv nu) (lsum K (fun i => K.mul (f i) (f i)) l)) by
      rw [lsum_add, lsum_mul_left]
      rw [lsum_ext K _ (fun i => K.mul (F.inv nu) (K.mul (f i) (f i))) (fun i => K.mul_comm _ _) l, lsum_mul_left]]
  generalize lsum K (fun i => K.mul (a' i) (a' i)) l = E'
  generalize lsum K (fun i => K.mul (a i) (a i)) l = E
  generalize lsum K (fun i => K.mul (K.add K.one (κ i)) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))) l = D
  generalize lsum K (fun i => K.mul (K.add (a' i) (a i)) (f i)) l = SF
  generalize lsum K (fun i => K.mul (f i) (f i)) l = FF
  intro id ys
  have e : sub K (K.add (K.add E E) (K.mul (K.mul h (F.inv nu)) FF)) (K.add (K.add E' E') (K.mul (K.mul h nu) D))
      = K.add (sub K (K.mul h (K.add (K.mul nu D) (K.mul (F.inv nu) FF))) (K.mul h (K.mul (castZ K 2) SF)))
          (K.add (sub K (K.add E (K.mul h SF)) (K.add E' (K.mul (K.mul h nu) D)))
                 (sub K (K.add E (K.mul h SF)) (K.add E' (K.mul (K.mul h nu) D)))) := by
    lib_ring
  rw [e, ← id]
  rw [show sub K (K.add E' (K.mul (K.mul h nu) D)) (K.add E' (K.mul (K.mul h nu) D)) = K.zero by lib_ring]
  rw [show K.add (sub K (K.mul h (K.add (K.mul nu D) (K.mul (F.inv nu) FF))) (K.mul h (K.mul (castZ K 2) SF))) (K.add K.zero K.zero)
      = sub K (K.mul h (K.add (K.mul nu D) (K.mul (F.inv nu) FF))) (K.mul h (K.mul (castZ K 2) SF)) by lib_ring]
  exact ys

end ForcedLeray

#print axioms ForcedLeray.step_identity
#print axioms ForcedLeray.lsum_le'
#print axioms ForcedLeray.forced_step
