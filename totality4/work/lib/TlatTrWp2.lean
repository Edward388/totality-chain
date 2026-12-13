/-
  lib/TlatTrWp2.lean — T46 shared library: the trace of f ∘ W_p (W_p the p-part Atkin–Lehner matrix of level N p,
  lib/TlatAL) is f ∘ W_p plus U_p f. For f Gamma_0(N p)-invariant with f(p ω) = c f(ω) (N u − p v = 1,
  p x w − y N z = 1):
    g0_comm        Gamma_0(N p) written N p or p N is the same group
    up_wpwp        U_p (f ∘ W_p ∘ W_p) = c U_p f          (W_p W_p = p γ, lib/TlatAL.al_twice)
    tr_wp          c Tr (f ∘ W_p) = c (f ∘ W_p) + c U_p f (lib/TlatTrWp.up_wp_tr applied to f ∘ W_p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrWp
import lib.TlatHomog

namespace LibTlatTrWp2
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibCastZ LibHeckeAct
  LibHeckePPs LibTlatTrace2 LibTlatUp LibTlatAL LibTlatTrWp LibTlatHomog

theorem g0_comm (N P : Int) (γ : M2 Int) (h : G0 Z (Z.mul N P) γ) : G0 Z (Z.mul P N) γ := by
  obtain ⟨k, hk⟩ := h.2
  exact ⟨h.1, ⟨k, by rw [hk]; lib_ring⟩⟩

section
variable {V : Type} (K : CRing V)

/-- **U_p after W_p twice**: U_p (f ∘ W_p ∘ W_p) = c U_p f. -/
theorem up_wpwp (q : Nat) (N x y z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω)) (ω : V × V) :
    Up K q (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w'))) ω
      = K.mul c (Up K q f ω) := by
  have hf' : ∀ γ, G0 Z (Z.mul ((q + 2 : Nat) : Int) N) γ → ∀ ω, f (actC K γ ω) = f ω := fun γ hγ ω =>
    hf γ (g0_comm _ _ γ hγ) ω
  unfold Up
  rw [sum_ext (toSemi K) _ (fun b => K.mul c (f (actC K (U 1 b (q + 2)) ω))) (fun b => by
    show f (actC K (WQ _ N x y z w) (actC K (WQ _ N x y z w) (actC K (U 1 b (q + 2)) ω))) = _
    rw [al_twice K _ N x y z w hd f hf', hc])]
  exact (mul_sum (toSemi K) c _ (rng (q + 2))).symm

/-- **Trace of f ∘ W_p**: c Tr (f ∘ W_p) = c (f ∘ W_p) + c U_p f. -/
theorem tr_wp (q : Nat) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω)) (ω : V × V) :
    K.mul c (Tr2 K q (Z.mul N u) (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w')) ω)
      = K.add (K.mul c (f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω))) (K.mul c (Up K q f ω)) := by
  have hf' : ∀ γ, G0 Z (Z.mul ((q + 2 : Nat) : Int) N) γ → ∀ ω, f (actC K γ ω) = f ω := fun γ hγ ω =>
    hf γ (g0_comm _ _ γ hγ) ω
  have hg : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω,
      f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) (actC K γ ω)) = f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω) :=
    fun γ hγ ω => al_G0 K _ N x y z w hd f hf' γ (g0_comm _ _ γ hγ) ω
  have hcg : ∀ ω, f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) (scl K (castZ K ((q + 2 : Nat) : Int)) ω))
      = K.mul c (f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω)) := fun ω => by
    rw [actC_scl, hc]
  rw [← up_wp_tr K q N u v x y z w h1 hd _ hg c hcg ω, up_wpwp K q N x y z w hd f hf c hc ω]
  show _ = K.add (K.mul c _) (K.mul c _)
  lib_ring
end

end LibTlatTrWp2

#print axioms LibTlatTrWp2.g0_comm
#print axioms LibTlatTrWp2.up_wpwp
#print axioms LibTlatTrWp2.tr_wp
