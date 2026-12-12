/-
  lib/TlatLevel.lean — T46 shared library: relations between levels for lattice functions, and the Gamma_1(N)
  versions of U_p, B_d and the Fricke involution W_N.
    fricke_bd_mat, fricke_bd   W_N diag(d,1) = W_(N d), so f(W_(N d) ω) = B_d (f ∘ W_N)(ω)
    g0_mono, g1_mono           N | M ⇒ Gamma_0(M) ⊆ Gamma_0(N), Gamma_1(M) ⊆ Gamma_1(N)
    inv_mono                   Gamma_0(N)-invariant ⇒ Gamma_0(M)-invariant for N | M
    up_G1                      p | N, f Gamma_1(N)-invariant ⇒ U_p f Gamma_1(N)-invariant
    bd_G1                      f Gamma_1(N)-invariant ⇒ B_d f Gamma_1(N d)-invariant
    fricke_G1                  f Gamma_1(N)-invariant ⇒ f(W_N ·) Gamma_1(N)-invariant
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatFricke

namespace LibTlatLevel
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSum LibSemi LibRelSum LibHeckeLattice LibGamma0 LibHeckeAct
  LibTlatUp LibTlatBd LibTlatFricke

theorem fricke_bd_mat (N : Int) (d : Nat) : mmul Z (W N) (U d 0 1) = W (Z.mul N (d : Int)) := by
  apply m2_ext
  · show Z.add (Z.mul Z.zero (d : Int)) (Z.mul (Z.neg Z.one) Z.zero) = Z.zero; lib_ring
  · show Z.add (Z.mul Z.zero Z.zero) (Z.mul (Z.neg Z.one) Z.one) = Z.neg Z.one; lib_ring
  · show Z.add (Z.mul N (d : Int)) (Z.mul Z.zero Z.zero) = Z.mul N (d : Int); lib_ring
  · show Z.add (Z.mul N Z.zero) (Z.mul Z.zero Z.one) = Z.zero; lib_ring

theorem g0_mono (N M : Int) (hNM : ∃ t, M = Z.mul N t) (γ : M2 Int) (h : G0 Z M γ) : G0 Z N γ := by
  obtain ⟨t, ht⟩ := hNM
  obtain ⟨k, hk⟩ := h.2
  exact ⟨h.1, ⟨Z.mul t k, by rw [hk, ht]; lib_ring⟩⟩

theorem g1_mono (N M : Int) (hNM : ∃ t, M = Z.mul N t) (γ : M2 Int) (h : G1 Z M γ) : G1 Z N γ := by
  refine ⟨g0_mono N M hNM γ h.1, ?_⟩
  obtain ⟨t, ht⟩ := hNM
  obtain ⟨j, hj⟩ := h.2
  exact ⟨Z.mul t j, by rw [hj, ht]; lib_ring⟩

section
variable {V : Type} (K : CRing V)

/-- **W_(N d) = W_N after B_d.** -/
theorem fricke_bd (N : Int) (d : Nat) (f : V × V → V) (ω : V × V) :
    f (actC K (W (Z.mul N (d : Int))) ω) = Bd K d (fun w => f (actC K (W N) w)) ω := by
  show _ = f (actC K (W N) (actC K (U d 0 1) ω))
  rw [← actC_mul, fricke_bd_mat]

theorem inv_mono (N M : Int) (hNM : ∃ t, M = Z.mul N t) (f : V × V → V)
    (hf : ∀ γ, G0 Z N γ → ∀ ω, f (actC K γ ω) = f ω) (γ : M2 Int) (hγ : G0 Z M γ) (ω : V × V) :
    f (actC K γ ω) = f ω :=
  hf γ (g0_mono N M hNM γ hγ) ω

/-- **U_p preserves Gamma_1(N)-invariance when p | N.** -/
theorem up_G1 (Nl q : Nat) (hpN : (q + 2) ∣ Nl) (f : V × V → V)
    (hf : ∀ γ, G1 Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G1 Z (Nl : Int) γ) (ω : V × V) : Up K q f (actC K γ ω) = Up K q f ω := by
  obtain ⟨a, b0, c, d⟩ := γ
  obtain ⟨m, hm⟩ := hpN
  obtain ⟨k, hk⟩ := hγ.1.2
  obtain ⟨j, hj⟩ := hγ.2
  have hk' : c = Z.mul (Nl : Int) k := hk
  have hj' : d = Z.add Z.one (Z.mul (Nl : Int) j) := hj
  have hc : c = Z.mul ((q + 2 : Nat) : Int) (Z.mul (m : Int) k) := by
    rw [hk', hm, Int.natCast_mul]; show Z.mul (Z.mul _ _) k = _; lib_ring
  have hdet : Z.add (Z.mul a d) (Z.neg (Z.mul b0 (Z.mul ((q + 2 : Nat) : Int) (Z.mul (m : Int) k)))) = Z.one := by
    rw [← hc]; exact hγ.1.1
  unfold Up
  rw [sum_ext (toSemi K) _ (fun b => f (actC K (mmul Z (U 1 b (q + 2)) ⟨a, b0, c, d⟩) ω)) (fun b => by rw [actC_mul])]
  refine rel_sum (toSemi K) (rU q a b0 d) (rng (q + 2)) (rng (q + 2)) _ _
    (fun b _ => count_b q a b0 (Z.mul (m : Int) k) d (toSemi K) hdet b)
    (fun b' _ => count_b' q a b0 (Z.mul (m : Int) k) d (toSemi K) hdet b') (fun b b' hr => ?_)
  obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hr
  have ht : Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul (Z.add a (Z.mul (b : Int) c)) (b' : Int)))
      = Z.mul ((q + 2 : Nat) : Int) (Z.add s (Z.neg (Z.mul (Z.mul (b : Int) (Z.mul (m : Int) k)) (b' : Int)))) := by
    calc _ = Z.add (Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul a (b' : Int))))
          (Z.neg (Z.mul (Z.mul (b : Int) c) (b' : Int))) := by lib_ring
      _ = _ := by rw [show Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul a (b' : Int))) = Z.mul ((q + 2 : Nat) : Int) s from hs, hc]; lib_ring
  rw [up_move q a b0 c d _ b b' ht, actC_mul]
  refine hf _ ⟨g0_move Nl q a b0 c d _ b b' hγ.1 ht, ⟨Z.add j (Z.neg (Z.mul k (b' : Int))), ?_⟩⟩ _
  show Z.add d (Z.neg (Z.mul c (b' : Int))) = Z.add Z.one (Z.mul (Nl : Int) (Z.add j (Z.neg (Z.mul k (b' : Int)))))
  rw [hj', hk']; lib_ring

/-- **B_d maps Gamma_1(N)-invariant functions to Gamma_1(N d)-invariant ones.** -/
theorem bd_G1 (Nl d : Nat) (f : V × V → V) (hf : ∀ γ, G1 Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G1 Z ((Nl * d : Nat) : Int) γ) (ω : V × V) : Bd K d f (actC K γ ω) = Bd K d f ω := by
  obtain ⟨a, b, c, e⟩ := γ
  obtain ⟨k, hk⟩ := hγ.1.2
  obtain ⟨j, hj⟩ := hγ.2
  have hc : c = Z.mul (d : Int) (Z.mul (Nl : Int) k) := by
    rw [show c = Z.mul ((Nl * d : Nat) : Int) k from hk, Int.natCast_mul]; show Z.mul (Z.mul _ _) k = _; lib_ring
  have hdet : Z.add (Z.mul a e) (Z.neg (Z.mul b c)) = Z.one := hγ.1.1
  unfold Bd
  rw [← actC_mul, hc, bd_move, actC_mul]
  refine hf _ ⟨⟨?_, ⟨k, rfl⟩⟩, ⟨Z.mul (d : Int) j, ?_⟩⟩ _
  · show Z.add (Z.mul a e) (Z.neg (Z.mul (Z.mul (d : Int) b) (Z.mul (Nl : Int) k))) = Z.one
    rw [← hdet, hc]; lib_ring
  · show e = Z.add Z.one (Z.mul (Nl : Int) (Z.mul (d : Int) j))
    rw [show e = Z.add Z.one (Z.mul ((Nl * d : Nat) : Int) j) from hj, Int.natCast_mul]
    show Z.add Z.one (Z.mul (Z.mul (Nl : Int) (d : Int)) j) = _; lib_ring

/-- **The Fricke involution preserves Gamma_1(N)-invariance.** -/
theorem fricke_G1 (N : Int) (f : V × V → V) (hf : ∀ γ, G1 Z N γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G1 Z N γ) (ω : V × V) : f (actC K (W N) (actC K γ ω)) = f (actC K (W N) ω) := by
  have ha := g1_a Z N hγ
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨k, hk⟩ := hγ.1.2
  have hk' : c = Z.mul N k := hk
  subst hk'
  rw [← actC_mul, fricke_move, actC_mul]
  exact hf _ ⟨fricke_g0 N a b k d hγ.1, ha⟩ _
end

end LibTlatLevel

#print axioms LibTlatLevel.fricke_bd_mat
#print axioms LibTlatLevel.g0_mono
#print axioms LibTlatLevel.g1_mono
#print axioms LibTlatLevel.fricke_bd
#print axioms LibTlatLevel.inv_mono
#print axioms LibTlatLevel.up_G1
#print axioms LibTlatLevel.bd_G1
#print axioms LibTlatLevel.fricke_G1
