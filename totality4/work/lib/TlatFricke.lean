/-
  lib/TlatFricke.lean — T46 shared library: the Fricke involution W_N = [[0, −1], [N, 0]] on lattice functions.
  W_N normalises Gamma_0(N): for γ = [[a, b], [N k, d]], W_N γ = γ' W_N with γ' = [[d, −k], [−N b, a]] ∈ Gamma_0(N).
    fricke_move, fricke_g0   the matrix identity and γ' ∈ Gamma_0(N)
    fricke_G0                f Gamma_0(N)-invariant ⇒ f(W_N ·) Gamma_0(N)-invariant
    fricke_sq, fricke_twice  W_N² = −N I, so f(W_N W_N ω) = f(−N ω)
    fricke_inv               f(s ω) = c f(ω) for s = −N ⇒ applying W_N twice multiplies by c
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatBd

namespace LibTlatFricke
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibHeckeLattice LibGamma0 LibHeckePPs LibCastZ

/-- The Fricke matrix W_N. -/
def W (N : Int) : M2 Int := ⟨Z.zero, Z.neg Z.one, N, Z.zero⟩

theorem fricke_move (N a b k d : Int) :
    mmul Z (W N) ⟨a, b, Z.mul N k, d⟩ = mmul Z ⟨d, Z.neg k, Z.neg (Z.mul N b), a⟩ (W N) := by
  apply m2_ext
  · show Z.add (Z.mul Z.zero a) (Z.mul (Z.neg Z.one) (Z.mul N k)) = Z.add (Z.mul d Z.zero) (Z.mul (Z.neg k) N); lib_ring
  · show Z.add (Z.mul Z.zero b) (Z.mul (Z.neg Z.one) d) = Z.add (Z.mul d (Z.neg Z.one)) (Z.mul (Z.neg k) Z.zero); lib_ring
  · show Z.add (Z.mul N a) (Z.mul Z.zero (Z.mul N k)) = Z.add (Z.mul (Z.neg (Z.mul N b)) Z.zero) (Z.mul a N); lib_ring
  · show Z.add (Z.mul N b) (Z.mul Z.zero d) = Z.add (Z.mul (Z.neg (Z.mul N b)) (Z.neg Z.one)) (Z.mul a Z.zero); lib_ring

theorem fricke_g0 (N a b k d : Int) (h : G0 Z N (⟨a, b, Z.mul N k, d⟩ : M2 Int)) :
    G0 Z N (⟨d, Z.neg k, Z.neg (Z.mul N b), a⟩ : M2 Int) := by
  refine ⟨?_, ⟨Z.neg b, by show Z.neg (Z.mul N b) = Z.mul N (Z.neg b); lib_ring⟩⟩
  have hdet : Z.add (Z.mul a d) (Z.neg (Z.mul b (Z.mul N k))) = Z.one := h.1
  show Z.add (Z.mul d a) (Z.neg (Z.mul (Z.neg k) (Z.neg (Z.mul N b)))) = Z.one
  rw [← hdet]; lib_ring

theorem fricke_sq (N : Int) : mmul Z (W N) (W N) = ⟨Z.neg N, Z.zero, Z.zero, Z.neg N⟩ := by
  apply m2_ext
  · show Z.add (Z.mul Z.zero Z.zero) (Z.mul (Z.neg Z.one) N) = Z.neg N; lib_ring
  · show Z.add (Z.mul Z.zero (Z.neg Z.one)) (Z.mul (Z.neg Z.one) Z.zero) = Z.zero; lib_ring
  · show Z.add (Z.mul N Z.zero) (Z.mul Z.zero N) = Z.zero; lib_ring
  · show Z.add (Z.mul N (Z.neg Z.one)) (Z.mul Z.zero Z.zero) = Z.neg N; lib_ring

section
variable {V : Type} (K : CRing V)

/-- **The Fricke involution preserves Gamma_0(N)-invariance.** -/
theorem fricke_G0 (N : Int) (f : V × V → V) (hf : ∀ γ, G0 Z N γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z N γ) (ω : V × V) : f (actC K (W N) (actC K γ ω)) = f (actC K (W N) ω) := by
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨k, hk⟩ := hγ.2
  have hk' : c = Z.mul N k := hk
  subst hk'
  rw [← actC_mul, fricke_move, actC_mul]
  exact hf _ (fricke_g0 N a b k d hγ) _

theorem act_negscalar (N : Int) (ω : V × V) :
    actC K (⟨Z.neg N, Z.zero, Z.zero, Z.neg N⟩ : M2 Int) ω = scl K (castZ K (Z.neg N)) ω := by
  refine Prod.ext ?_ ?_
  · show K.add (K.mul (castZ K (Z.neg N)) ω.1) (K.mul (castZ K 0) ω.2) = K.mul (castZ K (Z.neg N)) ω.1
    rw [castZ_zero']; lib_ring
  · show K.add (K.mul (castZ K 0) ω.1) (K.mul (castZ K (Z.neg N)) ω.2) = K.mul (castZ K (Z.neg N)) ω.2
    rw [castZ_zero']; lib_ring

theorem fricke_twice (N : Int) (f : V × V → V) (ω : V × V) :
    f (actC K (W N) (actC K (W N) ω)) = f (scl K (castZ K (Z.neg N)) ω) := by
  rw [← actC_mul, fricke_sq, act_negscalar]

/-- **W_N is an involution up to the weight factor** f(−N ω) = c f(ω). -/
theorem fricke_inv (N : Int) (f : V × V → V) (c : V) (hc : ∀ ω, f (scl K (castZ K (Z.neg N)) ω) = K.mul c (f ω))
    (ω : V × V) : f (actC K (W N) (actC K (W N) ω)) = K.mul c (f ω) := by
  rw [fricke_twice K N f ω, hc]
end

end LibTlatFricke

#print axioms LibTlatFricke.fricke_move
#print axioms LibTlatFricke.fricke_g0
#print axioms LibTlatFricke.fricke_sq
#print axioms LibTlatFricke.fricke_G0
#print axioms LibTlatFricke.act_negscalar
#print axioms LibTlatFricke.fricke_twice
#print axioms LibTlatFricke.fricke_inv
