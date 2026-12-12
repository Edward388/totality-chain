/-
  lib/TlatNeben.lean — T46 shared library: nebentypus for lattice functions. On Gamma_1(N)-invariant f the diamond
  operators multiply, W_N turns ⟨d⟩ into ⟨a⟩ = ⟨d⁻¹⟩, the parity of a nebentypus is forced by the weight, and
  U_p (p | N), B_d and W_N keep (or invert) a diamond eigenvalue.
    cong_trans, diamond_mul    γ1, γ2, γ3 ∈ Gamma_0(N), d1 d2 ≡ d3 ⇒ f(γ1 (γ2 ω)) = f(γ3 ω)
    fricke_diamond             f(W_N (γ ω)) = f(γ'' (W_N ω)) for γ'' ∈ Gamma_0(N) with γ''_11 ≡ γ_00
    neben_parity               f(−ω) = s f(ω), f(γ ω) = c f(ω) for d ≡ −1 ⇒ s f = c f
    up_neben                   f(γ ω) = c f(ω) ⇒ (U_p f)(γ ω) = c (U_p f)(ω)        (p | N)
    bd_neben                   the same for B_d at level N d
    fricke_neben               f(γ'' ω) = c f(ω) with γ''_11 ≡ γ_00 ⇒ (f ∘ W_N)(γ ω) = c (f ∘ W_N)(ω)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatDiamond

namespace LibTlatNeben
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0
  LibHeckeAct LibTlatUp LibTlatBd LibTlatFricke LibTlatDiamond LibHeckePPs LibTlatUp2

theorem cong_trans (N x y z : Int) (h1 : cong Z N x y) (h2 : cong Z N y z) : cong Z N x z := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨Z.add k l, by rw [hk, hl]; lib_ring⟩

section
variable {V : Type} (K : CRing V)

/-- **Diamond operators multiply.** -/
theorem diamond_mul (N : Int) (f : V × V → V) (hf : ∀ γ, G1 Z N γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ1 γ2 γ3 : M2 Int) (h1 : G0 Z N γ1) (h2 : G0 Z N γ2) (h3 : G0 Z N γ3)
    (hd : cong Z N (Z.mul γ1.m11 γ2.m11) γ3.m11) (ω : V × V) :
    f (actC K γ1 (actC K γ2 ω)) = f (actC K γ3 ω) := by
  rw [← actC_mul]
  exact diamond_wd K N f hf _ _ (g0_mul Z N h1 h2) h3 (cong_trans N _ _ _ (g0_d_mul Z N γ2 h1) hd) ω

/-- **W_N ⟨d⟩ = ⟨a⟩ W_N** (a d ≡ 1 mod N). -/
theorem fricke_diamond (N : Int) (f : V × V → V) (hf : ∀ γ, G1 Z N γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z N γ) (γ'' : M2 Int) (hγ'' : G0 Z N γ'') (ha : cong Z N γ.m00 γ''.m11) (ω : V × V) :
    f (actC K (W N) (actC K γ ω)) = f (actC K γ'' (actC K (W N) ω)) := by
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨k, hk⟩ := hγ.2
  have hk' : c = Z.mul N k := hk
  subst hk'
  rw [← actC_mul, fricke_move, actC_mul]
  exact diamond_wd K N f hf _ _ (fricke_g0 N a b k d hγ) hγ'' ha _

/-- **The parity of the nebentypus is the parity of the weight.** -/
theorem neben_parity (N : Int) (f : V × V → V) (s c : V) (hs : ∀ ω, f (scl K (K.neg K.one) ω) = K.mul s (f ω))
    (hc : ∀ γ, G0 Z N γ → cong Z N γ.m11 (Z.neg Z.one) → ∀ ω, f (actC K γ ω) = K.mul c (f ω)) (ω : V × V) :
    K.mul s (f ω) = K.mul c (f ω) := by
  rw [← hs, ← act_negI, hc _ (g0_negI Z N) ⟨Z.zero, by show Z.neg Z.one = _; lib_ring⟩]

/-- **U_p keeps a diamond eigenvalue** (p | N). -/
theorem up_neben (Nl q : Nat) (hpN : (q + 2) ∣ Nl) (f : V × V → V)
    (hf : ∀ γ, G1 Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z (Nl : Int) γ) (c : V) (hc : ∀ ω, f (actC K γ ω) = K.mul c (f ω)) (ω : V × V) :
    Up K q f (actC K γ ω) = K.mul c (Up K q f ω) := by
  rw [up_diamond K Nl q hpN f hf γ hγ ω, up_eq, up_eq, uq_ext K _ _ _ hc]
  unfold Uq
  exact (mul_sum (toSemi K) c _ (rng (q + 2))).symm

/-- **B_d keeps a diamond eigenvalue**, read at level N d. -/
theorem bd_neben (Nl d : Nat) (f : V × V → V) (hf : ∀ γ, G1 Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (a b c' e : Int) (hdet : Z.add (Z.mul a e) (Z.neg (Z.mul b (Z.mul (d : Int) c'))) = Z.one)
    (hc' : dv Z (Nl : Int) c') (γ'' : M2 Int) (hγ'' : G0 Z (Nl : Int) γ'') (he : cong Z (Nl : Int) e γ''.m11)
    (c : V) (hc : ∀ ω, f (actC K γ'' ω) = K.mul c (f ω)) (ω : V × V) :
    Bd K d f (actC K ⟨a, b, Z.mul (d : Int) c', e⟩ ω) = K.mul c (Bd K d f ω) := by
  rw [bd_diamond K Nl d f hf a b c' e hdet hc' γ'' hγ'' he ω]
  exact hc _

/-- **W_N inverts a diamond eigenvalue.** -/
theorem fricke_neben (N : Int) (f : V × V → V) (hf : ∀ γ, G1 Z N γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z N γ) (γ'' : M2 Int) (hγ'' : G0 Z N γ'') (ha : cong Z N γ.m00 γ''.m11)
    (c : V) (hc : ∀ ω, f (actC K γ'' ω) = K.mul c (f ω)) (ω : V × V) :
    f (actC K (W N) (actC K γ ω)) = K.mul c (f (actC K (W N) ω)) := by
  rw [fricke_diamond K N f hf γ hγ γ'' hγ'' ha ω]
  exact hc _
end

end LibTlatNeben

#print axioms LibTlatNeben.cong_trans
#print axioms LibTlatNeben.diamond_mul
#print axioms LibTlatNeben.fricke_diamond
#print axioms LibTlatNeben.neben_parity
#print axioms LibTlatNeben.up_neben
#print axioms LibTlatNeben.bd_neben
#print axioms LibTlatNeben.fricke_neben
