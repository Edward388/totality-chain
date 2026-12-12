/-
  lib/TlatDiamond.lean — T46 shared library: diamond operators on Gamma_1(N)-invariant lattice functions.
  For γ ∈ Gamma_0(N) the function f(γ ·) depends only on the lower right entry of γ mod N (diamond operator ⟨d⟩),
  Gamma_1(N) is normal in Gamma_0(N), and the diamond operators commute with U_p (p | N) and B_d.
    adj_mul_one, mul_id         adj(P) P = I for det P = 1, P I = P
    diamond_wd                  γ, γ' ∈ Gamma_0(N), d ≡ d' mod N ⇒ f(γ ω) = f(γ' ω)
    g1_normal, diamond_G1       γ Gamma_1(N) γ⁻¹ ⊆ Gamma_1(N); f(γ ·) is again Gamma_1(N)-invariant
    odd_vanish                  f Gamma_0(N)-invariant and f(−ω) = −f(ω) ⇒ f + f = 0
    up_diamond                  p | N: U_p (f ∘ γ) = (U_p f) ∘ γ for γ ∈ Gamma_0(N)
    bd_diamond                  B_d f ∘ γ = B_d (f ∘ γ'') for γ ∈ Gamma_0(N d), γ'' ∈ Gamma_0(N) with the same d mod N
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatLevel

namespace LibTlatDiamond
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSum LibSemi LibRelSum LibHeckeLattice LibGamma0
  LibHeckeAct LibTlatUp LibTlatBd LibHeckePPs LibCastZ

theorem adj_mul_one (P : M2 Int) (h : det2 Z P = Z.one) : mmul Z (adj2 Z P) P = id2 Z := by
  obtain ⟨a, b, c, d⟩ := P
  have h' : Z.add (Z.mul a d) (Z.neg (Z.mul b c)) = Z.one := h
  apply m2_ext
  · show Z.add (Z.mul d a) (Z.mul (Z.neg b) c) = Z.one; rw [← h']; lib_ring
  · show Z.add (Z.mul d b) (Z.mul (Z.neg b) d) = Z.zero; lib_ring
  · show Z.add (Z.mul (Z.neg c) a) (Z.mul a c) = Z.zero; lib_ring
  · show Z.add (Z.mul (Z.neg c) b) (Z.mul a d) = Z.one; rw [← h']; lib_ring

theorem mul_id (P : M2 Int) : mmul Z P (id2 Z) = P := by
  obtain ⟨a, b, c, d⟩ := P
  apply m2_ext
  · show Z.add (Z.mul a Z.one) (Z.mul b Z.zero) = a; lib_ring
  · show Z.add (Z.mul a Z.zero) (Z.mul b Z.one) = b; lib_ring
  · show Z.add (Z.mul c Z.one) (Z.mul d Z.zero) = c; lib_ring
  · show Z.add (Z.mul c Z.zero) (Z.mul d Z.one) = d; lib_ring

/-- γ adj(γ') lies in Gamma_1(N) when γ, γ' ∈ Gamma_0(N) have the same d mod N. -/
theorem quot_g1 (N : Int) (γ γ' : M2 Int) (hγ : G0 Z N γ) (hγ' : G0 Z N γ') (hd : cong Z N γ.m11 γ'.m11) :
    G1 Z N (mmul Z γ (adj2 Z γ')) := by
  refine ⟨g0_mul Z N hγ (g0_adj Z N hγ'), ?_⟩
  obtain ⟨u, hu⟩ := g0_ad Z N hγ'
  obtain ⟨k, hk⟩ := hγ.2
  obtain ⟨j, hj⟩ := hd
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨a', b', c', d'⟩ := γ'
  have hk' : c = Z.mul N k := hk
  have hj' : d = Z.add d' (Z.mul N j) := hj
  have hu' : Z.mul a' d' = Z.add Z.one (Z.mul N u) := hu
  refine ⟨Z.add (Z.add u (Z.mul j a')) (Z.neg (Z.mul k b')), ?_⟩
  show Z.add (Z.mul c (Z.neg b')) (Z.mul d a') = Z.add Z.one (Z.mul N (Z.add (Z.add u (Z.mul j a')) (Z.neg (Z.mul k b'))))
  rw [hk', hj']
  calc _ = Z.add (Z.add (Z.mul a' d') (Z.mul N (Z.mul j a'))) (Z.neg (Z.mul N (Z.mul k b'))) := by lib_ring
    _ = _ := by rw [hu']; lib_ring

theorem g1_normal (N : Int) (γ δ : M2 Int) (hγ : G0 Z N γ) (hδ : G1 Z N δ) :
    G1 Z N (mmul Z (mmul Z γ δ) (adj2 Z γ)) := by
  refine ⟨g0_mul Z N (g0_mul Z N hγ hδ.1) (g0_adj Z N hγ), ?_⟩
  have hdet := hγ.1
  obtain ⟨k, hk⟩ := hγ.2
  obtain ⟨l, hl⟩ := hδ.1.2
  obtain ⟨m, hm⟩ := hδ.2
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨x, y, z, w⟩ := δ
  have hk' : c = Z.mul N k := hk
  have hl' : z = Z.mul N l := hl
  have hm' : w = Z.add Z.one (Z.mul N m) := hm
  have hdet' : Z.add (Z.mul a d) (Z.neg (Z.mul b c)) = Z.one := hdet
  refine ⟨Z.add (Z.add (Z.add (Z.neg (Z.mul (Z.mul b k) x)) (Z.neg (Z.mul (Z.mul b d) l))) (Z.add (Z.mul (Z.mul a k) y) m))
    (Z.add (Z.mul k b) (Z.mul (Z.mul N k) (Z.mul b m))), ?_⟩
  show Z.add (Z.mul (Z.add (Z.mul c x) (Z.mul d z)) (Z.neg b)) (Z.mul (Z.add (Z.mul c y) (Z.mul d w)) a) = _
  have had : Z.mul a d = Z.add Z.one (Z.mul N (Z.mul k b)) := by
    rw [show Z.mul a d = Z.add (Z.add (Z.mul a d) (Z.neg (Z.mul b c))) (Z.mul b c) by lib_ring, hdet', hk']; lib_ring
  rw [hm', hl', hk']
  calc _ = Z.add (Z.add (Z.add (Z.neg (Z.mul N (Z.mul (Z.mul b k) x))) (Z.neg (Z.mul N (Z.mul (Z.mul b d) l))))
        (Z.mul N (Z.mul (Z.mul a k) y))) (Z.mul (Z.mul a d) (Z.add Z.one (Z.mul N m))) := by lib_ring
    _ = _ := by rw [had]; lib_ring

section
variable {V : Type} (K : CRing V)

/-- **Diamond operators are well defined:** on Gamma_1(N)-invariant f, f(γ ·) depends only on d mod N. -/
theorem diamond_wd (N : Int) (f : V × V → V) (hf : ∀ γ, G1 Z N γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ γ' : M2 Int) (hγ : G0 Z N γ) (hγ' : G0 Z N γ') (hd : cong Z N γ.m11 γ'.m11) (ω : V × V) :
    f (actC K γ ω) = f (actC K γ' ω) := by
  have e : γ = mmul Z (mmul Z γ (adj2 Z γ')) γ' := by
    rw [mmul_assoc, adj_mul_one γ' hγ'.1, mul_id]
  rw [e, actC_mul]
  exact hf _ (quot_g1 N γ γ' hγ hγ' hd) _

/-- **f(γ ·) is again Gamma_1(N)-invariant** (Gamma_1(N) is normal in Gamma_0(N)). -/
theorem diamond_G1 (N : Int) (f : V × V → V) (hf : ∀ γ, G1 Z N γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z N γ) (δ : M2 Int) (hδ : G1 Z N δ) (ω : V × V) :
    f (actC K γ (actC K δ ω)) = f (actC K γ ω) := by
  have e : mmul Z γ δ = mmul Z (mmul Z (mmul Z γ δ) (adj2 Z γ)) γ := by
    rw [mmul_assoc, adj_mul_one γ hγ.1, mul_id]
  rw [← actC_mul, e, actC_mul]
  exact hf _ (g1_normal N γ δ hγ hδ) _

theorem act_negI (ω : V × V) : actC K (negI Z) ω = scl K (K.neg K.one) ω := by
  have c1 : castZ K (Z.neg Z.one) = K.neg K.one := by
    show castZ K (-1) = _; rw [castZ_neg, castZ_one']
  refine Prod.ext ?_ ?_
  · show K.add (K.mul (castZ K (Z.neg Z.one)) ω.1) (K.mul (castZ K 0) ω.2) = K.mul (K.neg K.one) ω.1
    rw [c1, castZ_zero']; lib_ring
  · show K.add (K.mul (castZ K 0) ω.1) (K.mul (castZ K (Z.neg Z.one)) ω.2) = K.mul (K.neg K.one) ω.2
    rw [c1, castZ_zero']; lib_ring

/-- **Odd weight forces f + f = 0** on Gamma_0(N) (−I ∈ Gamma_0(N)). -/
theorem odd_vanish (N : Int) (f : V × V → V) (hf : ∀ γ, G0 Z N γ → ∀ ω, f (actC K γ ω) = f ω)
    (hodd : ∀ ω, f (scl K (K.neg K.one) ω) = K.neg (f ω)) (ω : V × V) : K.add (f ω) (f ω) = K.zero := by
  have e : f ω = K.neg (f ω) := by
    rw [← hodd, ← act_negI, hf _ (g0_negI Z N)]
  calc K.add (f ω) (f ω) = K.add (K.neg (f ω)) (f ω) := by rw [← e]
    _ = K.zero := by lib_ring

/-- **U_p commutes with diamond operators** (p | N, f Gamma_1(N)-invariant, γ ∈ Gamma_0(N)). -/
theorem up_diamond (Nl q : Nat) (hpN : (q + 2) ∣ Nl) (f : V × V → V)
    (hf : ∀ γ, G1 Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z (Nl : Int) γ) (ω : V × V) :
    Up K q f (actC K γ ω) = Up K q (fun w => f (actC K γ w)) ω := by
  obtain ⟨a, b0, c, d⟩ := γ
  obtain ⟨m, hm⟩ := hpN
  obtain ⟨k, hk⟩ := hγ.2
  have hk' : c = Z.mul (Nl : Int) k := hk
  have hc : c = Z.mul ((q + 2 : Nat) : Int) (Z.mul (m : Int) k) := by
    rw [hk', hm, Int.natCast_mul]; show Z.mul (Z.mul _ _) k = _; lib_ring
  have hdet : Z.add (Z.mul a d) (Z.neg (Z.mul b0 (Z.mul ((q + 2 : Nat) : Int) (Z.mul (m : Int) k)))) = Z.one := by
    rw [← hc]; exact hγ.1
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
  refine diamond_wd K (Nl : Int) f hf _ _ (g0_move Nl q a b0 c d _ b b' hγ ht) hγ ⟨Z.neg (Z.mul k (b' : Int)), ?_⟩ _
  show Z.add d (Z.neg (Z.mul c (b' : Int))) = Z.add d (Z.mul (Nl : Int) (Z.neg (Z.mul k (b' : Int))))
  rw [hk']; lib_ring

/-- **B_d commutes with diamond operators**: for γ = [[a, b], [d c', e]] of determinant 1 with N | c' (so
    γ ∈ Gamma_0(N d)) and any γ'' ∈ Gamma_0(N) with e ≡ γ''.m11 mod N, (B_d f)(γ ω) = B_d (f ∘ γ'')(ω). -/
theorem bd_diamond (Nl d : Nat) (f : V × V → V) (hf : ∀ γ, G1 Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (a b c' e : Int) (hdet : Z.add (Z.mul a e) (Z.neg (Z.mul b (Z.mul (d : Int) c'))) = Z.one)
    (hc : dv Z (Nl : Int) c')
    (γ'' : M2 Int) (hγ'' : G0 Z (Nl : Int) γ'') (he : cong Z (Nl : Int) e γ''.m11) (ω : V × V) :
    Bd K d f (actC K ⟨a, b, Z.mul (d : Int) c', e⟩ ω) = Bd K d (fun w => f (actC K γ'' w)) ω := by
  unfold Bd
  rw [← actC_mul, bd_move, actC_mul]
  refine diamond_wd K (Nl : Int) f hf _ _ ⟨?_, hc⟩ hγ'' he _
  show Z.add (Z.mul a e) (Z.neg (Z.mul (Z.mul (d : Int) b) c')) = Z.one
  rw [← hdet]; lib_ring
end

end LibTlatDiamond

#print axioms LibTlatDiamond.adj_mul_one
#print axioms LibTlatDiamond.mul_id
#print axioms LibTlatDiamond.quot_g1
#print axioms LibTlatDiamond.g1_normal
#print axioms LibTlatDiamond.diamond_wd
#print axioms LibTlatDiamond.diamond_G1
#print axioms LibTlatDiamond.act_negI
#print axioms LibTlatDiamond.odd_vanish
#print axioms LibTlatDiamond.up_diamond
#print axioms LibTlatDiamond.bd_diamond
