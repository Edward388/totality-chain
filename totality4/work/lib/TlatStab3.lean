/-
  lib/TlatStab3.lean — T46 shared library: traces of the p-stabilisation g_α = α g − B_p g (lib/TlatStab) and its
  W_p image, and the fact that g_α is not p-new unless p α = β and α² = c (α + β = a, α β = p c).
    wp_stab_comb     g_α ∘ W_p = −c g + α B_p g
    tr_wp_stab       Tr (g_α ∘ W_p) = (a α − (p+1) c) g
    tr_stab_ab       Tr g_α = (p α − β) g  and  Tr (g_α ∘ W_p) = (α² − c) g
    newp_stab        g cancellable, NewP g_α ⇒ p α − β = 0 and α² − c = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldSpan
import lib.TlatHeckePoly

namespace LibTlatStab3
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatUp LibTlatAL LibTlatTrace2 LibTlatNewSp LibTlatNewTn2 LibTlatStab LibTlatOldMat LibTlatHeckePoly

section
variable {V : Type} (K : CRing V)

theorem wp_stab_comb (q : Nat) (N x' y' z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c α : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω)) (ω : V × V) :
    stab K q α g (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω) = comb K q (K.neg c) α g ω := by
  rw [wp_stab K q N x' y' z w hd g hg c α hc ω]; unfold comb; lib_ring

theorem tr_wp_stab (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x' y' z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (ω : V × V) :
    Tr2 K q (Z.mul N u) (fun ω' => stab K q α g (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω')) ω
      = K.mul (K.add (K.mul a α) (K.neg (K.mul (castZ K ((q + 3 : Nat) : Int)) c))) (g ω) := by
  rw [tr_ext K q _ _ (comb K q (K.neg c) α g) (fun w' => wp_stab_comb K q N x' y' z w hd g hg c α hc w'),
    tr_comb K q hP N u v h1 g hg a _ _ hT ω]
  lib_ring

theorem tr_stab_ab (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x' y' z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c α β : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul (K.add α β) (g ω))
    (hb : K.mul (castZ K ((q + 2 : Nat) : Int)) c = K.mul α β) (ω : V × V) :
    Tr2 K q (Z.mul N u) (stab K q α g) ω
        = K.mul (K.add (K.mul (castZ K ((q + 2 : Nat) : Int)) α) (K.neg β)) (g ω)
      ∧ Tr2 K q (Z.mul N u) (fun ω' => stab K q α g (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω')) ω
        = K.mul (K.add (K.mul α α) (K.neg c)) (g ω) := by
  refine ⟨?_, ?_⟩
  · rw [tr_stab K q hP N u v h1 g hg _ α hT ω, castZ_succ]; lib_ring
  · rw [tr_wp_stab K q hP N u v x' y' z w h1 hd g hg c _ α hc hT ω, castZ_succ,
      show K.mul (K.add (K.mul (K.add α β) α) (K.neg (K.mul (K.add (castZ K ((q + 1 + 1 : Nat) : Int)) K.one) c))) (g ω)
        = K.add (K.mul (K.add (K.mul α α) (K.neg c)) (g ω))
          (K.mul (K.add (K.mul α β) (K.neg (K.mul (castZ K ((q + 1 + 1 : Nat) : Int)) c))) (g ω)) by lib_ring]
    rw [show castZ K ((q + 1 + 1 : Nat) : Int) = castZ K ((q + 2 : Nat) : Int) from rfl, hb]; lib_ring

/-- **A p-stabilisation is p-new only if p α = β and α² = c.** -/
theorem newp_stab (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x' y' z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c α β : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul (K.add α β) (g ω))
    (hb : K.mul (castZ K ((q + 2 : Nat) : Int)) c = K.mul α β)
    (hcan : ∀ e : V, (∀ ω, K.mul e (g ω) = K.zero) → e = K.zero)
    (hN : NewP K q N u x' y' z w (stab K q α g)) :
    K.add (K.mul (castZ K ((q + 2 : Nat) : Int)) α) (K.neg β) = K.zero ∧ K.add (K.mul α α) (K.neg c) = K.zero :=
  ⟨hcan _ (fun ω => (tr_stab_ab K q hP N u v x' y' z w h1 hd g hg c α β hc hT hb ω).1.symm.trans (hN.1 ω)),
   hcan _ (fun ω => (tr_stab_ab K q hP N u v x' y' z w h1 hd g hg c α β hc hT hb ω).2.symm.trans (hN.2 ω))⟩
end

end LibTlatStab3

#print axioms LibTlatStab3.wp_stab_comb
#print axioms LibTlatStab3.tr_wp_stab
#print axioms LibTlatStab3.tr_stab_ab
#print axioms LibTlatStab3.newp_stab
