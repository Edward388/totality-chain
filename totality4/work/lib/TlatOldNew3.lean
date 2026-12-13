/-
  lib/TlatOldNew3.lean — T46 shared library: the p-oldform span ⟨g, B_p g⟩ (lib/TlatOldMat.comb) of a
  T_p-eigenfunction g meets the p-new functions only in 0 when (p + 1)² c − a² can be cancelled.
    wp_wp_comb      comb x y ∘ W_p ∘ W_p = c comb x y
    newp_comb       NewP (comb x y) ⇒ ((p+1) x + a y) g = 0 and (a x + (p+1) c y) g = 0
    newp_comb_zero  moreover (p+1)² c − a² cancellable ⇒ x g = 0 and y g = 0
    tr_up_comb      Tr (U_p (comb x y)) = ((p+1)(a x + p c y) − a x) g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldMat
import lib.TlatNewTn2

namespace LibTlatOldNew3
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatUp LibTlatAL LibTlatTrace2 LibTlatNewSp LibTlatNewTn2 LibTlatOldWp LibTlatOldMat

section
variable {V : Type} (K : CRing V)

theorem wp_wp_comb (q : Nat) (N x' y' z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω)) (ω : V × V) :
    comb K q x y g (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω))
      = K.mul c (comb K q x y g ω) := by
  rw [wp_comb K q N x' y' z w hd g hg c x y hc, g_wp K _ N x' y' z w hd g hg ω, bd_wp K q N x' y' z w hd g hg c hc ω]
  unfold comb
  show K.add (K.mul (K.mul c y) (Bd K (q + 2) g ω)) (K.mul x (K.mul c (g ω))) = _
  lib_ring

/-- **A p-new element of ⟨g, B_p g⟩**: both trace relations. -/
theorem newp_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x' y' z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hN : NewP K q N u x' y' z w (comb K q x y g)) (ω : V × V) :
    K.mul (K.add (K.mul (castZ K ((q + 3 : Nat) : Int)) x) (K.mul a y)) (g ω) = K.zero
      ∧ K.mul (K.add (K.mul a x) (K.mul (castZ K ((q + 3 : Nat) : Int)) (K.mul c y))) (g ω) = K.zero := by
  refine ⟨(tr_comb K q hP N u v h1 g hg a x y hT ω).symm.trans (hN.1 ω), ?_⟩
  have e := (tr_ext K q _ _ (comb K q (K.mul c y) x g) (fun w' => wp_comb K q N x' y' z w hd g hg c x y hc w') ω).symm.trans
    (hN.2 ω)
  rw [tr_comb K q hP N u v h1 g hg a _ _ hT ω] at e
  rw [← e]; lib_ring

/-- **Oldforms meet newforms in 0** when (p+1)² c − a² can be cancelled. -/
theorem newp_comb_zero (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x' y' z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hD : ∀ s t : V, K.mul (K.add (K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) c)
      (K.neg (K.mul a a))) s = K.mul (K.add (K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) c)
      (K.neg (K.mul a a))) t → s = t)
    (hN : NewP K q N u x' y' z w (comb K q x y g)) (ω : V × V) :
    K.mul x (g ω) = K.zero ∧ K.mul y (g ω) = K.zero := by
  obtain ⟨E1, E2⟩ := newp_comb K q hP N u v x' y' z w h1 hd g hg c a x y hc hT hN ω
  refine ⟨hD _ _ ?_, hD _ _ ?_⟩
  · rw [show K.mul (K.add (K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) c)
        (K.neg (K.mul a a))) (K.mul x (g ω))
      = K.add (K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) c)
          (K.mul (K.add (K.mul (castZ K ((q + 3 : Nat) : Int)) x) (K.mul a y)) (g ω)))
        (K.neg (K.mul a (K.mul (K.add (K.mul a x) (K.mul (castZ K ((q + 3 : Nat) : Int)) (K.mul c y))) (g ω)))) by lib_ring,
      E1, E2]
    lib_ring
  · rw [show K.mul (K.add (K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) c)
        (K.neg (K.mul a a))) (K.mul y (g ω))
      = K.add (K.mul (castZ K ((q + 3 : Nat) : Int))
          (K.mul (K.add (K.mul a x) (K.mul (castZ K ((q + 3 : Nat) : Int)) (K.mul c y))) (g ω)))
        (K.neg (K.mul a (K.mul (K.add (K.mul (castZ K ((q + 3 : Nat) : Int)) x) (K.mul a y)) (g ω)))) by lib_ring,
      E1, E2]
    lib_ring

theorem tr_up_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (ω : V × V) :
    Tr2 K q (Z.mul N u) (Up K q (comb K q x y g)) ω
      = K.mul (K.add (K.mul (castZ K ((q + 3 : Nat) : Int))
          (K.add (K.mul a x) (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) y))) (K.neg (K.mul a x))) (g ω) := by
  rw [tr_ext K q _ _ (comb K q (K.add (K.mul a x) (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) y)) (K.neg x) g)
    (fun w' => by rw [up_comb K q hP N g hg c a x y hc hT w']; unfold comb; lib_ring),
    tr_comb K q hP N u v h1 g hg a _ _ hT ω]
  lib_ring
end

end LibTlatOldNew3

#print axioms LibTlatOldNew3.wp_wp_comb
#print axioms LibTlatOldNew3.newp_comb
#print axioms LibTlatOldNew3.newp_comb_zero
#print axioms LibTlatOldNew3.tr_up_comb
