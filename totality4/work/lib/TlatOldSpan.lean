/-
  lib/TlatOldSpan.lean — T46 shared library: the p-oldform span of a T_p-eigenfunction g as a predicate
  OldSpan g f := ∃ x y, f = x g + y B_p g (pointwise), its closure properties, and OldSpan ∩ NewP = 0.
    old_add, old_smul      closed under sums and scalars
    old_up                 closed under U_p           (lib/TlatOldMat.up_comb)
    old_wp                 closed under W_p           (lib/TlatOldMat.wp_comb)
    old_tn                 closed under T_n, (n + 1, p) = 1, T_n g = λ g   (lib/TlatOldMat.tn_comb)
    tr_wp_comb             Tr (comb x y ∘ W_p) = (a x + (p+1) c y) g
    old_newp_zero          OldSpan f, NewP f, (p+1)² c − a² cancellable ⇒ f = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldNew3
import lib.TlatNewWp

namespace LibTlatOldSpan
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatUp LibTlatAL LibTlatTrace2 LibTlatNewSp LibTlatNewTn2 LibTlatOldMat LibTlatOldNew3 LibTlatNewWp LibTlatTrTn
  LibTlatLin

section
variable {V : Type} (K : CRing V)

/-- f lies in the span of g and B_p g. -/
def OldSpan (q : Nat) (g f : V × V → V) : Prop := ∃ x y : V, ∀ ω, f ω = comb K q x y g ω

theorem old_add (q : Nat) (g f1 f2 : V × V → V) (h1 : OldSpan K q g f1) (h2 : OldSpan K q g f2) :
    OldSpan K q g (fun w => K.add (f1 w) (f2 w)) := by
  obtain ⟨x1, y1, e1⟩ := h1
  obtain ⟨x2, y2, e2⟩ := h2
  exact ⟨K.add x1 x2, K.add y1 y2, fun ω => by show K.add (f1 ω) (f2 ω) = _; rw [e1, e2]; unfold comb; lib_ring⟩

theorem old_smul (q : Nat) (g f : V × V → V) (s : V) (h : OldSpan K q g f) :
    OldSpan K q g (fun w => K.mul s (f w)) := by
  obtain ⟨x, y, e⟩ := h
  exact ⟨K.mul s x, K.mul s y, fun ω => by show K.mul s (f ω) = _; rw [e]; unfold comb; lib_ring⟩

theorem old_up (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (f : V × V → V) (h : OldSpan K q g f) :
    OldSpan K q g (Up K q f) := by
  obtain ⟨x, y, e⟩ := h
  exact ⟨K.add (K.mul a x) (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) y), K.neg x, fun ω => by
    rw [up_ext K q f (comb K q x y g) e ω, up_comb K q hP N g hg c a x y hc hT ω]; unfold comb; lib_ring⟩

theorem old_wp (q : Nat) (N x' y' z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω)) (f : V × V → V)
    (h : OldSpan K q g f) : OldSpan K q g (fun ω => f (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω)) := by
  obtain ⟨x, y, e⟩ := h
  exact ⟨K.mul c y, x, fun ω => by show f (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω) = _; rw [e, wp_comb K q N x' y' z w hd g hg c x y hc ω]; rfl⟩

theorem old_tn (q n : Nat) (hcp : LibCRTList.cop (q + 2) (n + 1)) (N : Int) (l : V) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (hl : ∀ ω, Tlat K n g ω = K.mul l (g ω))
    (f : V × V → V) (h : OldSpan K q g f) : OldSpan K q g (Tlat K n f) := by
  obtain ⟨x, y, e⟩ := h
  exact ⟨K.mul l x, K.mul l y, fun ω => by
    rw [tlat_ext K n f (comb K q x y g) e ω, tn_comb K q n hcp N x y l g hg hl ω]; unfold comb; lib_ring⟩

theorem tr_wp_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x' y' z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (ω : V × V) :
    Tr2 K q (Z.mul N u) (fun ω' => comb K q x y g (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω')) ω
      = K.mul (K.add (K.mul a x) (K.mul (castZ K ((q + 3 : Nat) : Int)) (K.mul c y))) (g ω) := by
  rw [tr_ext K q _ _ (comb K q (K.mul c y) x g) (fun w' => wp_comb K q N x' y' z w hd g hg c x y hc w'),
    tr_comb K q hP N u v h1 g hg a _ _ hT ω]
  lib_ring

/-- **OldSpan ∩ NewP = 0** when (p+1)² c − a² can be cancelled. -/
theorem old_newp_zero (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x' y' z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hD : ∀ s t : V, K.mul (K.add (K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) c)
      (K.neg (K.mul a a))) s = K.mul (K.add (K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) c)
      (K.neg (K.mul a a))) t → s = t)
    (f : V × V → V) (hO : OldSpan K q g f) (hN : NewP K q N u x' y' z w f) (ω : V × V) : f ω = K.zero := by
  obtain ⟨x, y, e⟩ := hO
  have hN' := newp_ext K q N u x' y' z w f (comb K q x y g) e hN
  have z1 := fun ω' => newp_comb_zero K q hP N u v x' y' z w h1 hd g hg c a x y hc hT hD hN' ω'
  rw [e]; unfold comb
  rw [(z1 ω).1, show K.mul y (Bd K (q + 2) g ω) = K.zero from (z1 _).2]
  lib_ring
end

end LibTlatOldSpan

#print axioms LibTlatOldSpan.old_add
#print axioms LibTlatOldSpan.old_smul
#print axioms LibTlatOldSpan.old_up
#print axioms LibTlatOldSpan.old_wp
#print axioms LibTlatOldSpan.old_tn
#print axioms LibTlatOldSpan.tr_wp_comb
#print axioms LibTlatOldSpan.old_newp_zero
