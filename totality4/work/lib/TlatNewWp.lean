/-
  lib/TlatNewWp.lean — T46 shared library: the p-new lattice functions (lib/TlatNewTn2.NewP) are closed under the
  p-part Atkin–Lehner matrix W_p and under U_p (c cancellable).
    newp_ext     NewP respects pointwise equality
    newp_smul    NewP is closed under scalars
    newp_wp      NewP f ⇒ NewP (f ∘ W_p)        (W_p W_p acts as p: lib/TlatAL.al_twice)
    newp_up      NewP f ⇒ NewP (U_p f)          (U_p f = − f ∘ W_p: lib/TlatNewUp.up_new)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatNewTn2
import lib.TlatNewUp

namespace LibTlatNewWp
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibGamma0 LibHeckeLattice LibCastZ LibHeckePPs LibTlatTrace2
  LibTlatUp LibTlatAL LibTlatTrWp2 LibTlatNewSp LibTlatNewTn2 LibTlatNewUp

section
variable {V : Type} (K : CRing V)

theorem newp_ext (q : Nat) (N u x y z w : Int) (f g : V × V → V) (h : ∀ w', f w' = g w')
    (hN : NewP K q N u x y z w f) : NewP K q N u x y z w g :=
  ⟨fun ω => (tr_ext K q _ g f (fun w' => (h w').symm) ω).trans (hN.1 ω),
   fun ω => (tr_ext K q _ _ _ (fun _ => (h _).symm) ω).trans (hN.2 ω)⟩

theorem newp_smul (q : Nat) (N u x y z w : Int) (a : V) (f : V × V → V) (hN : NewP K q N u x y z w f) :
    NewP K q N u x y z w (fun w' => K.mul a (f w')) :=
  ⟨trfree_smul K q _ a f hN.1, trfree_smul K q _ a _ hN.2⟩

/-- **NewP is closed under W_p.** -/
theorem newp_wp (q : Nat) (N u x y z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hN : NewP K q N u x y z w f) :
    NewP K q N u x y z w (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w')) := by
  have hf' : ∀ γ, G0 Z (Z.mul ((q + 2 : Nat) : Int) N) γ → ∀ ω, f (actC K γ ω) = f ω := fun γ hγ ω =>
    hf γ (g0_comm _ _ γ hγ) ω
  refine ⟨hN.2, fun ω => ?_⟩
  refine (tr_ext K q _ _ (fun w' => K.mul c (f w')) (fun w' => by
    show f (actC K (WQ _ N x y z w) (actC K (WQ _ N x y z w) w')) = _
    rw [al_twice K _ N x y z w hd f hf', hc]) ω).trans ?_
  exact trfree_smul K q _ c f hN.1 ω

/-- **NewP is closed under U_p** (c cancellable). -/
theorem newp_up (q : Nat) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hcan : ∀ a b : V, K.mul c a = K.mul c b → a = b)
    (hN : NewP K q N u x y z w f) : NewP K q N u x y z w (Up K q f) := by
  have hW := newp_wp K q N u x y z w hd f hf c hc hN
  refine newp_ext K q N u x y z w _ _ (fun w' => ?_) (newp_smul K q N u x y z w (K.neg K.one) _ hW)
  rw [up_new K q N u v x y z w h1 hd f hf c hc hcan hN.2 w']
  lib_ring
end

end LibTlatNewWp

#print axioms LibTlatNewWp.newp_ext
#print axioms LibTlatNewWp.newp_smul
#print axioms LibTlatNewWp.newp_wp
#print axioms LibTlatNewWp.newp_up
