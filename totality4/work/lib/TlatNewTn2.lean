/-
  lib/TlatNewTn2.lean — T46 shared library: the p-new lattice functions (trace-free, and trace-free after the p-part
  Atkin–Lehner matrix W_p) are closed under T_n for n + 1 coprime to N p, when the scaling factor c can be cancelled.
    NewP           f and f ∘ W_p are trace-free
    tr_ext         the trace respects pointwise equality
    newp_tn        NewP f ⇒ NewP (T_n f)        (lib/TlatNewTn.trfree_tn for f and f ∘ W_p, lib/TlatALTn.tn_al)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatNewTn

namespace LibTlatNewTn2
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibGamma0 LibHeckeLattice LibCastZ LibHeckePPs LibTlatTrace2
  LibTlatAL LibTlatTrWp2 LibTlatALTn LibTlatNewSp LibTlatNewTn LibTlatHomog LibCRTList

section
variable {V : Type} (K : CRing V)

/-- p-new: trace-free and trace-free after W_p. -/
def NewP (q : Nat) (N u x y z w : Int) (f : V × V → V) : Prop :=
  TrFree K q (Z.mul N u) f ∧ TrFree K q (Z.mul N u) (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w'))

theorem tr_ext (q : Nat) (c : Int) (f g : V × V → V) (h : ∀ w, f w = g w) (ω : V × V) : Tr2 K q c f ω = Tr2 K q c g ω :=
  sum_ext (toSemi K) _ _ (fun _ => h _) _

/-- **p-new functions are closed under T_n.** -/
theorem newp_tn (q n Nl : Nat) (u v x y z w u' v' : Int)
    (h1 : Z.add (Z.mul (Nl : Int) u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y (Nl : Int)) z) = Z.one)
    (hc : cop (n + 1) (Nl * (q + 2))) (hcp : cop (n + 1) (q + 2))
    (huv : Z.add (Z.mul u' ((n + 1 : Nat) : Int)) (Z.mul v' (Z.mul ((q + 2 : Nat) : Int) (Nl : Int))) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (Z.mul (Nl : Int) ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hcf : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hcan : ∀ a b : V, K.mul c a = K.mul c b → a = b)
    (hN : NewP K q (Nl : Int) u x y z w f) : NewP K q (Nl : Int) u x y z w (Tlat K n f) := by
  have hf' : ∀ γ, G0 Z (Z.mul ((q + 2 : Nat) : Int) (Nl : Int)) γ → ∀ ω, f (actC K γ ω) = f ω := fun γ hγ ω =>
    hf γ (g0_comm _ _ γ hγ) ω
  have hW : ∀ γ, G0 Z (Z.mul (Nl : Int) ((q + 2 : Nat) : Int)) γ → ∀ ω,
      f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) (actC K γ ω))
        = f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) ω) :=
    fun γ hγ ω => al_G0 K _ _ x y z w hd f hf' γ (g0_comm _ _ γ hγ) ω
  have hWc : ∀ ω, f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) (scl K (castZ K ((q + 2 : Nat) : Int)) ω))
      = K.mul c (f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) ω)) := fun ω => by rw [actC_scl, hcf]
  refine ⟨trfree_tn K q n Nl u v x y z w u' v' h1 hd hc hcp huv f hf c hcf hcan hN.1, fun ω => ?_⟩
  refine (tr_ext K q _ _ (Tlat K n (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) w')))
    (fun w' => (tn_al K n (q + 2) (Nat.zero_lt_succ _) (Nl : Int) x y z w u' v' hd huv f hf' w').symm) ω).trans ?_
  exact trfree_tn K q n Nl u v x y z w u' v' h1 hd hc hcp huv _ hW c hWc hcan hN.2 ω
end

end LibTlatNewTn2

#print axioms LibTlatNewTn2.tr_ext
#print axioms LibTlatNewTn2.newp_tn
