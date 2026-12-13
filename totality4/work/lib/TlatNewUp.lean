/-
  lib/TlatNewUp.lean — T46 shared library: U_p on p-new lattice functions (trace-free, and trace-free after W_p;
  lib/TlatNewSp). For f Gamma_0(N p)-invariant with f(p ω) = c f(ω) and c cancellable:
    up_new      Tr (f ∘ W_p) = 0  ⇒  U_p f = − f ∘ W_p      (lib/TlatTrWp2.tr_wp; classically a_p = −p^{k/2−1} ε_p)
    up_up_new   moreover Tr f = 0 ⇒ U_p (U_p f) = c f      (lib/TlatTrWp.up_wp_tr; classically a_p² = p^{k−2})
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrWp2
import lib.TlatNewSp

namespace LibTlatNewUp
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibGamma0 LibHeckeLattice LibCastZ LibHeckePPs LibTlatTrace2
  LibTlatUp LibTlatAL LibTlatTrWp LibTlatTrWp2 LibTlatNewSp LibHeckeAct

section
variable {V : Type} (K : CRing V)

/-- **U_p on a form that is trace-free after W_p**: U_p f = − f ∘ W_p. -/
theorem up_new (q : Nat) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hcan : ∀ a b : V, K.mul c a = K.mul c b → a = b)
    (hW : TrFree K q (Z.mul N u) (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w'))) (ω : V × V) :
    Up K q f ω = K.neg (f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω)) := by
  have e := tr_wp K q N u v x y z w h1 hd f hf c hc ω
  rw [hW ω] at e
  apply hcan
  rw [show K.mul c (K.neg (f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω)))
      = K.add (K.mul c K.zero) (K.neg (K.mul c (f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω)))) by lib_ring, e]
  lib_ring

/-- **U_p squared on a p-new form**: U_p (U_p f) = c f. -/
theorem up_up_new (q : Nat) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hcan : ∀ a b : V, K.mul c a = K.mul c b → a = b)
    (hT : TrFree K q (Z.mul N u) f)
    (hW : TrFree K q (Z.mul N u) (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w'))) (ω : V × V) :
    Up K q (Up K q f) ω = K.mul c (f ω) := by
  have e := up_wp_tr K q N u v x y z w h1 hd f hf c hc ω
  rw [hT ω] at e
  have e1 : Up K q (Up K q f) ω = K.neg (Up K q (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w')) ω) := by
    show sum (toSemi K) (fun b => Up K q f (actC K (U 1 b (q + 2)) ω)) (rng (q + 2))
      = K.neg (sum (toSemi K) (fun b => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) (actC K (U 1 b (q + 2)) ω))) (rng (q + 2)))
    rw [sum_ext (toSemi K) _ (fun b => K.neg (f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) (actC K (U 1 b (q + 2)) ω))))
      (fun b => up_new K q N u v x y z w h1 hd f hf c hc hcan hW _)]
    exact sum_neg K _ _
  rw [e1, show Up K q (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w')) ω
      = K.add (K.add (Up K q (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w')) ω) (K.mul c (f ω)))
          (K.neg (K.mul c (f ω))) by lib_ring, e]
  lib_ring
end

end LibTlatNewUp

#print axioms LibTlatNewUp.up_new
#print axioms LibTlatNewUp.up_up_new
