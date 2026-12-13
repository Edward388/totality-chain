/-
  lib/TlatNewEig.lean — T46 shared library: eigenvalues of W_p and U_p on p-new lattice functions
  (lib/TlatNewUp, lib/TlatAL). For f Gamma_0(N p)-invariant with f(p ω) = c f(ω), c cancellable:
    wp_eig_sq     f ∘ W_p = ε f  ⇒  ε² f = c f                (W_p W_p acts as p)
    up_of_wp      f ∘ W_p = ε f and f ∘ W_p trace-free  ⇒  U_p f = −ε f
    up_eig_sq     f p-new, U_p f = λ f  ⇒  λ² f = c f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatNewUp
import lib.TlatNewTn2

namespace LibTlatNewEig
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibGamma0 LibHeckeLattice LibCastZ LibHeckePPs LibTlatTrace2
  LibTlatUp LibTlatAL LibTlatTrWp2 LibTlatNewSp LibTlatNewUp LibTlatNewTn2 LibHeckeAct

section
variable {V : Type} (K : CRing V)

/-- **W_p eigenvalue squared**: f ∘ W_p = ε f ⇒ ε² f = c f. -/
theorem wp_eig_sq (q : Nat) (N x y z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c ε : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (he : ∀ ω, f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω) = K.mul ε (f ω)) (ω : V × V) :
    K.mul (K.mul ε ε) (f ω) = K.mul c (f ω) := by
  have hf' : ∀ γ, G0 Z (Z.mul ((q + 2 : Nat) : Int) N) γ → ∀ ω, f (actC K γ ω) = f ω := fun γ hγ ω =>
    hf γ (g0_comm _ _ γ hγ) ω
  have e := al_twice K _ N x y z w hd f hf' ω
  rw [he, he, hc] at e
  rw [← e]; lib_ring

/-- **U_p from the W_p eigenvalue**: U_p f = −ε f. -/
theorem up_of_wp (q : Nat) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c ε : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hcan : ∀ a b : V, K.mul c a = K.mul c b → a = b)
    (hW : TrFree K q (Z.mul N u) (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w')))
    (he : ∀ ω, f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω) = K.mul ε (f ω)) (ω : V × V) :
    Up K q f ω = K.neg (K.mul ε (f ω)) := by
  rw [up_new K q N u v x y z w h1 hd f hf c hc hcan hW ω, he]

/-- **U_p eigenvalue squared**: on a p-new f with U_p f = λ f, λ² f = c f. -/
theorem up_eig_sq (q : Nat) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c l : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hcan : ∀ a b : V, K.mul c a = K.mul c b → a = b)
    (hN : NewP K q N u x y z w f) (hl : ∀ ω, Up K q f ω = K.mul l (f ω)) (ω : V × V) :
    K.mul (K.mul l l) (f ω) = K.mul c (f ω) := by
  have e := up_up_new K q N u v x y z w h1 hd f hf c hc hcan hN.1 hN.2 ω
  have e2 : Up K q (Up K q f) ω = K.mul l (Up K q f ω) := by
    show sum (toSemi K) (fun b => Up K q f (actC K (U 1 b (q + 2)) ω)) (rng (q + 2))
      = K.mul l (sum (toSemi K) (fun b => f (actC K (U 1 b (q + 2)) ω)) (rng (q + 2)))
    rw [sum_ext (toSemi K) _ (fun b => K.mul l (f (actC K (U 1 b (q + 2)) ω))) (fun b => hl _)]
    exact (mul_sum (toSemi K) l _ _).symm
  rw [e2, hl] at e
  rw [← e]; lib_ring
end

end LibTlatNewEig

#print axioms LibTlatNewEig.wp_eig_sq
#print axioms LibTlatNewEig.up_of_wp
#print axioms LibTlatNewEig.up_eig_sq
