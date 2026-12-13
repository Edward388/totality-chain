/-
  lib/TlatNewEig2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of the
  W_p and U_p eigenvalue relations on p-new lattice functions (lib/TlatNewEig).
    classical_wp_eig_sq    f ∘ W_p = ε f  ⇒  ε² F_f(z) = c F_f(z)
    classical_up_of_wp     F_{U_p f}(z) = −ε F_f(z)
    classical_up_eig_sq    U_p f = λ f on p-new f  ⇒  λ² F_f(z) = c F_f(z)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatNewEig
import lib.TlatClassical

namespace LibTlatNewEig2
open DetChain LibRing LibHamSplit LibSL2Z LibGamma0 LibHeckeLattice LibCastZ LibHeckePPs LibTlatTrace2
  LibTlatUp LibTlatAL LibTlatNewSp LibTlatNewTn2 LibTlatNewEig LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_wp_eig_sq (q : Nat) (N x y z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c ε : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (he : ∀ ω, f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω) = K.mul ε (f ω)) (s : V) :
    K.mul (K.mul ε ε) (Fz K f s) = K.mul c (Fz K f s) :=
  wp_eig_sq K q N x y z w hd f hf c ε hc he (s, K.one)

theorem classical_up_of_wp (q : Nat) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c ε : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hcan : ∀ a b : V, K.mul c a = K.mul c b → a = b)
    (hW : TrFree K q (Z.mul N u) (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w')))
    (he : ∀ ω, f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω) = K.mul ε (f ω)) (s : V) :
    Fz K (Up K q f) s = K.neg (K.mul ε (Fz K f s)) :=
  up_of_wp K q N u v x y z w h1 hd f hf c ε hc hcan hW he (s, K.one)

theorem classical_up_eig_sq (q : Nat) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c l : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hcan : ∀ a b : V, K.mul c a = K.mul c b → a = b)
    (hN : NewP K q N u x y z w f) (hl : ∀ ω, Up K q f ω = K.mul l (f ω)) (s : V) :
    K.mul (K.mul l l) (Fz K f s) = K.mul c (Fz K f s) :=
  up_eig_sq K q N u v x y z w h1 hd f hf c l hc hcan hN hl (s, K.one)
end

end LibTlatNewEig2

#print axioms LibTlatNewEig2.classical_wp_eig_sq
#print axioms LibTlatNewEig2.classical_up_of_wp
#print axioms LibTlatNewEig2.classical_up_eig_sq
