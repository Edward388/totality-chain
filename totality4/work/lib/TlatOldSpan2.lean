/-
  lib/TlatOldSpan2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatOldSpan: OldSpan ∩ NewP = 0 and the trace of comb x y ∘ W_p.
    classical_old_newp_zero, classical_tr_wp_comb
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldSpan
import lib.TlatClassical

namespace LibTlatOldSpan2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatUp LibTlatAL LibTlatTrace2 LibTlatNewTn2 LibTlatOldMat LibTlatOldSpan LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_old_newp_zero (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x' y' z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hD : ∀ s t : V, K.mul (K.add (K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) c)
      (K.neg (K.mul a a))) s = K.mul (K.add (K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) c)
      (K.neg (K.mul a a))) t → s = t)
    (f : V × V → V) (hO : OldSpan K q g f) (hN : NewP K q N u x' y' z w f) (s : V) : Fz K f s = K.zero :=
  old_newp_zero K q hP N u v x' y' z w h1 hd g hg c a hc hT hD f hO hN (s, K.one)

theorem classical_tr_wp_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x' y' z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (s : V) :
    Fz K (Tr2 K q (Z.mul N u) (fun ω' => comb K q x y g (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω'))) s
      = K.mul (K.add (K.mul a x) (K.mul (castZ K ((q + 3 : Nat) : Int)) (K.mul c y))) (Fz K g s) :=
  tr_wp_comb K q hP N u v x' y' z w h1 hd g hg c a x y hc hT (s, K.one)
end

end LibTlatOldSpan2

#print axioms LibTlatOldSpan2.classical_old_newp_zero
#print axioms LibTlatOldSpan2.classical_tr_wp_comb
