/-
  lib/TlatOldNew4.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatOldNew3: a p-new element x g + y B_p g of the oldform span has x F_g = y F_g = 0 when (p + 1)² c − a²
  can be cancelled, and the trace of U_p on the span.
    classical_newp_comb_zero, classical_tr_up_comb
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldNew3
import lib.TlatClassical

namespace LibTlatOldNew4
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatUp LibTlatAL LibTlatTrace2 LibTlatNewTn2 LibTlatOldMat LibTlatOldNew3 LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_newp_comb_zero (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x' y' z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hD : ∀ s t : V, K.mul (K.add (K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) c)
      (K.neg (K.mul a a))) s = K.mul (K.add (K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) c)
      (K.neg (K.mul a a))) t → s = t)
    (hN : NewP K q N u x' y' z w (comb K q x y g)) (s : V) :
    K.mul x (Fz K g s) = K.zero ∧ K.mul y (Fz K g s) = K.zero :=
  newp_comb_zero K q hP N u v x' y' z w h1 hd g hg c a x y hc hT hD hN (s, K.one)

theorem classical_tr_up_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (s : V) :
    Fz K (Tr2 K q (Z.mul N u) (Up K q (comb K q x y g))) s
      = K.mul (K.add (K.mul (castZ K ((q + 3 : Nat) : Int))
          (K.add (K.mul a x) (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) y))) (K.neg (K.mul a x))) (Fz K g s) :=
  tr_up_comb K q hP N u v h1 g hg c a x y hc hT (s, K.one)
end

end LibTlatOldNew4

#print axioms LibTlatOldNew4.classical_newp_comb_zero
#print axioms LibTlatOldNew4.classical_tr_up_comb
