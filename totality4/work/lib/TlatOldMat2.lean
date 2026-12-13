/-
  lib/TlatOldMat2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of the
  operator matrices on the p-oldform span ⟨g, B_p g⟩ (lib/TlatOldMat).
    classical_up_comb, classical_wp_comb, classical_tr_comb, classical_tn_comb
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldMat
import lib.TlatClassical

namespace LibTlatOldMat2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatUp LibTlatAL LibTlatTrace2 LibTlatOldMat LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_up_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (s : V) :
    Fz K (Up K q (comb K q x y g)) s
      = K.add (K.mul (K.add (K.mul a x) (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) y)) (Fz K g s))
          (K.neg (K.mul x (Fz K (Bd K (q + 2) g) s))) :=
  up_comb K q hP N g hg c a x y hc hT (s, K.one)

theorem classical_wp_comb (q : Nat) (N x' y' z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω)) (s : V) :
    Fz K (fun ω => comb K q x y g (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω)) s
      = K.add (K.mul (K.mul c y) (Fz K g s)) (K.mul x (Fz K (Bd K (q + 2) g) s)) :=
  wp_comb K q N x' y' z w hd g hg c x y hc (s, K.one)

theorem classical_tr_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (a x y : V)
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (s : V) :
    Fz K (Tr2 K q (Z.mul N u) (comb K q x y g)) s
      = K.mul (K.add (K.mul (castZ K ((q + 3 : Nat) : Int)) x) (K.mul a y)) (Fz K g s) :=
  tr_comb K q hP N u v h1 g hg a x y hT (s, K.one)

theorem classical_tn_comb (q n : Nat) (hc : LibCRTList.cop (q + 2) (n + 1)) (N : Int) (x y l : V) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (hl : ∀ ω, Tlat K n g ω = K.mul l (g ω)) (s : V) :
    Fz K (Tlat K n (comb K q x y g)) s = K.mul l (Fz K (comb K q x y g) s) :=
  tn_comb K q n hc N x y l g hg hl (s, K.one)
end

end LibTlatOldMat2

#print axioms LibTlatOldMat2.classical_up_comb
#print axioms LibTlatOldMat2.classical_wp_comb
#print axioms LibTlatOldMat2.classical_tr_comb
#print axioms LibTlatOldMat2.classical_tn_comb
