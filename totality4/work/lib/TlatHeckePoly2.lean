/-
  lib/TlatHeckePoly2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of the
  U_p Hecke polynomial on oldforms and of Tr ∘ U_p (lib/TlatHeckePoly).
    classical_up_poly_g     F_{U_p² g} − a F_{U_p g} + p c F_g = 0
    classical_up_poly_bg    the same for B_p g
    classical_tr_up         F_{Tr (U_p g)} = p F_{T_p g}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatHeckePoly
import lib.TlatClassical

namespace LibTlatHeckePoly2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatUp LibTlatTrace2 LibTlatHeckePoly LibTlatClassical LibCRTList

section
variable {V : Type} (K : CRing V)

theorem classical_up_poly_g (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (s : V) :
    K.add (K.add (Fz K (Up K q (Up K q g)) s) (K.neg (K.mul a (Fz K (Up K q g) s))))
      (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (Fz K g s)) = K.zero :=
  up_poly_g K q hP N g hg c a hc hT (s, K.one)

theorem classical_up_poly_bg (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (s : V) :
    K.add (K.add (Fz K (Up K q (Up K q (Bd K (q + 2) g))) s) (K.neg (K.mul a (Fz K (Up K q (Bd K (q + 2) g)) s))))
      (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (Fz K (Bd K (q + 2) g) s)) = K.zero :=
  up_poly_bg K q hP N g hg c a hc hT (s, K.one)

theorem classical_tr_up (q Nl : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (hc : cop (q + 1 + 1) Nl) (u v : Int)
    (h1 : Z.add (Z.mul (Nl : Int) u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω) (s : V) :
    Fz K (Tr2 K q (Z.mul (Nl : Int) u) (Up K q g)) s = K.mul (castZ K ((q + 2 : Nat) : Int)) (Fz K (Tlat K (q + 1) g) s) :=
  tr_up K q Nl hP hc u v h1 g hg (s, K.one)
end

end LibTlatHeckePoly2

#print axioms LibTlatHeckePoly2.classical_up_poly_g
#print axioms LibTlatHeckePoly2.classical_up_poly_bg
#print axioms LibTlatHeckePoly2.classical_tr_up
