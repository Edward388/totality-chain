/-
  lib/TlatTrOld2.lean — T46 shared library: the trace of a p-oldform on classical functions. For g, h
  Gamma_0(N)-invariant (p prime, N u − p v = 1) and the classical function F_f(z) = f(z, 1) (lib/TlatClassical):
    classical_tr_pold   F_{Tr (g + B_p h)}(z) = (p + 1) F_g(z) + F_{T_p h}(z)
    classical_pold_sum  the classical function of g + B_p h is F_g(z) + F_h(p z)
  (lib/TlatTrOld.tr_pold, lib/TlatClassical3.fz_bd).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrOld
import lib.TlatClassical3

namespace LibTlatTrOld2
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibCastZ LibTlatBd LibTlatTrace2
  LibTlatTrOld LibTlatClassical LibTlatClassical3

section
variable {V : Type} (K : CRing V)

/-- **Classical trace of a p-oldform**: F_{Tr (g + B_p h)} = (p + 1) F_g + F_{T_p h}. -/
theorem classical_tr_pold (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (g h : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω) (z : V) :
    Fz K (Tr2 K q (Z.mul N u) (fun w => K.add (g w) (Bd K (q + 2) h w))) z
      = K.add (K.mul (castZ K ((q + 3 : Nat) : Int)) (Fz K g z)) (Fz K (Tlat K (q + 1) h) z) :=
  tr_pold K q hP N u v h1 g h hg hh (z, K.one)

/-- The classical function of g + B_p h is F_g(z) + F_h(p z). -/
theorem classical_pold_sum (p : Nat) (g h : V × V → V) (z : V) :
    Fz K (fun w => K.add (g w) (Bd K p h w)) z = K.add (Fz K g z) (Fz K h (K.mul (castZ K (p : Int)) z)) := by
  show K.add (g (z, K.one)) (Bd K p h (z, K.one)) = _
  rw [← fz_bd K p h z]; rfl
end

end LibTlatTrOld2

#print axioms LibTlatTrOld2.classical_tr_pold
#print axioms LibTlatTrOld2.classical_pold_sum
