/-
  lib/TlatOldUp3.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of
  T_p = U_p + B_p, of U_p on p-oldforms, and of T_p² on p-new p-oldforms.
    classical_tp_split    F_{T_p g} = F_{U_p g} + F_{B_p g}
    classical_up_old      F_{U_p (g + B_p h)} = F_{T_p g} − F_{B_p g} + p c F_h
    classical_old_newp_sq p-new g + B_p h ⇒ F_{T_p² h} = (p+1)² c F_h and F_{T_p² g} = (p+1)² c F_g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldUp2
import lib.TlatOldNew2
import lib.TlatClassical

namespace LibTlatOldUp3
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatUp LibTlatAL LibTlatNewTn2 LibTlatTpSplit LibTlatOldUp2 LibTlatOldNew2 LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_tp_split (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (g : V × V → V) (s : V) :
    Fz K (Tlat K (q + 1) g) s = K.add (Fz K (Up K q g) s) (Fz K (Bd K (q + 2) g) s) :=
  tp_split K q hP g (s, K.one)

theorem classical_up_old (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g h : V × V → V)
    (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω)
    (c : V) (hc : ∀ ω, h (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (h ω)) (s : V) :
    Fz K (Up K q (fun w => K.add (g w) (Bd K (q + 2) h w))) s
      = K.add (K.add (Fz K (Tlat K (q + 1) g) s) (K.neg (Fz K (Bd K (q + 2) g) s)))
          (K.mul (castZ K ((q + 2 : Nat) : Int)) (K.mul c (Fz K h s))) :=
  up_old K q hP N g h hh c hc (s, K.one)

theorem classical_old_newp_sq (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one)
    (g h : V × V → V) (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω)
    (c : V) (hc : ∀ ω, h (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (h ω))
    (hN : NewP K q N u x y z w (fun w' => K.add (g w') (Bd K (q + 2) h w'))) (s : V) :
    Fz K (Tlat K (q + 1) (Tlat K (q + 1) h)) s
        = K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) (K.mul c (Fz K h s))
      ∧ Fz K (Tlat K (q + 1) (Tlat K (q + 1) g)) s
        = K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) (K.mul c (Fz K g s)) :=
  old_newp_sq K q hP N u v x y z w h1 hd g h hg hh c hc hN (s, K.one)
end

end LibTlatOldUp3

#print axioms LibTlatOldUp3.classical_tp_split
#print axioms LibTlatOldUp3.classical_up_old
#print axioms LibTlatOldUp3.classical_old_newp_sq
