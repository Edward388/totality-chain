/-
  lib/TlatStab2Tn2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatStab2Tn.
    classical_stab2_tn     F_{T_n H} = λ F_H
    classical_tn_uq_mix    F_{U_{p^j l^k} T_n f} = F_{T_n U_{p^j l^k} f}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatStab2Tn
import lib.TlatClassical

namespace LibTlatStab2Tn2
open DetChain LibRing LibHamSplit LibSL2Z LibSL2Elem LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ
  LibTlatUp2 LibTlatStab LibCRTList LibTlatStab2Tn LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_stab2_tn (q r n Nl : Nat) (hcp : cop (q + 2) (n + 1)) (hcl : cop (r + 2) (n + 1))
    (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω) (α α' lam : V)
    (hT : ∀ ω, Tlat K n g ω = K.mul lam (g ω)) (s : V) :
    Fz K (Tlat K n (stab K r α' (stab K q α g))) s = K.mul lam (Fz K (stab K r α' (stab K q α g)) s) :=
  stab2_tn K q r n Nl hcp hcl g hg α α' lam hT (s, K.one)

theorem classical_tn_uq_mix (p l j k q' n : Nat) (hm : p ^ j * l ^ k = q' + 2) (hp : cop (n + 1) p)
    (hl : cop (n + 1) l) (M : Int) (f : V × V → V) (hf : ∀ γ, G0 Z M γ → ∀ ω, f (actC K γ ω) = f ω) (s : V) :
    Fz K (Uq K (p ^ j * l ^ k) (Tlat K n f)) s = Fz K (Tlat K n (Uq K (p ^ j * l ^ k) f)) s :=
  tn_uq_mix K p l j k q' n hm hp hl M f hf (s, K.one)
end

end LibTlatStab2Tn2

#print axioms LibTlatStab2Tn2.classical_stab2_tn
#print axioms LibTlatStab2Tn2.classical_tn_uq_mix
