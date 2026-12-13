/-
  lib/TlatTrTn2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of the
  trace/T_n commutation and of the p-new closure under T_n.
    classical_tr_tn     c F_{Tr (T_n f)}(z) = c F_{T_n (Tr f)}(z)          (lib/TlatTrTn.tr_tn)
    classical_new_tn    F_f p-new ⇒ the classical trace of T_n f vanishes  (lib/TlatNewTn2.newp_tn)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatNewTn2
import lib.TlatClassical

namespace LibTlatTrTn2
open DetChain LibRing LibHamSplit LibSL2Z LibGamma0 LibHeckeLattice LibCastZ LibHeckePPs LibTlatTrace2
  LibTlatTrTn LibTlatNewSp LibTlatNewTn2 LibTlatClassical LibCRTList

section
variable {V : Type} (K : CRing V)

/-- **Classical trace and T_n.** -/
theorem classical_tr_tn (q n Nl : Nat) (u v x y z w u' v' : Int)
    (h1 : Z.add (Z.mul (Nl : Int) u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y (Nl : Int)) z) = Z.one)
    (hc : cop (n + 1) (Nl * (q + 2))) (hcp : cop (n + 1) (q + 2))
    (huv : Z.add (Z.mul u' ((n + 1 : Nat) : Int)) (Z.mul v' (Z.mul ((q + 2 : Nat) : Int) (Nl : Int))) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (Z.mul (Nl : Int) ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hcf : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω)) (s : V) :
    K.mul c (Fz K (Tr2 K q (Z.mul (Nl : Int) u) (Tlat K n f)) s)
      = K.mul c (Fz K (Tlat K n (Tr2 K q (Z.mul (Nl : Int) u) f)) s) :=
  tr_tn K q n Nl u v x y z w u' v' h1 hd hc hcp huv f hf c hcf (s, K.one)

/-- **Classical p-new closure**: the classical trace of T_n f and of (T_n f) ∘ W_p vanish. -/
theorem classical_new_tn (q n Nl : Nat) (u v x y z w u' v' : Int)
    (h1 : Z.add (Z.mul (Nl : Int) u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y (Nl : Int)) z) = Z.one)
    (hc : cop (n + 1) (Nl * (q + 2))) (hcp : cop (n + 1) (q + 2))
    (huv : Z.add (Z.mul u' ((n + 1 : Nat) : Int)) (Z.mul v' (Z.mul ((q + 2 : Nat) : Int) (Nl : Int))) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (Z.mul (Nl : Int) ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hcf : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hcan : ∀ a b : V, K.mul c a = K.mul c b → a = b)
    (hN : NewP K q (Nl : Int) u x y z w f) (s : V) :
    Fz K (Tr2 K q (Z.mul (Nl : Int) u) (Tlat K n f)) s = K.zero
      ∧ Fz K (Tr2 K q (Z.mul (Nl : Int) u)
          (fun w' => Tlat K n f (actC K (LibTlatAL.WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) w'))) s = K.zero :=
  have h := newp_tn K q n Nl u v x y z w u' v' h1 hd hc hcp huv f hf c hcf hcan hN
  ⟨h.1 (s, K.one), h.2 (s, K.one)⟩
end

end LibTlatTrTn2

#print axioms LibTlatTrTn2.classical_tr_tn
#print axioms LibTlatTrTn2.classical_new_tn
