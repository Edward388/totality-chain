/-
  lib/TlatNewTn.lean — T46 shared library: the trace-free functions (lib/TlatNewSp.TrFree) are closed under T_n for
  n + 1 coprime to N p, when the scaling factor c of f(p ω) = c f(ω) can be cancelled (lib/TlatTrTn.tr_tn).
    tlat_zero    T_n of the zero function is zero
    trfree_tn    f trace-free ⇒ T_n f trace-free
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrTn
import lib.TlatNewSp

namespace LibTlatNewTn
open DetChain LibRing LibHamSplit LibSL2Z LibGamma0 LibHeckeLattice LibCastZ LibHeckePPs LibTlatTrace2 LibTlatLin
  LibTlatTrTn LibTlatNewSp LibCRTList

section
variable {V : Type} (K : CRing V)

theorem tlat_zero (n : Nat) (ω : V × V) : Tlat K n (fun _ => K.zero) ω = K.zero := by
  rw [tlat_ext K n (fun _ => K.zero) (fun w => K.mul K.zero (K.zero)) (fun _ => by lib_ring), tlat_smul]; lib_ring

/-- **Trace-free functions are closed under T_n.** -/
theorem trfree_tn (q n Nl : Nat) (u v x y z w u' v' : Int)
    (h1 : Z.add (Z.mul (Nl : Int) u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y (Nl : Int)) z) = Z.one)
    (hc : cop (n + 1) (Nl * (q + 2))) (hcp : cop (n + 1) (q + 2))
    (huv : Z.add (Z.mul u' ((n + 1 : Nat) : Int)) (Z.mul v' (Z.mul ((q + 2 : Nat) : Int) (Nl : Int))) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (Z.mul (Nl : Int) ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hcf : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hcan : ∀ a b : V, K.mul c a = K.mul c b → a = b)
    (htr : TrFree K q (Z.mul (Nl : Int) u) f) : TrFree K q (Z.mul (Nl : Int) u) (Tlat K n f) := fun ω =>
  hcan _ _ (by
    rw [tr_tn K q n Nl u v x y z w u' v' h1 hd hc hcp huv f hf c hcf ω,
      tlat_ext K n _ (fun _ => K.zero) htr, tlat_zero])
end

end LibTlatNewTn

#print axioms LibTlatNewTn.tlat_zero
#print axioms LibTlatNewTn.trfree_tn
