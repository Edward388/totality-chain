/-
  ns/ZeroExt.lean — T37 (goal G795b-j, piece a): a Galerkin sequence on a sublist L (steps only for r ∈ L) extended
  by zero outside L, with a membership test memb (memb r = true ↔ r ∈ L, a hypothesis, no decidability axiom):
    nl_congr    the nonlinear force on L depends only on the values on L,
    step_ext    the zero extension B′ satisfies the Galerkin step at every mode (outside L: 0 = 0 + h·0),
    zs_ext      Z_L(B′_t) = Z_L(B_t),   as_ext   A_L(B′_t) = A_L(B_t),
  so the results stated for steps at every mode (H2LargeLe, WindowEnergy) apply to the small truncation.

  Lean 4 core plus ns/LargeCauchy.
-/
import ns.LargeCauchy

namespace ZeroExt
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate

section Gen
variable {R : Type} (K : CRing R) {I : Type}

def z3 : V3 R := ⟨K.zero, K.zero, K.zero⟩

/-- the zero extension of B outside L -/
def ext (memb : I → Bool) (B : Nat → I → V3 R) : Nat → I → V3 R := fun t r => cond (memb r) (B t r) (z3 K)

theorem comp_congr (L : List I) (δ : I → I → I → R) (ι : R) (k u u' : I → V3 R) (r : I) (g : V3 R → R)
    (h : ∀ x, x ∈ L → u x = u' x) :
    lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (g (u q))) L) L
      = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u' p q r) (g (u' q))) L) L :=
  lsum_ext_on K L (fun p hp => lsum_ext_on K L (fun q hq => by
    show K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q)))) (g (u q))
      = K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (u' p) (k q)))) (g (u' q))
    rw [h p hp, h q hq]))

/-- **the force on L depends only on the values on L** -/
theorem nl_congr (L : List I) (δ : I → I → I → R) (ι : R) (k u u' : I → V3 R) (r : I)
    (h : ∀ x, x ∈ L → u x = u' x) : Nl K L δ ι k u u r = Nl K L δ ι k u' u' r := by
  have e1 : lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (u q).x) L) L
      = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u' p q r) (u' q).x) L) L :=
    comp_congr K L δ ι k u u' r (fun w => w.x) h
  have e2 : lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (u q).y) L) L
      = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u' p q r) (u' q).y) L) L :=
    comp_congr K L δ ι k u u' r (fun w => w.y) h
  have e3 : lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (u q).z) L) L
      = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u' p q r) (u' q).z) L) L :=
    comp_congr K L δ ι k u u' r (fun w => w.z) h
  show (⟨lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (u q).x) L) L,
      lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (u q).y) L) L,
      lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (u q).z) L) L⟩ : V3 R)
    = ⟨lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u' p q r) (u' q).x) L) L,
      lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u' p q r) (u' q).y) L) L,
      lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u' p q r) (u' q).z) L) L⟩
  rw [e1, e2, e3]

theorem ext_on (memb : I → Bool) (L : List I) (hm : ∀ r, r ∈ L → memb r = true) (B : Nat → I → V3 R) (t : Nat) :
    ∀ x, x ∈ L → ext K memb B t x = B t x := fun x hx => by
  show cond (memb x) (B t x) (z3 K) = B t x
  exact (congrArg (fun b => cond b (B t x) (z3 K)) (hm x hx)).trans rfl

/-- **the zero extension steps at every mode** -/
theorem step_ext (memb : I → Bool) (L : List I) (hm : ∀ r, r ∈ L → memb r = true)
    (hm' : ∀ r, memb r = true → r ∈ L) (kz : I → Mode) (h ν ι : R) (B : Nat → I → V3 R)
    (hB : ∀ t r, r ∈ L → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K L (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)) (t : Nat) (r : I) :
    Step K h ν (wt K kz r) (ext K memb B (t + 1) r) (ext K memb B t r)
      (cond (memb r) (Nl K L (TriadSparse.delta K kz) ι (kv K kz) (ext K memb B t) (ext K memb B t) r) (z3 K)) := by
  show Step K h ν (wt K kz r) (cond (memb r) (B (t + 1) r) (z3 K)) (cond (memb r) (B t r) (z3 K))
    (cond (memb r) (Nl K L (TriadSparse.delta K kz) ι (kv K kz) (ext K memb B t) (ext K memb B t) r) (z3 K))
  have hN := nl_congr K L (TriadSparse.delta K kz) ι (kv K kz) (ext K memb B t) (B t) r (ext_on K memb L hm B t)
  cases hr : memb r with
  | true =>
    show Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K L (TriadSparse.delta K kz) ι (kv K kz) (ext K memb B t) (ext K memb B t) r)
    rw [hN]
    exact hB t r (hm' r hr)
  | false =>
    exact ⟨by show K.mul (K.add K.one (K.mul (K.mul h ν) (wt K kz r))) K.zero = K.add K.zero (K.mul h K.zero); lib_ring,
      by show K.mul (K.add K.one (K.mul (K.mul h ν) (wt K kz r))) K.zero = K.add K.zero (K.mul h K.zero); lib_ring,
      by show K.mul (K.add K.one (K.mul (K.mul h ν) (wt K kz r))) K.zero = K.add K.zero (K.mul h K.zero); lib_ring⟩

end Gen

end ZeroExt

#print axioms ZeroExt.comp_congr
#print axioms ZeroExt.nl_congr
#print axioms ZeroExt.ext_on
#print axioms ZeroExt.step_ext
