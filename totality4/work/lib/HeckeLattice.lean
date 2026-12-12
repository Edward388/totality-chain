/-
  lib/HeckeLattice.lean — T46 shared library: the Hecke operator on functions of lattice bases. Integer matrices act on
  pairs ω = (ω1, ω2) over any commutative ring V through castZ, and
    (T_n f)(ω) = Σ_{AD = n, 0 ≤ B < D} f([[A, B], [0, D]] ω)
  is SL_2(ℤ)-invariant when f is; invariance of f is checked on S and T. Everything is pointwise (no function
  extensionality).
    actC, actC_mul, actC_id     the action, (PQ) ω = P (Q ω), I ω = ω
    inv_gen, inv_ST             f invariant under S and T ⇒ under every M with det M = 1
    hecke_lattice               f SL_2(ℤ)-invariant ⇒ T_n f SL_2(ℤ)-invariant
    hecke_lattice_ST            the same from invariance under S and T only
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeSum
import lib.CastZ
import lib.AutoFactor

namespace LibHeckeLattice
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSL2ZInv LibSum LibSemi LibLegSum LibRelSum LibHeckeBox
  LibHeckeSum LibCastZ

variable {V : Type} (K : CRing V)

def actC (M : M2 Int) (ω : V × V) : V × V :=
  (K.add (K.mul (castZ K M.m00) ω.1) (K.mul (castZ K M.m01) ω.2),
   K.add (K.mul (castZ K M.m10) ω.1) (K.mul (castZ K M.m11) ω.2))

theorem actC_mul (P Q : M2 Int) (ω : V × V) : actC K (mmul Z P Q) ω = actC K P (actC K Q ω) := by
  have c : ∀ a b c d : Int, castZ K (Z.add (Z.mul a b) (Z.mul c d)) = K.add (K.mul (castZ K a) (castZ K b)) (K.mul (castZ K c) (castZ K d)) :=
    fun a b c d => by
      show castZ K (a * b + c * d) = _
      rw [castZ_add, castZ_mul, castZ_mul]
  refine Prod.ext ?_ ?_
  · show K.add (K.mul (castZ K (Z.add (Z.mul P.m00 Q.m00) (Z.mul P.m01 Q.m10))) ω.1)
        (K.mul (castZ K (Z.add (Z.mul P.m00 Q.m01) (Z.mul P.m01 Q.m11))) ω.2) = _
    rw [c, c]; simp only [actC]; lib_ring
  · show K.add (K.mul (castZ K (Z.add (Z.mul P.m10 Q.m00) (Z.mul P.m11 Q.m10))) ω.1)
        (K.mul (castZ K (Z.add (Z.mul P.m10 Q.m01) (Z.mul P.m11 Q.m11))) ω.2) = _
    rw [c, c]; simp only [actC]; lib_ring

theorem castZ_zero' : castZ K (0 : Int) = K.zero := rfl
theorem castZ_one' : castZ K (1 : Int) = K.one := by show K.add K.one K.zero = K.one; lib_ring

theorem actC_id (ω : V × V) : actC K (id2 Z) ω = ω := by
  refine Prod.ext ?_ ?_
  · show K.add (K.mul (castZ K 1) ω.1) (K.mul (castZ K 0) ω.2) = ω.1
    rw [castZ_one', castZ_zero']; lib_ring
  · show K.add (K.mul (castZ K 0) ω.1) (K.mul (castZ K 1) ω.2) = ω.2
    rw [castZ_one', castZ_zero']; lib_ring

section inv
variable {W : Type} (f : V × V → W)

theorem inv_gen (hS : ∀ ω, f (actC K sS ω) = f ω) (hT : ∀ ω, f (actC K (e12 Z Z.one) ω) = f ω) :
    ∀ {M : M2 Int}, Gen M → ∀ ω, f (actC K M ω) = f ω
  | _, Gen.one => fun ω => by rw [actC_id]
  | _, Gen.s => hS
  | _, Gen.t => hT
  | _, Gen.ti => fun ω => by
    calc f (actC K (e12 Z (Z.neg Z.one)) ω) = f (actC K (e12 Z Z.one) (actC K (e12 Z (Z.neg Z.one)) ω)) := (hT _).symm
      _ = f (actC K (id2 Z) ω) := by rw [← actC_mul, LibAutoFactor.t_ti]
      _ = f ω := by rw [actC_id]
  | _, Gen.mul hP hQ => fun ω => by
    rw [actC_mul, inv_gen hS hT hP, inv_gen hS hT hQ]

theorem inv_ST (hS : ∀ ω, f (actC K sS ω) = f ω) (hT : ∀ ω, f (actC K (e12 Z Z.one) ω) = f ω)
    (M : M2 Int) (hM : LibHamSplit.det2 Z M = Z.one) (ω : V × V) : f (actC K M ω) = f ω :=
  inv_gen K f hS hT (sl2z_gen M hM) ω
end inv

/-- The Hecke operator on functions of lattice bases (index n + 1). -/
def Tlat (n : Nat) (f : V × V → V) (ω : V × V) : V :=
  sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB n x)) (f (actC K (Ut x) ω))) (box (n + 2))

/-- **T_n preserves SL_2(ℤ)-invariance** (lattice form). -/
theorem hecke_lattice (n : Nat) (f : V × V → V)
    (hf : ∀ γ, LibHamSplit.det2 Z γ = Z.one → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : LibHamSplit.det2 Z γ = Z.one) (ω : V × V) : Tlat K n f (actC K γ ω) = Tlat K n f ω := by
  unfold Tlat
  rw [sum_ext (toSemi K) _ (fun x => K.mul (indK (toSemi K) (validB n x)) (f (actC K (mmul Z (Ut x) γ) ω)))
    (fun x => by rw [actC_mul])]
  refine rel_sum' (toSemi K) (rB n γ) (box (n + 2)) (box (n + 2)) _ _ (fun x => ?_) (fun y => ?_) (fun x y hr => ?_)
  · cases hv : validB n x with
    | true => rw [count_x n γ hγ x hv (toSemi K)]; exact (toSemi K).one_mul _
    | false =>
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _
      lib_ring
  · cases hv : validB n y with
    | true => rw [count_y n γ hγ y hv (toSemi K)]; exact (toSemi K).one_mul _
    | false =>
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _
      lib_ring
  · obtain ⟨g1, hg1, e1⟩ := rel_of_rB hγ hr
    rw [and_l hr, and_l (and_r hr), e1, actC_mul, hf g1 hg1]

/-- **Modular invariance is checked on S and T, and passes to T_n f.** -/
theorem hecke_lattice_ST (n : Nat) (f : V × V → V)
    (hS : ∀ ω, f (actC K sS ω) = f ω) (hT : ∀ ω, f (actC K (e12 Z Z.one) ω) = f ω)
    (γ : M2 Int) (hγ : LibHamSplit.det2 Z γ = Z.one) (ω : V × V) : Tlat K n f (actC K γ ω) = Tlat K n f ω :=
  hecke_lattice K n f (fun g hg => inv_ST K f hS hT g hg) γ hγ ω

end LibHeckeLattice

#print axioms LibHeckeLattice.actC_mul
#print axioms LibHeckeLattice.castZ_zero'
#print axioms LibHeckeLattice.castZ_one'
#print axioms LibHeckeLattice.actC_id
#print axioms LibHeckeLattice.inv_gen
#print axioms LibHeckeLattice.inv_ST
#print axioms LibHeckeLattice.hecke_lattice
#print axioms LibHeckeLattice.hecke_lattice_ST
