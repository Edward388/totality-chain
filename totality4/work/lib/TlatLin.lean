/-
  lib/TlatLin.lean — T46 shared library: linearity of the lattice Hecke operators Tlat of lib/HeckeLattice, their
  commutation for coprime indices, and multiplicativity of Hecke eigenvalues (all pointwise).
    tlat_ext, tlat_smul, tlat_add    T(f) depends only on the values of f; T(c f) = c T f; T(f + g) = T f + T g
    hecke_comm                       gcd(m, n) = 1 ⇒ T_m (T_n f) = T_n (T_m f)          (f SL_2(ℤ)-invariant)
    eigen_mul                        T_k f = λ_k f for k = m, n, mn ⇒ λ_mn f = λ_m λ_n f  (gcd(m, n) = 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeMul

namespace LibTlatLin
open DetChain LibRing LibSum LibSemi LibLegSum LibHeckeBox LibHeckeSum LibHeckeLattice LibHeckeMul LibCRTList

variable {V : Type} (K : CRing V)

theorem tlat_ext (n : Nat) (f g : V × V → V) (h : ∀ w, f w = g w) (ω : V × V) : Tlat K n f ω = Tlat K n g ω := by
  unfold Tlat
  exact sum_ext (toSemi K) _ _ (fun x => by rw [h]) _

theorem tlat_smul (n : Nat) (c : V) (f : V × V → V) (ω : V × V) :
    Tlat K n (fun w => K.mul c (f w)) ω = K.mul c (Tlat K n f ω) := by
  unfold Tlat
  rw [show K.mul c _ = (toSemi K).mul c _ from rfl, mul_sum]
  exact sum_ext (toSemi K) _ _ (fun x => by
    show K.mul (indK (toSemi K) (validB n x)) (K.mul c (f (actC K (Ut x) ω)))
      = K.mul c (K.mul (indK (toSemi K) (validB n x)) (f (actC K (Ut x) ω)))
    lib_ring) _

theorem tlat_add (n : Nat) (f g : V × V → V) (ω : V × V) :
    Tlat K n (fun w => K.add (f w) (g w)) ω = K.add (Tlat K n f ω) (Tlat K n g ω) := by
  unfold Tlat
  rw [show K.add (sum (toSemi K) _ _) (sum (toSemi K) _ _) = (toSemi K).add (sum (toSemi K) _ _) (sum (toSemi K) _ _) from rfl,
    ← sum_add]
  exact sum_ext (toSemi K) _ _ (fun x => by
    show K.mul (indK (toSemi K) (validB n x)) (K.add (f (actC K (Ut x) ω)) (g (actC K (Ut x) ω)))
      = K.add (K.mul (indK (toSemi K) (validB n x)) (f (actC K (Ut x) ω))) (K.mul (indK (toSemi K) (validB n x)) (g (actC K (Ut x) ω)))
    lib_ring) _

theorem cop_symm' {m n : Nat} (h : cop m n) : cop n m := fun d h1 h2 => h d h2 h1

/-- **Coprime Hecke operators commute.** -/
theorem hecke_comm (m' n' N' : Nat) (hN : (m' + 1) * (n' + 1) = N' + 1) (hc : cop (m' + 1) (n' + 1))
    (f : V × V → V) (hf : ∀ γ, LibHamSplit.det2 LibSL2Z.Z γ = LibSL2Z.Z.one → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Tlat K m' (fun w => Tlat K n' f w) ω = Tlat K n' (fun w => Tlat K m' f w) ω := by
  rw [hecke_mul K m' n' N' hN hc f hf ω,
    hecke_mul K n' m' N' (by rw [Nat.mul_comm]; exact hN) (cop_symm' hc) f hf ω]

/-- **Multiplicativity of Hecke eigenvalues.** -/
theorem eigen_mul (m' n' N' : Nat) (hN : (m' + 1) * (n' + 1) = N' + 1) (hc : cop (m' + 1) (n' + 1))
    (f : V × V → V) (hf : ∀ γ, LibHamSplit.det2 LibSL2Z.Z γ = LibSL2Z.Z.one → ∀ ω, f (actC K γ ω) = f ω)
    (lm ln lmn : V) (hm : ∀ w, Tlat K m' f w = K.mul lm (f w)) (hn : ∀ w, Tlat K n' f w = K.mul ln (f w))
    (hmn : ∀ w, Tlat K N' f w = K.mul lmn (f w)) (ω : V × V) :
    K.mul lmn (f ω) = K.mul (K.mul lm ln) (f ω) := by
  rw [← hmn, ← hecke_mul K m' n' N' hN hc f hf ω, tlat_ext K m' _ _ hn, tlat_smul, hm]
  lib_ring

end LibTlatLin

#print axioms LibTlatLin.tlat_ext
#print axioms LibTlatLin.tlat_smul
#print axioms LibTlatLin.tlat_add
#print axioms LibTlatLin.cop_symm'
#print axioms LibTlatLin.hecke_comm
#print axioms LibTlatLin.eigen_mul
