/-
  lib/SU2Char.lean — T46 shared library, cycle 562: Clebsch–Gordan formula for SU(2)/GL2 characters (any commutative ring, all j, m).

  t, d ∈ R (t = tr, d = det; d = 1 for SU(2)), χ_n = (Pow2.uw t d n).1:
    chi_rec       χ₀ = 1, χ₁ = t, χ_{n+2} = t χ_{n+1} − d χ_n          (= tr Symⁿ, Hecke u_n)
    chi_t         t χ_{n+1} = χ_{n+2} + d χ_n
    cgS j m       Σ_{i ≤ j} d^{j−i} χ_{m+2i}   (recursion: cgS (j+1) m = d·cgS j m + χ_{m+2(j+1)})
    cg_char       χ_j · χ_{j+m} = cgS j m                                (χ_jχ_s = Σ_k d^k χ_{j+s−2k}, s ≥ j)
    tr_s2_chi / tr_s3_chi / tr_S4_chi   tr Sym²A = χ₂, tr Sym³A = χ₃, tr Sym⁴A = χ₄  (t = tr A, d = det A)
  (Polynomial version of the cg count recursion of agent3 ym/Fusion and the Symⁿ·RS traces of agent1; two-step induction, lib_ring.)
  Lean 4 core only, no axioms.
-/
import lib.S4Det
import lib.Sym4Inv

namespace LibSU2Char
open DetChain LibRing LibPow2

variable {R : Type} (K : CRing R) (t d : R)

def chi (n : Nat) : R := (uw K t d n).1

theorem chi_zero : chi K t d 0 = K.one := rfl

theorem chi_rec (n : Nat) : chi K t d (n + 2) = K.add (K.mul t (chi K t d (n + 1))) (K.neg (K.mul d (chi K t d n))) := rfl

theorem chi_t (n : Nat) : K.mul t (chi K t d (n + 1)) = K.add (chi K t d (n + 2)) (K.mul d (chi K t d n)) := by
  rw [chi_rec]; generalize chi K t d (n + 1) = a; generalize chi K t d n = b; lib_ring

/-- Σ_{i ≤ j} d^{j−i} χ_{m+2i}. -/
def cgS : Nat → Nat → R
  | 0, m => chi K t d m
  | j + 1, m => K.add (K.mul d (cgS j m)) (chi K t d (m + (j + 1) + (j + 1)))

/-- **χ_j · χ_{j+m} = Σ_{i≤j} d^{j−i} χ_{m+2i}.** -/
theorem cg_char : ∀ j, (∀ m, K.mul (chi K t d j) (chi K t d (j + m)) = cgS K t d j m)
    ∧ (∀ m, K.mul (chi K t d (j + 1)) (chi K t d (j + 1 + m)) = cgS K t d (j + 1) m)
  | 0 => by
    refine ⟨fun m => ?_, fun m => ?_⟩
    · rw [Nat.zero_add, chi_zero]; show K.mul K.one (chi K t d m) = chi K t d m; lib_ring
    · rw [show 0 + 1 + m = m + 1 by lib_nat]
      show K.mul (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))) (chi K t d (m + 1))
        = K.add (K.mul d (chi K t d m)) (chi K t d (m + 2))
      rw [chi_rec]; generalize chi K t d (m + 1) = a; generalize chi K t d m = b; lib_ring
  | j + 1 => by
    have ⟨h0, h1⟩ := cg_char j
    refine ⟨h1, fun m => ?_⟩
    have hA := h1 (m + 2)
    have hB := h1 m
    have hC := h0 (m + 2)
    rw [show j + 1 + (m + 2) = (j + 1 + m) + 2 by lib_nat] at hA
    rw [show j + (m + 2) = (j + 1 + m) + 1 by lib_nat] at hC
    rw [show j + 1 + 1 + m = (j + 1 + m) + 1 by lib_nat]
    show K.mul (K.add (K.mul t (chi K t d (j + 1))) (K.neg (K.mul d (chi K t d j)))) (chi K t d (j + 1 + m + 1))
      = K.add (K.mul d (cgS K t d (j + 1) m)) (chi K t d (m + (j + 1 + 1) + (j + 1 + 1)))
    have hS : cgS K t d (j + 1) (m + 2) = K.add (K.mul d (cgS K t d j (m + 2))) (chi K t d (m + 2 + (j + 1) + (j + 1))) := rfl
    rw [hS, show m + 2 + (j + 1) + (j + 1) = m + (j + 1 + 1) + (j + 1 + 1) by lib_nat, chi_rec] at hA
    have ht := chi_t K t d (j + 1 + m)
    generalize chi K t d (j + 1) = a at *
    generalize chi K t d j = b at *
    generalize chi K t d (j + 1 + m + 1) = c1 at *
    generalize chi K t d (j + 1 + m) = c0 at *
    generalize chi K t d (j + 1 + m + 2) = c2 at *
    generalize cgS K t d (j + 1) m = S1 at *
    generalize cgS K t d j (m + 2) = S0 at *
    generalize chi K t d (m + (j + 1 + 1) + (j + 1 + 1)) = top at *
    have e : top = K.add (K.mul a (K.add (K.mul t c1) (K.neg (K.mul d c0)))) (K.neg (K.mul d S0)) := by
      rw [hA]; lib_ring
    rw [e, ← hB, ← hC]
    lib_ring

theorem tr_s2_chi (A : Nat → Nat → R) : LibMat.trace (LibSum.toSemi K) 3 (LibSym2.s2 K A) = chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 2 := by
  rw [LibSym2.tr_s2, LibDet.det_two]
  show _ = (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one)))
  unfold DetChain.det2; lib_ring

theorem tr_s3_chi (A : Nat → Nat → R) : LibMat.trace (LibSum.toSemi K) 4 (LibSym3.s3 K A) = chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 3 := by
  rw [LibSym3.tr_s3]
  show _ = (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero))))))
  lib_ring

theorem tr_S4_chi (A : Nat → Nat → R) : LibMat.trace (LibSum.toSemi K) 5 (LibSym22.S4 K A) = chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 4 := by
  rw [LibSym4Inv.tr_S4]
  show _ = (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero))))))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one))))))
  lib_ring

end LibSU2Char

#print axioms LibSU2Char.cg_char
#print axioms LibSU2Char.tr_s2_chi
#print axioms LibSU2Char.tr_s3_chi
#print axioms LibSU2Char.tr_S4_chi

#print axioms LibSU2Char.chi_zero
#print axioms LibSU2Char.chi_rec
#print axioms LibSU2Char.chi_t
