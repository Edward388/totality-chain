/-
  lib/PrimaryMul.lean — T46 shared library (G1690–G1694): primary elements modulo π² in ℤ[ζ_ℓ]
  (ℓ = n + 2 prime, n ≥ 1, π = 1 − ζ; "α ≡ c (mod π²)" means α = c + π²R).

    geo_mod_pi    1 + ζ + … + ζ^(a−1) = a + π·Y
    sig_pi_sq     σ_a(π) = aπ + π²·Y
    sig_primary   α ≡ c ⇒ σ_a α ≡ c (mod π²)
    mul_primary   α ≡ c, β ≡ d ⇒ αβ ≡ cd (mod π²)
    pow_primary   α ≡ c ⇒ α^k ≡ c^k (mod π²)
    conj_primary  α ≡ c ⇒ α·σ_{−1}α ≡ c² (mod π²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPowPi
import lib.EllFactor
import lib.NormGal
import lib.TrForm

namespace LibPrimaryMul
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibRootUnity

variable (n : Nat)

/-- the predicate α ≡ c (mod π²) -/
def Prim (α : TP Int n) (c : Int) : Prop :=
  ∃ R : TP Int n, α = (phiR n).add (mono LibInt.intR n 0 c)
    ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R)

/-- **1 + ζ + … + ζ^(a−1) ≡ a (mod π).** -/
theorem geo_mod_pi : ∀ a, ∃ Y : TP Int n,
    geoS (phiR n) (tt LibInt.intR n) a = (phiR n).add (castN (phiR n) a) ((phiR n).mul (LibNormOneMinus.oneSubT n) Y)
  | 0 => ⟨(phiR n).zero, by
      show sum (toSemi (phiR n)) _ (rng 0) = _
      show (phiR n).zero = (phiR n).add (phiR n).zero _; lib_ring⟩
  | a + 1 => by
    obtain ⟨Y, hY⟩ := geo_mod_pi a
    obtain ⟨W, hW⟩ := LibTPowPi.tpow_pi n a
    refine ⟨(phiR n).add Y ((phiR n).add ((phiR n).neg (castN (phiR n) a)) ((phiR n).mul (LibNormOneMinus.oneSubT n) W)), ?_⟩
    show sum (toSemi (phiR n)) (fun i => pw (phiR n) (tt LibInt.intR n) i) (rng (a + 1)) = _
    rw [sum_rng_succ]
    show (phiR n).add (geoS (phiR n) (tt LibInt.intR n) a) (pw (phiR n) (tt LibInt.intR n) a) = _
    rw [hY, hW]
    show _ = (phiR n).add ((phiR n).add (phiR n).one (castN (phiR n) a)) _
    generalize castN (phiR n) a = c; generalize LibNormOneMinus.oneSubT n = P; lib_ring

variable (hn : 1 ≤ n)

include hn in
/-- **σ_a(π) ≡ aπ (mod π²).** -/
theorem sig_pi_sq (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) : ∃ Y : TP Int n,
    sig n a (LibNormOneMinus.oneSubT n) = (phiR n).add ((phiR n).mul (castN (phiR n) a) (LibNormOneMinus.oneSubT n))
      ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) Y) := by
  obtain ⟨Y, hY⟩ := geo_mod_pi n a
  refine ⟨Y, ?_⟩
  rw [LibEllFactor.sig_pi n hn a b q hab, hY]
  generalize castN (phiR n) a = c; generalize LibNormOneMinus.oneSubT n = P; lib_ring

include hn in
/-- **σ_a preserves α ≡ c (mod π²).** -/
theorem sig_primary (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (α : TP Int n) (c : Int) (h : Prim n α c) :
    Prim n (sig n a α) c := by
  obtain ⟨R, hR⟩ := h
  have hh := sig_hom n hn a b q hab
  rw [hR, hh.2.2.1, hh.2.2.2, hh.2.2.2, LibNormGal.sig_c' n, LibEllFactor.sig_pi n hn a b q hab]
  exact ⟨(phiR n).mul ((phiR n).mul (geoS (phiR n) (tt LibInt.intR n) a) (geoS (phiR n) (tt LibInt.intR n) a)) (sig n a R), by
    generalize geoS (phiR n) (tt LibInt.intR n) a = g; generalize LibNormOneMinus.oneSubT n = P; lib_ring⟩

/-- **α ≡ c, β ≡ d ⇒ αβ ≡ cd (mod π²).** -/
theorem mul_primary (α β : TP Int n) (c d : Int) (hα : Prim n α c) (hβ : Prim n β d) :
    Prim n ((phiR n).mul α β) (LibInt.intR.mul c d) := by
  obtain ⟨R, hR⟩ := hα
  obtain ⟨S, hS⟩ := hβ
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  refine ⟨(phiR n).add ((phiR n).add ((phiR n).mul (mono LibInt.intR n 0 c) S) ((phiR n).mul R (mono LibInt.intR n 0 d)))
    ((phiR n).mul ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R) S), ?_⟩
  rw [hR, hS, show mono LibInt.intR n 0 (LibInt.intR.mul c d) = (phiR n).mul (mono LibInt.intR n 0 c) (mono LibInt.intR n 0 d)
    from hm.2.2.2 c d]
  generalize mono LibInt.intR n 0 c = C; generalize mono LibInt.intR n 0 d = D; generalize LibNormOneMinus.oneSubT n = P; lib_ring

/-- **α ≡ c ⇒ α^k ≡ c^k (mod π²).** -/
theorem pow_primary (α : TP Int n) (c : Int) (h : Prim n α c) : ∀ k, Prim n (pw (phiR n) α k) (pw LibInt.intR c k)
  | 0 => ⟨(phiR n).zero, by
      show (phiR n).one = (phiR n).add (mono LibInt.intR n 0 1) _
      rw [show mono LibInt.intR n 0 1 = (phiR n).one from rfl]; lib_ring⟩
  | k + 1 => mul_primary n _ _ _ _ (pow_primary α c h k) h

include hn in
/-- **α ≡ c ⇒ α·σ_{−1}α ≡ c² (mod π²).** -/
theorem conj_primary (α : TP Int n) (c : Int) (h : Prim n α c) :
    Prim n ((phiR n).mul α (sig n (n + 1) α)) (LibInt.intR.mul c c) :=
  mul_primary n _ _ _ _ h (sig_primary n hn (n + 1) (n + 1) n (LibTrForm.hab_m1 n) α c h)

end LibPrimaryMul

#print axioms LibPrimaryMul.geo_mod_pi
#print axioms LibPrimaryMul.sig_pi_sq
#print axioms LibPrimaryMul.sig_primary
#print axioms LibPrimaryMul.mul_primary
#print axioms LibPrimaryMul.pow_primary
#print axioms LibPrimaryMul.conj_primary
