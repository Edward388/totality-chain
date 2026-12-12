/-
  lib/ALucasMul.lean — T46 shared library (G2540, for agent1 (Rankin–Selberg of Hecke character powers)):
    lucas_mul     W_j W_{i+j} = W_{i+2j} + p^j W_i         (W = Lucas traces, W_n = πⁿ + π̄ⁿ)
    aJ_mul        split p:  aJ_j(p) aJ_{i+j}(p) = aJ_{i+2j}(p) + p^j aJ_i(p)     (ψ^j ⊗ ψ^{i+j} = ψ^{i+2j} ⊕ ψ^i |·|^j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AJRec

namespace LibALucasMul
open LibInt LibHeckeS LibAWeil LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum
  LibARec LibAHeckeJ LibFactorStrict

theorem lucas_mul (t p : Int) : ∀ j i, lucas t p j * lucas t p (i + j) = lucas t p (i + j + j) + powZ p j * lucas t p i
  | 0, i => by
    show 2 * lucas t p i = lucas t p i + 1 * lucas t p i
    generalize lucas t p i = A
    lib_int
  | 1, i => by
    show t * lucas t p (i + 1) = (t * lucas t p (i + 1) - p * lucas t p i) + p * 1 * lucas t p i
    generalize lucas t p (i + 1) = A
    generalize lucas t p i = B
    lib_int
  | j + 2, i => by
    have h1 := lucas_mul t p (j + 1) (i + 2)
    have h2 := lucas_mul t p (j + 1) i
    have h3 := lucas_mul t p j (i + 2)
    rw [show i + 2 + (j + 1) = i + j + 1 + 1 + 1 by lib_nat,
      show i + j + 1 + 1 + 1 + (j + 1) = i + j + j + 2 + 1 + 1 by lib_nat] at h1
    rw [show i + (j + 1) = i + j + 1 by lib_nat, show i + j + 1 + (j + 1) = i + j + j + 1 + 1 by lib_nat] at h2
    rw [show i + 2 + j = i + j + 1 + 1 by lib_nat, show i + j + 1 + 1 + j = i + j + j + 1 + 1 by lib_nat] at h3
    rw [show i + (j + 2) = i + j + 1 + 1 by lib_nat, show i + j + 1 + 1 + (j + 2) = i + j + j + 2 + 1 + 1 by lib_nat]
    have d3 : lucas t p (i + j + 1 + 1 + 1) = t * lucas t p (i + j + 1 + 1) - p * lucas t p (i + j + 1) := rfl
    have dj : lucas t p (j + 2) = t * lucas t p (j + 1) - p * lucas t p j := rfl
    have pj1 : powZ p (j + 1) = p * powZ p j := rfl
    have pj2 : powZ p (j + 2) = p * (p * powZ p j) := rfl
    rw [d3] at h1
    rw [dj, pj2]
    rw [pj1] at h1 h2
    generalize lucas t p (j + 1) = Wj1 at h1 h2 ⊢
    generalize lucas t p j = Wj at h3 ⊢
    generalize lucas t p (i + j + 1 + 1) = Wa2 at h1 h3 ⊢
    generalize lucas t p (i + j + 1) = Wa1 at h1 h2 ⊢
    generalize lucas t p (i + j + j + 2 + 1 + 1) = Wb at h1 ⊢
    generalize lucas t p (i + j + j + 1 + 1) = Wc at h2 h3 ⊢
    generalize lucas t p (i + 2) = Wi2 at h1 h3
    generalize lucas t p i = Wi at h2 ⊢
    generalize powZ p j = P at h1 h2 h3 ⊢
    -- (t Wj1 − p Wj) Wa2 = Wj1 (t Wa2 − p Wa1) + p (Wj1 Wa1) − p (Wj Wa2)
    calc (t * Wj1 - p * Wj) * Wa2 = Wj1 * (t * Wa2 - p * Wa1) + p * (Wj1 * Wa1) - p * (Wj * Wa2) := by lib_int
      _ = (Wb + p * P * Wi2) + p * (Wc + p * P * Wi) - p * (Wc + P * Wi2) := by rw [h1, h2, h3]
      _ = Wb + p * (p * P) * Wi := by lib_int

/-- **Clebsch–Gordan for Hecke character powers** (split p). -/
theorem aJ_mul (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (i j : Nat) :
    (aJ k e j p).1 * (aJ k e (i + j) p).1 = (aJ k e (i + j + j) p).1 + powZ (p : Int) j * (aJ k e i p).1 := by
  rw [aJ_split k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ, aJ_split k e (i + j) h1 hp hn hpm hK hP hp1 hpd x y hxy hπ,
    aJ_split k e (i + j + j) h1 hp hn hpm hK hP hp1 hpd x y hxy hπ, aJ_split k e i h1 hp hn hpm hK hP hp1 hpd x y hxy hπ]
  exact lucas_mul _ _ j i

end LibALucasMul

#print axioms LibALucasMul.lucas_mul
#print axioms LibALucasMul.aJ_mul
