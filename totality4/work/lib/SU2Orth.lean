/-
  lib/SU2Orth.lean — T46 shared library, cycle 569 (G271, G272, G273): positivity of powers, constant coefficient of character products, special values.

  Any commutative ring, d = 1 (SU(2)):
    nc_pow        NC x ⇒ NC xⁿ;  nc_t: NC t, hence NC tⁿ                         (G271)
    cgc j m       character coefficients of χ_jχ_{j+m} (natural numbers): cgc 0 m = [· = m], cgc (j+1) m = cgc j m + [· = m + 2(j+1)]
    cg_coeff      χ_jχ_{j+m} = Σ_{k < m+2j+1} castN(cgc j m k) χ_k
    cgc_zero      cgc j m 0 = [0 = m]   — χ₀ coefficient = δ_{j, j+m}: algebraic version of the Haar integral ∫χ_jχ_k = δ_jk   (G272)
    chi_i / chi_rot   χ_{n+2}(0, 1) = −χ_n(0, 1),  χ_{n+3}(1, 1) = −χ_n(1, 1)            (G273)
  Lean 4 core only, no axioms.
-/
import lib.SU2Weyl

namespace LibSU2Orth
open DetChain LibRing LibSU2Char LibSU2Char2 LibSU2Fusion

variable {R : Type} (K : CRing R) (t : R)

theorem nc_one : NC K t K.one := nc_chi K t 0

theorem nc_pow {x : R} (hx : NC K t x) : ∀ n, NC K t (pw K x n)
  | 0 => nc_one K t
  | n + 1 => nc_mul K t (nc_pow hx n) hx

theorem nc_t : NC K t t := by
  have h := nc_chi K t 1
  rwa [show chi K t K.one 1 = t by show K.add (K.mul t K.one) (K.neg (K.mul K.one K.zero)) = t; lib_ring] at h

/-- Character coefficients of χ_jχ_{j+m}. -/
def cgc : Nat → Nat → Nat → Nat
  | 0, m, k => ind m k
  | j + 1, m, k => cgc j m k + ind (m + (j + 1) + (j + 1)) k

theorem cgc_zero (m : Nat) : ∀ j, cgc j m 0 = cond (Nat.beq 0 m) 1 0
  | 0 => rfl
  | j + 1 => by
    show cgc j m 0 + cond (Nat.beq 0 (m + (j + 1) + (j + 1))) 1 0 = _
    rw [cgc_zero m j, LibDetAlt.beq_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ j) (Nat.le_add_left _ _)))]
    rfl

theorem ev_ind (j : Nat) : ∀ M, j < M → ev K t K.one (fun k => castN K (ind j k)) M = chi K t K.one j
  | 0, h => absurd h (Nat.not_lt_zero _)
  | M + 1, h => by
    show K.add (ev K t K.one (fun k => castN K (ind j k)) M) (K.mul (castN K (ind j M)) (chi K t K.one M)) = _
    cases Nat.decEq j M with
    | isTrue e =>
      subst e
      rw [ev_ind_low K t j j (Nat.le_refl j)]
      show K.add K.zero (K.mul (castN K (cond (Nat.beq j j) 1 0)) _) = _
      rw [LibMod.beq_self]; show K.add K.zero (K.mul (K.add K.one K.zero) _) = _; generalize chi K t K.one j = c; lib_ring
    | isFalse e =>
      rw [ev_ind j M (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)]
      show K.add _ (K.mul (castN K (cond (Nat.beq M j) 1 0)) _) = _
      rw [LibDetAlt.beq_ne (fun h' => e h'.symm)]; show K.add _ (K.mul K.zero _) = _; generalize chi K t K.one j = c; lib_ring

theorem ev_addN (f g : Nat → Nat) (N : Nat) :
    ev K t K.one (fun k => castN K (f k + g k)) N = K.add (ev K t K.one (fun k => castN K (f k)) N) (ev K t K.one (fun k => castN K (g k)) N) := by
  rw [LibSU2Nat.ev_congr K t K.one (fun k => castN K (f k + g k)) (fun k => K.add (castN K (f k)) (castN K (g k))) (fun k => LibBinom.castN_add K _ _) N,
    ev_add]

theorem ev_zero_ext (f : Nat → Nat) (N : Nat) (hf : ∀ k, N ≤ k → f k = 0) : ∀ M,
    ev K t K.one (fun k => castN K (f k)) (N + M) = ev K t K.one (fun k => castN K (f k)) N
  | 0 => rfl
  | M + 1 => by
    show K.add (ev K t K.one (fun k => castN K (f k)) (N + M)) (K.mul (castN K (f (N + M))) (chi K t K.one (N + M))) = _
    rw [ev_zero_ext f N hf M, hf (N + M) (Nat.le_add_right N M)]
    show K.add _ (K.mul K.zero _) = _; generalize ev K t K.one (fun k => castN K (f k)) N = E; lib_ring

theorem cgc_high (m : Nat) : ∀ j k, m + j + j < k → cgc j m k = 0
  | 0, k, h => by
    show cond (Nat.beq k m) 1 0 = 0
    rw [LibDetAlt.beq_ne (fun e => Nat.lt_irrefl _ (e ▸ h))]; rfl
  | j + 1, k, h => by
    show cgc j m k + cond (Nat.beq k (m + (j + 1) + (j + 1))) 1 0 = 0
    have h1 : m + j + j ≤ m + (j + 1) + (j + 1) := by lib_nat_le
    rw [cgc_high m j k (Nat.lt_of_le_of_lt h1 h), LibDetAlt.beq_ne (fun e => Nat.lt_irrefl _ (e ▸ h))]
    rfl

/-- **χ_jχ_{j+m} = Σ_k castN(cgc j m k) χ_k.** -/
theorem cg_coeff (m : Nat) : ∀ j, cg1 K t j m = ev K t K.one (fun k => castN K (cgc j m k)) (m + j + j + 1)
  | 0 => (ev_ind K t m (m + 0 + 0 + 1) (Nat.lt_succ_self _)).symm
  | j + 1 => by
    show K.add (cg1 K t j m) (chi K t K.one (m + (j + 1) + (j + 1))) = ev K t K.one (fun k => castN K (cgc j m k + ind (m + (j + 1) + (j + 1)) k)) (m + (j + 1) + (j + 1) + 1)
    rw [ev_addN, ev_ind K t _ _ (Nat.lt_succ_self _), cg_coeff m j,
      show m + (j + 1) + (j + 1) + 1 = (m + j + j + 1) + 2 by lib_nat,
      ev_zero_ext K t (cgc j m) (m + j + j + 1) (fun k hk => cgc_high m j k hk) 2]

/-- **χ₀ coefficient: the χ₀ coefficient of χ_jχ_{j+m} is [m = 0]** (algebraic version of Haar orthogonality). -/
theorem orth (j m : Nat) : K.mul (chi K t K.one j) (chi K t K.one (j + m))
    = ev K t K.one (fun k => castN K (cgc j m k)) (m + j + j + 1) ∧ cgc j m 0 = cond (Nat.beq 0 m) 1 0 :=
  ⟨(cg_su2 K t j m).trans (cg_coeff K t m j), cgc_zero m j⟩

/-- **χ_{n+2}(0, 1) = −χ_n(0, 1).** -/
theorem chi_i (n : Nat) : chi K K.zero K.one (n + 2) = K.neg (chi K K.zero K.one n) := by
  show K.add (K.mul K.zero (chi K K.zero K.one (n + 1))) (K.neg (K.mul K.one (chi K K.zero K.one n))) = _
  generalize chi K K.zero K.one (n + 1) = a; generalize chi K K.zero K.one n = b; lib_ring

/-- **χ_{n+3}(1, 1) = −χ_n(1, 1)** (period 6). -/
theorem chi_rot (n : Nat) : chi K K.one K.one (n + 3) = K.neg (chi K K.one K.one n) := by
  have r3 : chi K K.one K.one (n + 3) = K.add (K.mul K.one (chi K K.one K.one (n + 2))) (K.neg (K.mul K.one (chi K K.one K.one (n + 1)))) := rfl
  have r2 : chi K K.one K.one (n + 2) = K.add (K.mul K.one (chi K K.one K.one (n + 1))) (K.neg (K.mul K.one (chi K K.one K.one n))) := rfl
  rw [r3, r2]; generalize chi K K.one K.one (n + 1) = a; generalize chi K K.one K.one n = b; lib_ring

end LibSU2Orth

#print axioms LibSU2Orth.nc_pow
#print axioms LibSU2Orth.nc_t
#print axioms LibSU2Orth.orth
#print axioms LibSU2Orth.chi_i
#print axioms LibSU2Orth.chi_rot

#print axioms LibSU2Orth.nc_one
#print axioms LibSU2Orth.cgc_zero
#print axioms LibSU2Orth.ev_ind
#print axioms LibSU2Orth.ev_addN
#print axioms LibSU2Orth.ev_zero_ext
#print axioms LibSU2Orth.cgc_high
#print axioms LibSU2Orth.cg_coeff
