/-
  lib/AHeckeRel.lean — T46 shared library (G2495–G2497, for agent1 T48 (Hecke algebra relations of the CM newforms)):
    v_prod        V_{i+1} V_{j+1} − p V_i V_j = V_{i+j+2}
    H             H 0 r = V_r,  H (i + 1) r = V_{r + 2(i+1)} + p H i r     (= Σ_{l ≤ i} p^l V_{r + 2(i − l)})
    v_hecke       V_i V_{i+r} = H i r
    aZ_pow_all    p prime ≠ d ⇒ aZ(p^m) = V_m(aZ(p), p)
    aZ_hecke      p prime ≠ d ⇒ aZ(p^i) aZ(p^{i+r}) = H (aZ p) p i r
    weil_all      p prime ≠ d ⇒ |aZ(p)|² < 4p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AEuler
import lib.AWeil

namespace LibAHeckeRel
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARat LibARec
  LibAVPoly LibAEuler LibAWeil LibAMult LibInertA LibFactorStrict LibNormSplit

theorem v_prod (t p : Int) : ∀ i j, V t p (i + 1) * V t p (j + 1) - p * (V t p i * V t p j) = V t p (i + j + 2)
  | 0, j => by
    show t * V t p (j + 1) - p * (1 * V t p j) = V t p (0 + j + 2)
    rw [show 0 + j + 2 = j + 2 by lib_nat]
    show _ = t * V t p (j + 1) - p * V t p j
    generalize V t p (j + 1) = A
    generalize V t p j = B
    lib_int
  | i + 1, j => by
    have ih := v_prod t p i (j + 1)
    rw [show i + 1 + j + 2 = i + (j + 1) + 2 by lib_nat, ← ih]
    show (t * V t p (i + 1) - p * V t p i) * V t p (j + 1) - p * (V t p (i + 1) * V t p j)
      = V t p (i + 1) * (t * V t p (j + 1) - p * V t p j) - p * (V t p i * V t p (j + 1))
    generalize V t p (i + 1) = A
    generalize V t p i = B
    generalize V t p (j + 1) = C
    generalize V t p j = D
    lib_int

def H (t p : Int) : Nat → Nat → Int
  | 0, r => V t p r
  | i + 1, r => V t p (r + 2 * (i + 1)) + p * H t p i r

/-- **Hecke relation for the prime power polynomials.** -/
theorem v_hecke (t p : Int) : ∀ i r, V t p i * V t p (i + r) = H t p i r
  | 0, r => by show 1 * V t p (0 + r) = V t p r; rw [Nat.zero_add]; lib_int
  | i + 1, r => by
    have h := v_prod t p i (i + r)
    have ih := v_hecke t p i r
    show V t p (i + 1) * V t p (i + 1 + r) = V t p (r + 2 * (i + 1)) + p * H t p i r
    rw [show i + 1 + r = i + r + 1 by lib_nat, ← ih, show r + 2 * (i + 1) = i + (i + r) + 2 by lib_nat, ← h]
    generalize V t p (i + 1) * V t p (i + r + 1) = A
    generalize V t p i * V t p (i + r) = B
    lib_int

theorem aZ_pow_all (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
    (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ e + 1) : ∀ m, aZ k e (pN p m) = V (aZ k e p) (p : Int) m
  | 0 => aZ_one k e h1d hn
  | 1 => by show aZ k e (p * 1) = aZ k e p; rw [Nat.mul_one]
  | m + 2 => by
    rw [hE p m hq hpd, aZ_pow_all k e h1d hn hE p hq hpd (m + 1), aZ_pow_all k e h1d hn hE p hq hpd m]
    rfl

/-- **Hecke relation for the coefficients.** -/
theorem aZ_hecke (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
    (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (i r : Nat) :
    aZ k e (pN p i) * aZ k e (pN p (i + r)) = H (aZ k e p) (p : Int) i r := by
  rw [aZ_pow_all k e h1d hn hE p hq hpd i, aZ_pow_all k e h1d hn hE p hq hpd (i + r)]
  exact v_hecke _ _ i r

/-- **Weil bound at every prime p ≠ d.** -/
theorem weil_all (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (hDich : Dich ((k + 2 : Nat) : Int)) (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ e + 1) :
    (aZ k e p).natAbs * (aZ k e p).natAbs < 4 * p := by
  cases hDich p hq with
  | inl hs =>
    obtain ⟨π, hπ⟩ := hs
    obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1 hp hn hpm _ hK hq.2 hpd π hπ
    obtain ⟨x, y⟩ := π'
    exact weil_strict k e h1 hp hn hpm hK hq.2 hq.1 hpd x y hπ'N hπ'n
  | inr hI =>
    rw [aZ_inert k e p hq.1 hI]
    show 0 < 4 * p
    exact Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.le_mul_of_pos_right 4 (Nat.lt_trans (Nat.succ_pos 0) hq.1))

end LibAHeckeRel

#print axioms LibAHeckeRel.v_prod
#print axioms LibAHeckeRel.v_hecke
#print axioms LibAHeckeRel.aZ_pow_all
#print axioms LibAHeckeRel.aZ_hecke
#print axioms LibAHeckeRel.weil_all
