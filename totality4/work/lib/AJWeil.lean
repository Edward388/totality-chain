/-
  lib/AJWeil.lean — T46 shared library (G2541–G2542, for agent1 (Ramanujan bound and Sym² for ψ^j)):
    lucas_norm    (u, v) = π^j:  2u + v = W_j and N(u, v) = p^j
    aJ_weil       split p:  ∃ v, aJ_j(p)² + d v² = 4 p^j          (exact Ramanujan identity for ψ^j)
    aZ_sym2       split p:  aZ(p)² = aJ_2(p) + 2p                  (f ⊗ f = Sym² f ⊕ |·|, Sym² f = ψ² ⊕ |·|)
    aZ_aJ2        split p:  aZ(p) aJ_2(p) = aJ_3(p) + p aZ(p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ALucasMul
import lib.ARat

namespace LibAJWeil
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec
  LibAHeckeJ LibFactorStrict LibHeckeS LibAWeil LibALucasMul LibARat LibBoxBound

theorem lucas_norm (K x y : Int) (j : Nat) :
    ∃ u v, 2 * u + v = lucas (2 * x + y) (N K x y) j ∧ N K u v = powI (N K x y) j := by
  generalize hw : pw K (x, y) j = w
  obtain ⟨u, v⟩ := w
  refine ⟨u, v, ?_, ?_⟩
  · have h := T_int K x y j
    have hc : pw K (cj (x, y)) j = cj (u, v) := by rw [← cj_pw, hw]
    rw [hw, hc] at h
    have := congrArg Prod.fst h
    refine Eq.trans ?_ this
    show 2 * u + v = u + (u + v); lib_int
  · have h := norm_pw K (x, y) j
    rw [hw] at h
    exact h

/-- **Exact Ramanujan identity for ψ^j.** -/
theorem aJ_weil (k e j : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    ∃ v, (aJ k e j p).1 * (aJ k e j p).1 + ((e + 1 : Nat) : Int) * (v * v) = 4 * powI (p : Int) j := by
  obtain ⟨u, v, htr, hnm⟩ := lucas_norm ((k + 2 : Nat) : Int) x y j
  refine ⟨v, ?_⟩
  rw [aJ_split k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ, ← hxy, ← htr, ← hnm, four_norm, hK]

/-- **Sym² splitting.** -/
theorem aZ_sym2 (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    aZ k e p * aZ k e p = (aJ k e 2 p).1 + 2 * (p : Int) ∧
    aZ k e p * (aJ k e 2 p).1 = (aJ k e 3 p).1 + (p : Int) * aZ k e p := by
  have ea : aZ k e p = (aJ k e 1 p).1 := by
    rw [aJ_split k e 1 h1 hp hn hpm hK hP hp1 hpd x y hxy hπ]
    exact congrArg Prod.fst (a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ)
  have m1 := aJ_mul k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ 0 1
  have m2 := aJ_mul k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ 1 1
  have a0 : (aJ k e 0 p).1 = 2 := by rw [aJ_split k e 0 h1 hp hn hpm hK hP hp1 hpd x y hxy hπ]; rfl
  rw [a0] at m1
  rw [ea]
  constructor
  · refine m1.trans ?_
    show _ + (p : Int) * 1 * 2 = _
    generalize (aJ k e (0 + 1 + 1) p).1 = A
    lib_int
  · refine m2.trans ?_
    show _ + (p : Int) * 1 * _ = _
    generalize (aJ k e (1 + 1 + 1) p).1 = A
    generalize (aJ k e 1 p).1 = B
    lib_int

end LibAJWeil

#print axioms LibAJWeil.lucas_norm
#print axioms LibAJWeil.aJ_weil
#print axioms LibAJWeil.aZ_sym2
