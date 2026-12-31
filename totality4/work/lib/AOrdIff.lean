/-
  lib/AOrdIff.lean — T46 shared library (G2590–G2592, for agent1 (ordinary ⇔ split; nonvanishing of prime power coefficients)):
    ord_iff           p prime ≠ d (class number one):  p ∤ aZ(p)  ↔  p splits (∃ π, N π = p)
    split_ne_zero     split p:  aZ(p^m) ≠ 0
    powZ_ne_zero      a ≠ 0 ⇒ a^i ≠ 0
    inert_even_ne_zero   inert q (aZ(q²) = −q):  aZ(q^{2i}) = (−q)^i ≠ 0,  aZ(q^{2i+1}) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymCoef
import lib.ASym3Q

namespace LibAOrdIff
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibARat
  LibAVPoly LibAWeil LibFactorStrict LibAPn LibNormSplit LibAOrd LibASymCoef LibInertA LibASym3Q

/-- **Ordinary ⇔ split.** -/
theorem ord_iff (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) :
    (¬ IDv (p : Int) (aZ k e p)) ↔ ∃ π : Int × Int, Nm ((k + 2 : Nat) : Int) π = (p : Int) := by
  constructor
  · intro hnd
    cases hDich p hpP with
    | inl hs => exact hs
    | inr hI => exact absurd ⟨0, by rw [aZ_inert k e p hpP.1 hI]; lib_int⟩ hnd
  · intro ⟨π, hπ⟩
    obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1 hp hn hpm _ hK hpP.2 hpd π hπ
    obtain ⟨x, y⟩ := π'
    exact ordinary k e h1 hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n

/-- **aZ(p^m) ≠ 0 at a split prime.** -/
theorem split_ne_zero (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    aZ k e (pN p m) ≠ 0 := fun h0 =>
  aZ_pow_ord k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m ⟨0, by rw [h0]; lib_int⟩

theorem powZ_ne_zero {a : Int} (ha : a ≠ 0) : ∀ i, powZ a i ≠ 0
  | 0 => fun h => Int.noConfusion (show (1 : Int) = 0 from h) (fun h' => Nat.noConfusion h')
  | i + 1 => fun h => by
    have h' : a * powZ a i = 0 := h
    cases LibPrimeRepUnique.int_mul_zero h' with
    | inl h0 => exact ha h0
    | inr h0 => exact powZ_ne_zero ha i h0

theorem v0_even (q : Int) : ∀ i, V 0 q (2 * i) = powZ (-q) i ∧ V 0 q (2 * i + 1) = 0
  | 0 => ⟨rfl, rfl⟩
  | i + 1 => by
    obtain ⟨h0, h1⟩ := v0_even q i
    have e1 : 2 * (i + 1) = 2 * i + 1 + 1 := by lib_nat
    rw [e1]
    refine ⟨?_, ?_⟩
    · show 0 * V 0 q (2 * i + 1) - q * V 0 q (2 * i) = -q * powZ (-q) i
      rw [h0, h1]; generalize powZ (-q) i = P; lib_int
    · show 0 * V 0 q (2 * i + 1 + 1) - q * V 0 q (2 * i + 1) = 0
      rw [h1]; generalize V 0 q (2 * i + 1 + 1) = A; lib_int

/-- **Inert prime powers.** -/
theorem inert_even_ne_zero (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (i : Nat) :
    aZ k e (pN q (2 * i)) = powZ (-(q : Int)) i ∧ aZ k e (pN q (2 * i)) ≠ 0 ∧ aZ k e (pN q (2 * i + 1)) = 0 := by
  have hv := aZ_inert_V k e h1d hp hn hpm hK q h1 hI hqd hneg
  obtain ⟨e0, e1⟩ := v0_even (q : Int) i
  have hq0 : -(q : Int) ≠ 0 := fun h => by
    have : (q : Int) = 0 := by rw [show (q : Int) = -(-(q : Int)) by lib_int, h]; rfl
    have hq : q = 0 := Int.ofNat.inj this
    rw [hq] at h1; exact absurd h1 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, e0]
  · rw [hv, e0]; exact powZ_ne_zero hq0 i
  · rw [hv, e1]

end LibAOrdIff

#print axioms LibAOrdIff.ord_iff
#print axioms LibAOrdIff.split_ne_zero
#print axioms LibAOrdIff.powZ_ne_zero
#print axioms LibAOrdIff.inert_even_ne_zero

#print axioms LibAOrdIff.v0_even
