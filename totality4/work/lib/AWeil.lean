/-
  lib/AWeil.lean — T46 shared library (G2477–G2479, for agent1 T48 (Euler factors and Ramanujan bounds of CM forms)):
    powZ          integer powers
    cassini       V_{m+2} V_m − V_{m+1}² = −p^{m+1}                 (exact identity)
    v_cong        V_m = t^m + p·W                                    (V_m ≡ t^m mod p)
    aZ_cassini    aZ(p^{m+2}) aZ(p^m) − aZ(p^{m+1})² = −p^{m+1}     (p split)
    weil_strict   |aZ(p)|² < 4p                                      (p split, p ≠ d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AVPoly

namespace LibAWeil
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibARat
  LibAVPoly LibBoxBound LibNormSplit

def powZ (a : Int) : Nat → Int
  | 0 => 1
  | m + 1 => a * powZ a m

/-- **Cassini identity.** -/
theorem cassini (t p : Int) : ∀ m, V t p (m + 2) * V t p m - V t p (m + 1) * V t p (m + 1) = -powZ p (m + 1)
  | 0 => by
    show (t * t - p * 1) * 1 - t * t = -(p * 1); lib_int
  | m + 1 => by
    have ih := cassini t p m
    show (t * V t p (m + 2) - p * V t p (m + 1)) * V t p (m + 1) - V t p (m + 2) * V t p (m + 2) = -(p * powZ p (m + 1))
    have ih' : powZ p (m + 1) = -(V t p (m + 2) * V t p m - V t p (m + 1) * V t p (m + 1)) := by
      rw [ih]; lib_int
    rw [ih']
    have e : V t p (m + 2) = t * V t p (m + 1) - p * V t p m := rfl
    rw [e]
    generalize V t p (m + 1) = A
    generalize V t p m = B
    lib_int

theorem v_cong_pair (t p : Int) : ∀ m, (∃ W, V t p m = powZ t m + p * W) ∧ (∃ W, V t p (m + 1) = powZ t (m + 1) + p * W)
  | 0 => ⟨⟨0, by show (1 : Int) = 1 + p * 0; lib_int⟩, ⟨0, by show t = t * 1 + p * 0; lib_int⟩⟩
  | m + 1 => by
    obtain ⟨⟨W0, h0⟩, ⟨W1, h1⟩⟩ := v_cong_pair t p m
    refine ⟨⟨W1, h1⟩, ⟨t * W1 - powZ t m - p * W0, ?_⟩⟩
    show t * V t p (m + 1) - p * V t p m = t * (t * powZ t m) + p * (t * W1 - powZ t m - p * W0)
    rw [h1, h0]
    show t * (t * powZ t m + p * W1) - p * (powZ t m + p * W0) = _
    generalize powZ t m = P
    lib_int

/-- **V_m ≡ t^m (mod p).** -/
theorem v_cong (t p : Int) (m : Nat) : ∃ W, V t p m = powZ t m + p * W := (v_cong_pair t p m).1

/-- **Cassini for the coefficients.** -/
theorem aZ_cassini (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    aZ k e (pN p (m + 2)) * aZ k e (pN p m) - aZ k e (pN p (m + 1)) * aZ k e (pN p (m + 1)) = -powZ (p : Int) (m + 1) := by
  have hv := aZ_pow k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ
  rw [hv (m + 2), hv m, hv (m + 1)]
  exact cassini _ _ m

theorem natAbs_ne_zero : ∀ y : Int, y ≠ 0 → y.natAbs ≠ 0
  | Int.ofNat 0, h => absurd rfl h
  | Int.ofNat (n + 1), _ => Nat.succ_ne_zero' n
  | Int.negSucc n, _ => Nat.succ_ne_zero' n
where
  Nat.succ_ne_zero' (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

/-- **Strict Weil bound at a split prime.** -/
theorem weil_strict (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    (aZ k e p).natAbs * (aZ k e p).natAbs < 4 * p := by
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ)
  have h4 := four_norm_nat k x y p hxy
  rw [ea]
  -- y ≠ 0
  have hy : y.natAbs ≠ 0 := by
    apply natAbs_ne_zero
    intro hy0
    rw [hy0] at hxy
    have hx : x * x = (p : Int) := by rw [← hxy]; unfold N; lib_int
    have hxn : x.natAbs * x.natAbs = p := by
      apply Int.ofNat.inj
      have e1 : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := Int.natAbs_mul_self
      exact e1.trans hx
    cases hP x.natAbs ⟨x.natAbs, hxn.symm⟩ with
    | inl e1 =>
      rw [e1] at hxn
      rw [← hxn] at hp1; exact Nat.lt_irrefl 1 hp1
    | inr e2 =>
      rw [e2] at hxn
      have : p = 1 := Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (Nat.succ_pos 0) hp1) (hxn.trans (Nat.mul_one p).symm)
      rw [this] at hp1; exact Nat.lt_irrefl 1 hp1
  rw [h4]
  obtain ⟨v, hv⟩ : ∃ v, y.natAbs = v + 1 := ⟨y.natAbs - 1, by
    cases h : y.natAbs with
    | zero => exact absurd h hy
    | succ n => rfl⟩
  rw [hv]
  generalize (2 * x + y).natAbs = u
  show u * u < u * u + (4 * k + 7) * ((v + 1) * (v + 1))
  have : (4 * k + 7) * ((v + 1) * (v + 1)) = (4 * k + 6) * ((v + 1) * (v + 1)) + (v * (v + 1) + v) + 1 := by lib_nat
  rw [this]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.le_add_left 1 _) _)

end LibAWeil

#print axioms LibAWeil.cassini
#print axioms LibAWeil.v_cong
#print axioms LibAWeil.aZ_cassini
#print axioms LibAWeil.natAbs_ne_zero
#print axioms LibAWeil.weil_strict

#print axioms LibAWeil.v_cong_pair
