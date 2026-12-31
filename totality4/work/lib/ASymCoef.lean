/-
  lib/ASymCoef.lean — T46 shared library (G2585–G2587, for agent1 (Sym^n coefficients at p; ordinarity of all prime powers)):
    symP, gOf_p        split p:  gOf_r(p) = Σ_{i ≤ r} p^i aJ_{2r+1−2i}(p)          (closed form, odd Sym^n)
    prodSE0, prodSE1_dvd, symE_cong   split p:  gEf_r(p) ≡ aZ(p)^{2r} (mod p)  (even Sym^n)
    not_dvd_pow, aZ_pow_ord           split p:  p ∤ aZ(p^m) for every m        (ordinary at every prime power)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFrobCong
import lib.AOrd
import lib.ASymNE
import lib.ABound

namespace LibASymCoef
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASymNL LibASymNG LibASymNE LibAFrobCong LibAOrd LibDirConv LibDirConvPow LibAJMult2 LibAMult

def symP (k e p : Nat) : Int → Nat → Int
  | c, 0 => c * (aJ k e 1 p).1
  | c, r + 1 => c * (aJ k e (2 * (r + 1) + 1) p).1 + symP k e p (c * (p : Int)) r

theorem prodS1_eq (k e : Nat) (h1 : 1 < e + 1) (hn : negT (e + 1) = true) (p : Nat) (T : Int) :
    ∀ r c, prodS (compsO k e p T c r) 1 = symP k e p c r
  | 0, c => by
    show (powZ c 0 * (aJ k e 1 (pN p 0)).1) * 0 + (powZ c 1 * (aJ k e 1 (pN p 1)).1) * 1 = c * (aJ k e 1 p).1
    rw [ser0 k e h1 hn, ser1]
    generalize c * (aJ k e 1 p).1 = A
    lib_int
  | r + 1, c => by
    show (powZ c 0 * (aJ k e _ (pN p 0)).1) * prodS (compsO k e p T (c * (p : Int)) r) 1 +
      (powZ c 1 * (aJ k e _ (pN p 1)).1) * prodS (compsO k e p T (c * (p : Int)) r) 0 = _
    rw [ser0 k e h1 hn, ser1, prodS0 k e h1 hn p T r, prodS1_eq k e h1 hn p T r]
    show _ = c * (aJ k e (2 * (r + 1) + 1) p).1 + symP k e p (c * (p : Int)) r
    generalize c * (aJ k e (2 * (r + 1) + 1) p).1 = A
    generalize symP k e p (c * (p : Int)) r = B
    lib_int

/-- **Closed form of the odd Sym^n coefficient at a split prime.** -/
theorem gOf_p (k e : Nat) (h1 : 1 < e + 1) (hn : negT (e + 1) = true) {p : Nat} (hpP : LibPrimePow.Prime p) (T : Int)
    (r : Nat) : gOf k e 0 r p = symP k e p 1 r := by
  have h := gOf_split_pow k e hpP T r 0 1 rfl 1
  rw [show p ^ 1 = p from LibDirMobius.pow1 p] at h
  rw [h, prodS1_eq k e h1 hn p T r 1]

theorem prodSE0 (k e : Nat) (h1 : 1 < e + 1) (hn : negT (e + 1) = true) (p : Nat) (T : Int) :
    ∀ r c, prodS (compsE k e p T c r) 0 = 1
  | 0, c => rfl
  | r + 1, c => by
    show (powZ c 0 * (aJ k e _ (pN p 0)).1) * prodS (compsE k e p T (c * (p : Int)) r) 0 = 1
    rw [ser0 k e h1 hn, prodSE0 k e h1 hn p T r]; rfl

theorem prodSE1_dvd (k e : Nat) (h1 : 1 < e + 1) (hn : negT (e + 1) = true) (p : Nat) (T : Int) :
    ∀ r c, IDv (p : Int) c → IDv (p : Int) (prodS (compsE k e p T c r) 1)
  | 0, c, ⟨a, ha⟩ => ⟨a, by show 1 * 0 + c * 1 * 1 = _; rw [ha]; generalize (p : Int) * a = A; lib_int⟩
  | r + 1, c, ⟨a, ha⟩ => by
    obtain ⟨b, hb⟩ := prodSE1_dvd k e h1 hn p T r (c * (p : Int)) ⟨c, by lib_int⟩
    refine ⟨b + a * (aJ k e (2 * (r + 1)) p).1, ?_⟩
    show (powZ c 0 * (aJ k e _ (pN p 0)).1) * prodS (compsE k e p T (c * (p : Int)) r) 1 +
      (powZ c 1 * (aJ k e _ (pN p 1)).1) * prodS (compsE k e p T (c * (p : Int)) r) 0 = _
    rw [ser0 k e h1 hn, ser1, prodSE0 k e h1 hn p T r, hb, ha]
    generalize (aJ k e (2 * (r + 1)) p).1 = A
    lib_int

/-- **The even Sym^n coefficient at p is ≡ aZ(p)^n (mod p).** -/
theorem symE_cong (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (r : Nat) :
    IDv (p : Int) (gEf k e 0 (r + 1) p - powZ (aZ k e p) (2 * (r + 1))) := by
  have hg : gEf k e 0 (r + 1) p = prodS (compsE k e p (2 * x + y) 1 (r + 1)) 1 := by
    have h := gEf_split_pow k e h1 hp hn hpm hK hpP hpd x y hxy hπ (2 * x + y) (r + 1) 0 1 rfl 1
    rw [show p ^ 1 = p from LibDirMobius.pow1 p] at h
    exact h
  rw [hg]
  obtain ⟨c0, hc0⟩ := aJ_cong k e h1 hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ (2 * r + 1)
  obtain ⟨b, hb⟩ := prodSE1_dvd k e h1 hn p (2 * x + y) r (1 * (p : Int)) ⟨1, by lib_int⟩
  refine ⟨b + c0, ?_⟩
  show (powZ 1 0 * (aJ k e _ (pN p 0)).1) * prodS (compsE k e p (2 * x + y) (1 * (p : Int)) r) 1 +
    (powZ 1 1 * (aJ k e _ (pN p 1)).1) * prodS (compsE k e p (2 * x + y) (1 * (p : Int)) r) 0
    - powZ (aZ k e p) (2 * (r + 1)) = _
  rw [ser0 k e h1 hn, ser1, prodSE0 k e h1 hn p (2 * x + y) r, hb]
  have e2 : 2 * (r + 1) = 2 * r + 1 + 1 := by lib_nat
  rw [e2]
  have hc0' : (aJ k e (2 * r + 1 + 1) p).1 = powZ (aZ k e p) (2 * r + 1 + 1) + (p : Int) * c0 := by
    rw [← hc0]; lib_int
  rw [hc0']
  generalize powZ (aZ k e p) (2 * r + 1 + 1) = B
  lib_int

theorem not_dvd_pow {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) {a : Nat} (ha : ¬ p ∣ a) :
    ∀ m, ¬ p ∣ a ^ m
  | 0 => fun ⟨c, hc⟩ => by
    cases c with
    | zero => rw [Nat.mul_zero] at hc; exact Nat.noConfusion hc
    | succ c =>
      have : p ≤ 1 := by
        have h' : 1 = p * (c + 1) := hc
        rw [h']; exact Nat.le_mul_of_pos_right p (Nat.succ_pos c)
      exact absurd (Nat.lt_of_lt_of_le hp1 this) (Nat.lt_irrefl 1)
  | m + 1 => fun h => by
    have h' : p ∣ a ^ m * a := h
    exact euclid_nat hP (not_dvd_pow hP hp1 ha m) ha h'

/-- **Ordinary at every prime power: p ∤ aZ(p^m).** -/
theorem aZ_pow_ord (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    ¬ IDv (p : Int) (aZ k e (pN p m)) := fun ⟨a, ha⟩ => by
  obtain ⟨b, hb⟩ := aZ_pow_cong k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m
  have hdv : IDv (p : Int) (powZ (aZ k e p) m) := ⟨a - b, by
    have e1 : powZ (aZ k e p) m = aZ k e (pN p m) - (aZ k e (pN p m) - powZ (aZ k e p) m) := by
      generalize aZ k e (pN p m) = A; generalize powZ (aZ k e p) m = B; lib_int
    rw [e1, hb, ha]; lib_int⟩
  have hnat : p ∣ (aZ k e p).natAbs ^ m := by
    have h := idv_natAbs hdv
    rw [LibABound.natAbs_powZ] at h
    exact h
  have hord := ordinary k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ
  exact not_dvd_pow hP hp1 (fun hd => hord (natAbs_idv hd)) m hnat

end LibASymCoef

#print axioms LibASymCoef.prodS1_eq
#print axioms LibASymCoef.gOf_p
#print axioms LibASymCoef.symE_cong
#print axioms LibASymCoef.not_dvd_pow
#print axioms LibASymCoef.aZ_pow_ord

#print axioms LibASymCoef.prodSE0
#print axioms LibASymCoef.prodSE1_dvd
