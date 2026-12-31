/-
  lib/AFrobCong.lean — T46 shared library (G2580–G2581, for agent1 (Frobenius congruences of CM forms)):
    lucas_cong      j ≥ 1:  p ∣ W_j(t, p) − t^j
    v_cong          p ∣ V_m(t, p) − t^m
    aZ_pow_cong     split p:  p ∣ aZ(p^m) − aZ(p)^m
    aJ_cong         split p, j ≥ 1:  p ∣ aJ_j(p) − aZ(p)^j
    symO_cong       split p:  p ∣ gOf_r(p) − aZ(p)^{2r+1}     (odd Sym^n coefficient at p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymNG

namespace LibAFrobCong
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASymNG LibDirConv LibDirConvPow LibAJMult2 LibAMult

theorem lucas_cong_pair (t p : Int) : ∀ j, IDv p (lucas t p (j + 1) - powZ t (j + 1)) ∧ IDv p (lucas t p (j + 2) - powZ t (j + 2))
  | 0 => ⟨⟨0, by show t - t * 1 = p * 0; lib_int⟩, ⟨-2, by show t * t - p * 2 - t * (t * 1) = p * -2; lib_int⟩⟩
  | j + 1 => by
    obtain ⟨_, ⟨a, ha⟩⟩ := lucas_cong_pair t p j
    obtain ⟨⟨b, hb⟩, _⟩ := lucas_cong_pair t p j
    refine ⟨⟨a, ha⟩, ⟨t * a - lucas t p (j + 1), ?_⟩⟩
    show t * lucas t p (j + 2) - p * lucas t p (j + 1) - t * powZ t (j + 2) = _
    have e1 : lucas t p (j + 2) = powZ t (j + 2) + p * a := by rw [← ha]; lib_int
    rw [e1]
    generalize powZ t (j + 2) = P
    generalize lucas t p (j + 1) = L
    lib_int

theorem lucas_cong (t p : Int) (j : Nat) : IDv p (lucas t p (j + 1) - powZ t (j + 1)) := (lucas_cong_pair t p j).1

theorem v_cong_pair (t p : Int) : ∀ m, IDv p (V t p m - powZ t m) ∧ IDv p (V t p (m + 1) - powZ t (m + 1))
  | 0 => ⟨⟨0, by show (1 : Int) - 1 = p * 0; lib_int⟩, ⟨0, by show t - t * 1 = p * 0; lib_int⟩⟩
  | m + 1 => by
    obtain ⟨_, ⟨a, ha⟩⟩ := v_cong_pair t p m
    refine ⟨⟨a, ha⟩, ⟨t * a - V t p m, ?_⟩⟩
    show t * V t p (m + 1) - p * V t p m - t * powZ t (m + 1) = _
    have e1 : V t p (m + 1) = powZ t (m + 1) + p * a := by rw [← ha]; lib_int
    rw [e1]
    generalize powZ t (m + 1) = P
    generalize V t p m = W
    lib_int

theorem v_cong (t p : Int) (m : Nat) : IDv p (V t p m - powZ t m) := (v_cong_pair t p m).1

/-- **aZ(p^m) ≡ aZ(p)^m (mod p).** -/
theorem aZ_pow_cong (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    IDv (p : Int) (aZ k e (pN p m) - powZ (aZ k e p) m) := by
  rw [aZ_pow k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m]
  exact v_cong _ _ m

/-- **aJ_j(p) ≡ aZ(p)^j (mod p).** -/
theorem aJ_cong (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (j : Nat) :
    IDv (p : Int) ((aJ k e (j + 1) p).1 - powZ (aZ k e p) (j + 1)) := by
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ)
  rw [aJ_split k e (j + 1) h1 hp hn hpm hK hP hp1 hpd x y hxy hπ, ea]
  exact lucas_cong _ _ j

theorem ser0 (k e : Nat) (h1 : 1 < e + 1) (hn : negT (e + 1) = true) (p : Nat) (c : Int) (j : Nat) :
    powZ c 0 * (aJ k e j (pN p 0)).1 = 1 := by
  show 1 * (aJ k e j 1).1 = 1
  rw [aJ_one' k e j h1 hn]; rfl

theorem prodS0 (k e : Nat) (h1 : 1 < e + 1) (hn : negT (e + 1) = true) (p : Nat) (T : Int) :
    ∀ r c, LibASymNL.prodS (LibASymNL.compsO k e p T c r) 0 = 1
  | 0, c => by
    show (powZ c 0 * (aJ k e 1 (pN p 0)).1) * 1 = 1
    rw [ser0 k e h1 hn]; rfl
  | r + 1, c => by
    show (powZ c 0 * (aJ k e _ (pN p 0)).1) * LibASymNL.prodS (LibASymNL.compsO k e p T (c * (p : Int)) r) 0 = 1
    rw [ser0 k e h1 hn, prodS0 k e h1 hn p T r]; rfl

theorem cv1 (f g : Nat → Int) : cv intR f g 1 = f 0 * g 1 + f 1 * g 0 := rfl

theorem ser1 (k e : Nat) (p : Nat) (c : Int) (j : Nat) :
    powZ c 1 * (aJ k e j (pN p 1)).1 = c * (aJ k e j p).1 := by
  show c * 1 * (aJ k e j (p * 1)).1 = _
  rw [Nat.mul_one]
  generalize (aJ k e j p).1 = A
  lib_int

/-- **All but the top component are divisible by p at the first coefficient.** -/
theorem prodS1_dvd (k e : Nat) (h1 : 1 < e + 1) (hn : negT (e + 1) = true) (p : Nat) (T : Int) :
    ∀ r c, IDv (p : Int) c → IDv (p : Int) (LibASymNL.prodS (LibASymNL.compsO k e p T c r) 1)
  | 0, c, ⟨a, ha⟩ => by
    refine ⟨a * (aJ k e 1 p).1, ?_⟩
    show (powZ c 0 * (aJ k e 1 (pN p 0)).1) * 0 + (powZ c 1 * (aJ k e 1 (pN p 1)).1) * 1 = _
    rw [ser0 k e h1 hn, ser1, ha]
    generalize (aJ k e 1 p).1 = A
    lib_int
  | r + 1, c, ⟨a, ha⟩ => by
    obtain ⟨b, hb⟩ := prodS1_dvd k e h1 hn p T r (c * (p : Int)) ⟨c, by lib_int⟩
    refine ⟨b + a * (aJ k e (2 * (r + 1) + 1) p).1, ?_⟩
    show (powZ c 0 * (aJ k e _ (pN p 0)).1) * LibASymNL.prodS (LibASymNL.compsO k e p T (c * (p : Int)) r) 1 +
      (powZ c 1 * (aJ k e _ (pN p 1)).1) * LibASymNL.prodS (LibASymNL.compsO k e p T (c * (p : Int)) r) 0 = _
    rw [ser0 k e h1 hn, ser1, prodS0 k e h1 hn p T r, hb, ha]
    generalize (aJ k e (2 * (r + 1) + 1) p).1 = A
    lib_int

/-- **The odd Sym^n coefficient at p is ≡ aZ(p)^n (mod p).** -/
theorem symO_cong (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (r : Nat) :
    IDv (p : Int) (gOf k e 0 r p - powZ (aZ k e p) (2 * r + 1)) := by
  have hg : gOf k e 0 r p = LibASymNL.prodS (LibASymNL.compsO k e p (2 * x + y) 1 r) 1 := by
    have h := gOf_split_pow k e hpP (2 * x + y) r 0 1 rfl 1
    rw [show p ^ 1 = p from LibDirMobius.pow1 p] at h
    exact h
  rw [hg]
  obtain ⟨c0, hc0⟩ := aJ_cong k e h1 hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ (2 * r)
  cases r with
  | zero =>
    refine ⟨c0, ?_⟩
    show (powZ 1 0 * (aJ k e 1 (pN p 0)).1) * 0 + (powZ 1 1 * (aJ k e 1 (pN p 1)).1) * 1 - powZ (aZ k e p) (2 * 0 + 1) = _
    rw [ser0 k e h1 hn, ser1, ← hc0]
    generalize (aJ k e (2 * 0 + 1) p).1 = A
    generalize powZ (aZ k e p) (2 * 0 + 1) = B
    show 1 * 0 + 1 * A * 1 - B = A - B
    lib_int
  | succ r =>
    obtain ⟨b, hb⟩ := prodS1_dvd k e h1 hn p (2 * x + y) r (1 * (p : Int)) ⟨1, by lib_int⟩
    refine ⟨b + c0, ?_⟩
    show (powZ 1 0 * (aJ k e _ (pN p 0)).1) * LibASymNL.prodS (LibASymNL.compsO k e p (2 * x + y) (1 * (p : Int)) r) 1 +
      (powZ 1 1 * (aJ k e _ (pN p 1)).1) * LibASymNL.prodS (LibASymNL.compsO k e p (2 * x + y) (1 * (p : Int)) r) 0
      - powZ (aZ k e p) (2 * (r + 1) + 1) = _
    rw [ser0 k e h1 hn, ser1, prodS0 k e h1 hn p (2 * x + y) r, hb]
    have hc0' : (aJ k e (2 * (r + 1) + 1) p).1 = powZ (aZ k e p) (2 * (r + 1) + 1) + (p : Int) * c0 := by
      rw [show 2 * (r + 1) + 1 = 2 * (r + 1) + 1 from rfl] at hc0
      rw [← hc0]; lib_int
    rw [hc0']
    generalize powZ (aZ k e p) (2 * (r + 1) + 1) = B
    lib_int

end LibAFrobCong

#print axioms LibAFrobCong.lucas_cong
#print axioms LibAFrobCong.v_cong
#print axioms LibAFrobCong.aZ_pow_cong
#print axioms LibAFrobCong.aJ_cong
#print axioms LibAFrobCong.prodS1_dvd
#print axioms LibAFrobCong.symO_cong

#print axioms LibAFrobCong.lucas_cong_pair
#print axioms LibAFrobCong.v_cong_pair
#print axioms LibAFrobCong.ser0
#print axioms LibAFrobCong.prodS0
#print axioms LibAFrobCong.cv1
#print axioms LibAFrobCong.ser1
