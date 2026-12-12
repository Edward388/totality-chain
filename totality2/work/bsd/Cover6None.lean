/-
  bsd/Cover6None.lean — T39 (goal G289e-6e): the 2-covering C6 of E_42486 (third Sha[2] candidate coset, class (−1, −6)),
      y² = −24·K1(X, Z)·K2(X, Z),   K1 = 30X² − 59XZ − 30Z²,   K2 = 59X² + 120XZ − 59Z²,
  has no point with X, Z coprime integers.
  Here 73 divides Res(K1, K2) = −7081², and modulo 73 both forms are multiples of one square:
      K2 ≡ 59·(X − 46Z)²  (mod 73),   59 a non-square mod 73.
  Write K2 = ±g·u², −24·K1 = ±g·w² (g = gcd, sq_split); g ∣ 169944 = 73·2³·3·97 (resultant identities).
    if 73 ∤ g: ±g is a square mod 73 (every ±divisor of 2³·3·97 is), so K2 is a square mod 73, X ≡ 46Z, and
      K2(46Z + 73t, Z) = 73·M2,  M2 = 1785Z² + 73(76tZ + 59t²) ≡ 33·Z² (mod 73);  73 ∣ u, so 73 ∣ M2;
    if g = 73·g′: M2 = ±g′·u² is a square mod 73;
  and 33·Z² is a square mod 73 only for 73 ∣ Z (33 is a non-square), so X ≡ Z ≡ 0 (mod 73), contradicting coprimality.
  Lean 4 core plus bsd/SqRes, bsd/ResDiv, bsd/DivSplit, bsd/DivBits, bsd/SqMod, bsd/CopReduce, bsd/IntDivMod,
  bsd/Cover5None (prime97), bsd/Cover7None (prime73, not_both_zero).
-/
import bsd.SqRes
import bsd.ResDiv
import bsd.DivSplit
import bsd.DivBits
import bsd.SqMod
import bsd.CopReduce
import bsd.QuartGen
import bsd.IntDivMod
import bsd.Cover5None
import bsd.Cover7None

set_option maxRecDepth 100000

namespace Cover6None
open LibGcd LibInt LibBurnside Res97b SqRes SqMod DivBits

def K1 (X Z : Int) : Int := 30 * X * X - 59 * X * Z - 30 * Z * Z
def K2 (X Z : Int) : Int := 59 * X * X + 120 * X * Z - 59 * Z * Z
def M2 (Z t : Int) : Int := 1785 * Z * Z + Int.ofNat 73 * (76 * t * Z + 59 * t * t)

/-! ## Identities with symbolic constants (numeric facts by rfl; keeps lib_int coefficients small) -/

theorem sq_split_gen (a b c p d f k X Z : Int) (e1 : 2 * a * k + p * d = b) (e2 : a * k * k - p * f = c) :
    a * X * X + b * X * Z + c * Z * Z = a * (X + k * Z) * (X + k * Z) + p * (d * X * Z - f * Z * Z) := by
  have h : a * (X + k * Z) * (X + k * Z) + p * (d * X * Z - f * Z * Z)
      = a * X * X + (2 * a * k + p * d) * X * Z + (a * k * k - p * f) * Z * Z := by lib_int
  rw [h, e1, e2]

theorem quad_shift (a b c s p t Z A B : Int) (e1 : a * s * s + b * s + c = p * A) (e2 : 2 * a * s + b = p * B) :
    a * (s * Z + p * t) * (s * Z + p * t) + b * (s * Z + p * t) * Z + c * Z * Z
      = p * (A * Z * Z + p * (B * t * Z + a * t * t)) := by
  have h : a * (s * Z + p * t) * (s * Z + p * t) + b * (s * Z + p * t) * Z + c * Z * Z
      = (a * s * s + b * s + c) * Z * Z + p * ((2 * a * s + b) * t * Z + p * (a * t * t)) := by lib_int
  rw [h, e1, e2]; lib_int

theorem form3 (m a b c a' b' c' X Z : Int) (ea : m * a = a') (eb : m * (-b) = b') (ec : m * (-c) = c') :
    m * (a * X * X - b * X * Z - c * Z * Z) = a' * X * X + b' * X * Z + c' * Z * Z := by
  rw [← ea, ← eb, ← ec]; lib_int

theorem cub_fin (c0 c1 c2 c3 k X Z : Int) (e0 : c0 = k) (e1 : c1 = 0) (e2 : c2 = 0) (e3 : c3 = 0) :
    c0 * (X * X * X) + c1 * (X * X * Z) + c2 * (X * Z * Z) + c3 * (Z * Z * Z) = k * (X * X * X) := by
  rw [e0, e1, e2, e3]; lib_int

theorem cub_finz (c0 c1 c2 c3 k X Z : Int) (e0 : c0 = 0) (e1 : c1 = 0) (e2 : c2 = 0) (e3 : c3 = k) :
    c0 * (X * X * X) + c1 * (X * X * Z) + c2 * (X * Z * Z) + c3 * (Z * Z * Z) = k * (Z * Z * Z) := by
  rw [e0, e1, e2, e3]; lib_int

theorem back_shift (X Z q s k p : Int) (e : s + k = p) (hL : X + k * Z = p * q + Int.ofNat 0) :
    X = s * Z + p * (q - Z) := by
  have h : X = (X + k * Z) - k * Z := by lib_int
  rw [h, hL, ← e]; lib_int

theorem cancel_m2 (A p B a t Z : Int) :
    A * Z * Z + p * (B * t * Z + a * t * t) + p * (-(B * t * Z + a * t * t)) = A * Z * Z := by lib_int

theorem lin_z (u v s p w q Z : Int) (hZ : Z = p * q + Int.ofNat 0) :
    u * (s * Z + p * w) + v * Z = p * (u * (s * q + w) + v * q) := by
  rw [hZ]; lib_int

theorem add_back (a q d f X Z : Int) :
    a + q * (-d * X * Z - f * Z * Z) + q * (d * X * Z + f * Z * Z) = a := by lib_int

theorem sub_neg3 (a b c X Z : Int) : a * X * X + b * X * Z - c * Z * Z = a * X * X + b * X * Z + -c * Z * Z := by lib_int

theorem diag3 (c Z : Int) : c * Z * Z = 0 * Z * Z + 0 * Z * Z + c * Z * Z := by lib_int

theorem diag1 (a L w : Int) (hw : w = 0) : a * L * L = a * L * L + 0 * L * w + 0 * w * w := by
  rw [hw]; lib_int

theorem pp_nat (p g u1 : Nat) : p * (p * (g * (u1 * u1))) = g * ((p * u1) * (p * u1)) := by lib_nat

theorem k1_form (X Z : Int) : -24 * K1 X Z = -720 * X * X + 1416 * X * Z + 720 * Z * Z := by
  unfold K1; exact form3 (-24) 30 59 30 (-720) 1416 720 X Z rfl rfl rfl
theorem k2_form (X Z : Int) : K2 X Z = 59 * X * X + 120 * X * Z + -59 * Z * Z := by unfold K2; exact sub_neg3 59 120 59 X Z

/-! ## Residue tables mod 73 (one variable each) -/

def l59 (l : Nat) : Nat := (59 * l * l + 0 * l * 0 + 0 * 0 * 0) % 73
def z33 (z : Nat) : Nat := (0 * z * z + 0 * z * z + 33 * z * z) % 73

def rowL (l : Nat) : Bool := imp (isSq 73 (l59 l)) (Nat.beq l 0)
def rowZ (z : Nat) : Bool := imp (isSq 73 (z33 z)) (Nat.beq z 0)

theorem tabL_ok : allBelow rowL 73 = true := rfl
theorem tabZ_ok : allBelow rowZ 73 = true := rfl

/-- K2 = 59·(X + 27Z)² + 73·(−42XZ − 590Z²) -/
theorem k2_split (X Z : Int) :
    K2 X Z = 59 * (X + 27 * Z) * (X + 27 * Z) + Int.ofNat 73 * (-42 * X * Z - 590 * Z * Z) := by
  rw [k2_form]; exact sq_split_gen 59 120 (-59) (Int.ofNat 73) (-42) 590 27 X Z rfl rfl

theorem res_L (L qL : Int) (rL : Nat) (hL : L = Int.ofNat 73 * qL + Int.ofNat rL) :
    IDv (Int.ofNat 73) (59 * L * L - Int.ofNat (l59 rL)) := by
  have e : 59 * L * L = QuadShift.Q 59 0 0 (Int.ofNat 73 * qL + Int.ofNat rL) (Int.ofNat 73 * 0 + Int.ofNat 0) := by
    rw [← hL]; exact diag1 59 L _ rfl
  rw [e]
  exact quad_res 73 (Nat.succ_pos 72) 59 0 0 0 0 0 59 0 0 rfl rfl rfl qL 0 rL 0

theorem res_Z (Z qz : Int) (rz : Nat) (hZ : Z = Int.ofNat 73 * qz + Int.ofNat rz) :
    IDv (Int.ofNat 73) (1785 * Z * Z - Int.ofNat (z33 rz)) := by
  have e : 1785 * Z * Z = QuadShift.Q 0 0 1785 Z Z := by
    exact diag3 1785 Z
  rw [e, hZ]
  exact quad_res 73 (Nat.succ_pos 72) 0 0 1785 0 0 (-24) 0 0 33 rfl rfl rfl qz qz rz rz

theorem rowL_at (l : Nat) (hl : l < 73) : rowL l = true := all_below rowL 73 l tabL_ok hl
theorem rowZ_at (z : Nat) (hz : z < 73) : rowZ z = true := all_below rowZ 73 z tabZ_ok hz

/-! ## Square classes mod 73 of the divisors -/

def P (k : Nat) : Prop := SqM (Int.ofNat 73) (Int.ofNat k) ∧ SqM (Int.ofNat 73) (-Int.ofNat k)

theorem sq73_2 : SqM (Int.ofNat 73) (Int.ofNat 2) := ⟨32, -14, rfl⟩
theorem sq73_3 : SqM (Int.ofNat 73) (Int.ofNat 3) := ⟨21, -6, rfl⟩
theorem sq73_97 : SqM (Int.ofNat 73) (Int.ofNat 97) := ⟨30, -11, rfl⟩
theorem sq73_m1 : SqM (Int.ofNat 73) (-Int.ofNat 1) := ⟨27, -10, rfl⟩

theorem P_one : P 1 := ⟨⟨1, 0, rfl⟩, sq73_m1⟩

theorem fb_sq (p : Nat) (hp : SqM (Int.ofNat 73) (Int.ofNat p)) : ∀ bit, SqM (Int.ofNat 73) (Int.ofNat (fbN p bit))
  | true => hp
  | false => ⟨1, 0, rfl⟩

theorem P_mul (k : Nat) (hk : P k) (j : Nat) (hj : SqM (Int.ofNat 73) (Int.ofNat j)) (m : Nat) :
    P (j * k * (m * m)) := by
  have e1 : Int.ofNat j * Int.ofNat k * (Int.ofNat m * Int.ofNat m) = Int.ofNat (j * k * (m * m)) := by lib_int
  have e2 : Int.ofNat j * (-Int.ofNat k) * (Int.ofNat m * Int.ofNat m) = -Int.ofNat (j * k * (m * m)) := by lib_int
  exact ⟨sqm_congr e1 (sqm_mul (sqm_mul hj hk.1) (sqm_sq _ _)),
    sqm_congr e2 (sqm_mul (sqm_mul hj hk.2) (sqm_sq _ _))⟩

theorem P_base : ∀ k, k ∣ 1 → P k := fun k hk => by rw [dvd_one' hk]; exact P_one

theorem P_split2 {p M : Nat} (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp0 : 0 < p)
    (hsq : SqM (Int.ofNat 73) (Int.ofNat p)) (hM : ∀ k, k ∣ M → P k) : ∀ k, k ∣ p * (p * M) → P k :=
  fun k hk => by
    obtain ⟨bit, g', m, e, hg'⟩ := split_p2 hp hp0 hk
    rw [e]; exact P_mul g' (hM g' hg') (fbN p bit) (fb_sq p hsq bit) m

theorem P_split1 {p M : Nat} (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp0 : 0 < p)
    (hsq : SqM (Int.ofNat 73) (Int.ofNat p)) (hM : ∀ k, k ∣ M → P k) : ∀ k, k ∣ p * M → P k :=
  fun k hk => by
    obtain ⟨bit, g', e, hg'⟩ := split_p1 hp hp0 hk
    have e2 : k = fbN p bit * g' * (1 * 1) := by rw [e]; lib_nat
    rw [e2]; exact P_mul g' (hM g' hg') (fbN p bit) (fb_sq p hsq bit) 1

/-- every divisor of 2328 = 2³·3·97 is ± a square mod 73 -/
theorem P_M0 : ∀ k, k ∣ 2 * (2 * (2 * (3 * (97 * 1)))) → P k :=
  P_split2 prime2 (Nat.succ_pos 1) sq73_2
    (P_split1 prime2 (Nat.succ_pos 1) sq73_2
      (P_split1 prime3 (Nat.succ_pos 2) sq73_3
        (P_split1 Cover5None.prime97 (Nat.succ_pos 96) sq73_97 P_base)))

theorem M0_mod : (2 * (2 * (2 * (3 * (97 * 1)))) : Nat) % 73 = 65 := rfl

/-! ## Signs -/

theorem pm_sqm {T : Int} {k s : Nat} (hT : PM T (k * (s * s))) (hk : P k) : SqM (Int.ofNat 73) T := by
  cases hT with
  | inl e =>
    have e1 : Int.ofNat k * (Int.ofNat s * Int.ofNat s) = T := by rw [e]; lib_int
    exact sqm_congr e1 (sqm_mul hk.1 (sqm_sq _ _))
  | inr e =>
    have e1 : (-Int.ofNat k) * (Int.ofNat s * Int.ofNat s) = T := by rw [e]; lib_int
    exact sqm_congr e1 (sqm_mul hk.2 (sqm_sq _ _))

theorem idv_sqm {T : Int} (h : IDv (Int.ofNat 73) T) : SqM (Int.ofNat 73) T := by
  obtain ⟨c, hc⟩ := h
  exact ⟨0, c, by rw [hc]; lib_int⟩

theorem pm_cancel73 {T M : Int} {N : Nat} (e : T = Int.ofNat 73 * M) (hT : PM T (73 * N)) : PM M N := by
  have h73 : Int.ofNat 73 ≠ 0 := CopReduce.ofNat_ne_zero (Nat.succ_pos 72)
  cases hT with
  | inl e1 =>
    left
    exact CopReduce.int_cancel h73 (e.symm.trans (e1.trans (by lib_int)))
  | inr e1 =>
    right
    exact CopReduce.int_cancel h73 (e.symm.trans (e1.trans (by lib_int)))

theorem sqm_res {T : Int} {r : Nat} (hr : r < 73) (h1 : SqM (Int.ofNat 73) T)
    (h2 : IDv (Int.ofNat 73) (T - Int.ofNat r)) : isSq 73 r = true := by
  obtain ⟨S, hS⟩ := h1
  obtain ⟨s, hs⟩ := pm_exists S
  rw [pm_sq hs] at hS
  exact isSq_of 73 (Nat.succ_pos 72) T s r hr hS h2

theorem pm_idv {T : Int} {N : Nat} (hT : PM T N) (h : IDv (Int.ofNat 73) T) : IDv (Int.ofNat 73) (Int.ofNat N) := by
  obtain ⟨c, hc⟩ := h
  cases hT with
  | inl e => exact ⟨c, by rw [← e]; exact hc⟩
  | inr e =>
    have e2 : Int.ofNat N = -T := by rw [e]; lib_int
    exact ⟨-c, by rw [e2, hc]; lib_int⟩

theorem res_zero73 {T : Int} {r : Nat} (hr : r < 73) (h1 : IDv (Int.ofNat 73) (T - Int.ofNat r))
    (h2 : IDv (Int.ofNat 73) T) : r = 0 :=
  res_eq 73 r 0 hr (Nat.succ_pos 72) T h1 (idv_sub_zero h2)

/-! ## The shift X = 46Z + 73t -/

theorem k2_shift (Z t : Int) : K2 (46 * Z + Int.ofNat 73 * t) Z = Int.ofNat 73 * M2 Z t := by
  rw [k2_form]; unfold M2
  exact quad_shift 59 120 (-59) 46 (Int.ofNat 73) t Z 1785 76 rfl rfl

/-- the last step: K2 and M2 squares mod 73 force 73 ∣ X and 73 ∣ Z -/
theorem finish (X Z u v : Int) (huv : u * X + v * Z = 1) (hK : SqM (Int.ofNat 73) (K2 X Z))
    (hM : ∀ t : Int, X = 46 * Z + Int.ofNat 73 * t → SqM (Int.ofNat 73) (M2 Z t)) : False := by
  have hp : 0 < 73 := Nat.succ_pos 72
  obtain ⟨qL, rL, hrL, hL⟩ := IntDivMod.int_divmod 73 hp (X + 27 * Z)
  obtain ⟨qz, rz, hrz, hZ⟩ := IntDivMod.int_divmod 73 hp Z
  -- 59·(X + 27Z)² is a square mod 73, so 73 ∣ X + 27Z
  have h59 : SqM (Int.ofNat 73) (59 * (X + 27 * Z) * (X + 27 * Z)) := by
    have e : K2 X Z + Int.ofNat 73 * (42 * X * Z + 590 * Z * Z) = 59 * (X + 27 * Z) * (X + 27 * Z) := by
      rw [k2_split]; exact add_back _ _ 42 590 X Z
    exact sqm_congr e (sqm_add hK)
  have hl0 : rL = 0 := LibMod.beq_true (imp_mp (rowL_at rL hrL) (sqm_res (Nat.mod_lt _ hp) h59 (res_L _ qL rL hL)))
  rw [hl0] at hL
  have ht : X = 46 * Z + Int.ofNat 73 * (qL - Z) := by
    exact back_shift X Z qL 46 27 (Int.ofNat 73) rfl hL
  have hm := hM _ ht
  have e2 : M2 Z (qL - Z) + Int.ofNat 73 * (-(76 * (qL - Z) * Z + 59 * (qL - Z) * (qL - Z))) = 1785 * Z * Z := by
    unfold M2; exact cancel_m2 1785 (Int.ofNat 73) 76 59 (qL - Z) Z
  have h1785 : SqM (Int.ofNat 73) (1785 * Z * Z) := sqm_congr e2 (sqm_add hm)
  have hz0 : rz = 0 := LibMod.beq_true (imp_mp (rowZ_at rz hrz) (sqm_res (Nat.mod_lt _ hp) h1785 (res_Z Z qz rz hZ)))
  rw [hz0] at hZ
  -- 73 ∣ u·X + v·Z = 1
  have h1 : IDv (Int.ofNat 73) (Int.ofNat 1) := ⟨u * (46 * qz + (qL - Z)) + v * qz, by
    calc Int.ofNat 1 = u * X + v * Z := huv.symm
      _ = u * (46 * Z + Int.ofNat 73 * (qL - Z)) + v * Z := by rw [← ht]
      _ = _ := lin_z u v 46 (Int.ofNat 73) (qL - Z) qz Z hZ⟩
  have h2 : 73 = 1 := dvd_one' (idv_nat h1)
  exact Nat.noConfusion (Nat.succ.inj (h2 : Nat.succ 72 = Nat.succ 0) : Nat.succ 71 = 0)

/-! ## Resultant -/

theorem res_x6 (X Z : Int) :
    (-120 * X + 59 * Z) * (-24 * K1 X Z) + (1416 * X + 720 * Z) * K2 X Z = 169944 * (X * X * X) := by
  rw [k1_form, k2_form, QuartGen.cub_lin]
  exact cub_fin _ _ _ _ 169944 X Z rfl rfl rfl rfl

theorem res_z6 (X Z : Int) :
    (59 * X + 120 * Z) * (-24 * K1 X Z) + (720 * X + -1416 * Z) * K2 X Z = 169944 * (Z * Z * Z) := by
  rw [k1_form, k2_form, QuartGen.cub_lin]
  exact cub_finz _ _ _ _ 169944 X Z rfl rfl rfl rfl

/-- g = gcd(K2, −24·K1) divides 169944 = 73·2328 for coprime X, Z -/
theorem g_dvd (X Z u v : Int) (g : Nat) (huv : u * X + v * Z = 1) (hA : IDv (Int.ofNat g) (K2 X Z))
    (hB : IDv (Int.ofNat g) (-24 * K1 X Z)) : g ∣ 73 * (2 * (2 * (2 * (3 * (97 * 1))))) := by
  have hx := idv_lin hB hA (-120 * X + 59 * Z) (1416 * X + 720 * Z)
  rw [res_x6] at hx
  have hz := idv_lin hB hA (59 * X + 120 * Z) (720 * X + -1416 * Z)
  rw [res_z6] at hz
  exact idv_nat (ResDiv.dvd_of_cubes X Z u v (Int.ofNat g) 169944 huv hx hz)

/-! ## The covering -/

/-- **C6 : y² = −24·K1(X, Z)·K2(X, Z) has no solution with X, Z coprime** -/
theorem cover6_none (X Z y u v : Int) (huv : u * X + v * Z = 1)
    (h : y * y = -24 * K1 X Z * K2 X Z) : False := by
  have hp : 0 < 73 := Nat.succ_pos 72
  obtain ⟨a, ha⟩ := pm_exists (K2 X Z)
  obtain ⟨b, hb⟩ := pm_exists (-24 * K1 X Z)
  obtain ⟨n, hn⟩ := pm_exists y
  have hAB : K2 X Z * (-24 * K1 X Z) = y * y := by rw [h]; lib_int
  obtain ⟨g, u', w', hag, hbg⟩ := sq_split a b n (pm_nat_sq ha hb hn hAB)
  have hgA : IDv (Int.ofNat g) (K2 X Z) := pm_dvd ha ⟨u' * u', hag⟩
  have hgB : IDv (Int.ofNat g) (-24 * K1 X Z) := pm_dvd hb ⟨w' * w', hbg⟩
  have hgR : g ∣ 73 * (2 * (2 * (2 * (3 * (97 * 1))))) :=
    g_dvd X Z u v g huv hgA hgB
  rw [hag] at ha
  cases DivSplit.dvd_prime_mul Cover7None.prime73 hp hgR with
  | inl hgM =>
    -- 73 ∤ g: K2 = ±g·u′² is a square mod 73, and 73 ∣ u′
    have hK2 : SqM (Int.ofNat 73) (K2 X Z) := pm_sqm ha (P_M0 g hgM)
    refine finish X Z u v huv hK2 (fun t ht => ?_)
    have eK : K2 X Z = Int.ofNat 73 * M2 Z t := by rw [ht]; exact k2_shift Z t
    have h73 : 73 ∣ g * (u' * u') := idv_nat (pm_idv ha ⟨M2 Z t, eK⟩)
    cases euclid_prime Cover7None.prime73 h73 with
    | inl h73g =>
      have h0 := ModLink.mod_of_dvd 73 hp _ (dvd_trans' h73g hgM)
      rw [M0_mod] at h0
      exact Nat.noConfusion h0
    | inr h73u =>
      have hu : 73 ∣ u' := by
        cases euclid_prime Cover7None.prime73 h73u with
        | inl h' => exact h'
        | inr h' => exact h'
      obtain ⟨u1, hu1⟩ := hu
      have ha2 : PM (K2 X Z) (73 * (73 * (g * (u1 * u1)))) := by
        rw [pp_nat 73 g u1, ← hu1]; exact ha
      exact idv_sqm (pm_dvd (pm_cancel73 eK ha2) ⟨g * (u1 * u1), rfl⟩)
  | inr h2 =>
    -- g = 73·g′, g′ ∣ 2328: M2 = ±g′·u′²
    obtain ⟨g1, e1, hg1⟩ := h2
    have ha2 : PM (K2 X Z) (73 * (g1 * (u' * u'))) := by
      rw [show 73 * (g1 * (u' * u')) = g * (u' * u') by rw [e1]; lib_nat]; exact ha
    refine finish X Z u v huv (idv_sqm (pm_dvd ha2 ⟨g1 * (u' * u'), rfl⟩)) (fun t ht => ?_)
    have eK : K2 X Z = Int.ofNat 73 * M2 Z t := by rw [ht]; exact k2_shift Z t
    exact pm_sqm (pm_cancel73 eK ha2) (P_M0 g1 hg1)

end Cover6None

#print axioms Cover6None.sq_split_gen
#print axioms Cover6None.quad_shift
#print axioms Cover6None.form3
#print axioms Cover6None.cub_fin
#print axioms Cover6None.cub_finz
#print axioms Cover6None.back_shift
#print axioms Cover6None.cancel_m2
#print axioms Cover6None.lin_z
#print axioms Cover6None.diag3
#print axioms Cover6None.diag1
#print axioms Cover6None.pp_nat
#print axioms Cover6None.add_back
#print axioms Cover6None.sub_neg3
#print axioms Cover6None.tabL_ok
#print axioms Cover6None.tabZ_ok
#print axioms Cover6None.k2_split
#print axioms Cover6None.res_L
#print axioms Cover6None.res_Z
#print axioms Cover6None.rowL_at
#print axioms Cover6None.rowZ_at
#print axioms Cover6None.sq73_2
#print axioms Cover6None.sq73_3
#print axioms Cover6None.sq73_97
#print axioms Cover6None.sq73_m1
#print axioms Cover6None.P_one
#print axioms Cover6None.fb_sq
#print axioms Cover6None.P_mul
#print axioms Cover6None.P_base
#print axioms Cover6None.P_split2
#print axioms Cover6None.P_split1
#print axioms Cover6None.P_M0
#print axioms Cover6None.M0_mod
#print axioms Cover6None.pm_sqm
#print axioms Cover6None.idv_sqm
#print axioms Cover6None.pm_cancel73
#print axioms Cover6None.sqm_res
#print axioms Cover6None.pm_idv
#print axioms Cover6None.res_zero73
#print axioms Cover6None.k2_shift
#print axioms Cover6None.k1_form
#print axioms Cover6None.k2_form
#print axioms Cover6None.res_x6
#print axioms Cover6None.res_z6
#print axioms Cover6None.g_dvd
#print axioms Cover6None.finish
#print axioms Cover6None.cover6_none
