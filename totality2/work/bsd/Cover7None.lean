/-
  bsd/Cover7None.lean — T39 (goal G289e-5): the 2-covering C7 of E_42486 (Sha[2] candidate class (1, 97)),
      y² = 438·H1(X, Z)·H2(X, Z),   H1 = 2X² + 9XZ − 2Z²,   H2 = 9X² − 8XZ − 9Z²,
  has no point with X, Z coprime integers.
  Second descent as in bsd/Cover5None, now at 73: write H2 = ±g·u², 438·H1 = ±g·w² (g = gcd, sq_split);
  g ∣ 42486 = 73·582 (ResDiv);
    if 73 ∤ g then 73 ∣ H1 and H2 ≡ ±g·u² is a square mod 73;
    if g = 73·g′ then 73 ∣ H2 and 6·H1 ≡ ±g′·w² is a square mod 73;
  every ±divisor of 582 = 2·3·97 is a square mod 73 (table div582), and the residue tables tab7a, tab7b show that
  both cases force X ≡ Z ≡ 0 (mod 73), contradicting coprimality.
  Lean 4 core plus lib/Gcd, lib/ModN, lib/Semi and bsd/SqRes, bsd/ResDiv, bsd/DivSplit, bsd/IntDivMod.
-/
import bsd.SqRes
import bsd.ResDiv
import bsd.DivSplit
import bsd.IntDivMod

set_option maxRecDepth 100000

namespace Cover7None
open LibGcd LibInt LibBurnside Res97b SqRes

/-! ## Identities with symbolic constants (numeric facts by rfl; keeps lib_int coefficients small) -/

theorem mul3 (a b c P Q : Int) (e : a * b = c) : Q * (a * (b * P)) = c * P * Q := by
  rw [← e]; lib_int

theorem key4 (a b k P Q c d : Int) (e : a * b = -k) : -c * (a * (b * P)) + k * d * Q = k * (c * P + d * Q) := by
  have h1 : -c * (a * (b * P)) = -c * (a * b) * P := by lib_int
  rw [h1, e]; lib_int

theorem key4p (a b k P Q c d : Int) (e : a * b = k) : c * (a * (b * P)) + k * d * Q = k * (c * P + d * Q) := by
  have h1 : c * (a * (b * P)) = c * (a * b) * P := by lib_int
  rw [h1, e]; lib_int

theorem scale (a b m W : Int) (e : a * b = m) : a * (b * W) = m * W := by
  rw [← e]; lib_int

theorem lin1 (k m P G : Int) (e : k * m + P = 1) : G = k * (m * G) + P * G := by
  calc G = 1 * G := by lib_int
    _ = (k * m + P) * G := by rw [e]
    _ = k * (m * G) + P * G := by lib_int

theorem lin2 (k m P r G : Int) (e : k * m - P * r = 1) : G = k * (m * G) - P * (r * G) := by
  calc G = 1 * G := by lib_int
    _ = (k * m - P * r) * G := by rw [e]
    _ = k * (m * G) - P * (r * G) := by lib_int

/-! ## Tables -/

def row7a (x z : Nat) : Bool := imp (Nat.beq (h2_73 x z) 0) (imp (isSq 73 (s6h1_73 x z)) (Nat.beq (x + z) 0))
def row7b (x z : Nat) : Bool := imp (Nat.beq (h1_73 x z) 0) (imp (isSq 73 (h2_73 x z)) (Nat.beq (x + z) 0))

theorem tab7a_ok : allBelow (fun x => allBelow (fun z => row7a x z) 73) 73 = true := rfl
theorem tab7b_ok : allBelow (fun x => allBelow (fun z => row7b x z) 73) 73 = true := rfl

theorem prime73_ok : allBelow (fun k => imp (Nat.beq (73 % k) 0) (Nat.beq k 1 || Nat.beq k 73)) (73 + 1) = true := rfl

theorem div582_ok :
    allBelow (fun k => imp (Nat.beq (582 % k) 0) (isSq 73 (k % 73) && isSq 73 (k * 72 % 73))) (582 + 1) = true := rfl

theorem prime73 : ∀ d, d ∣ 73 → d = 1 ∨ d = 73 := fun d hd => by
  have h : (Nat.beq d 1 || Nat.beq d 73) = true :=
    dvd_tab 73 (Nat.succ_pos 72) (fun k => Nat.beq k 1 || Nat.beq k 73) prime73_ok d hd
  cases or_cases h with
  | inl h1 => exact Or.inl (LibMod.beq_true h1)
  | inr h2 => exact Or.inr (LibMod.beq_true h2)

theorem div582 (k : Nat) (hk : k ∣ 582) : isSq 73 (k % 73) = true ∧ isSq 73 (k * 72 % 73) = true := by
  have h : (isSq 73 (k % 73) && isSq 73 (k * 72 % 73)) = true :=
    dvd_tab 582 (Nat.succ_pos 581) (fun k => isSq 73 (k % 73) && isSq 73 (k * 72 % 73)) div582_ok k hk
  exact ⟨and_left h, and_right h⟩

theorem row_a (x z : Nat) (hx : x < 73) (hz : z < 73) : row7a x z = true :=
  all_below (fun z => row7a x z) 73 z
    (all_below (fun x => allBelow (fun z => row7a x z) 73) 73 x tab7a_ok hx) hz

theorem row_b (x z : Nat) (hx : x < 73) (hz : z < 73) : row7b x z = true :=
  all_below (fun z => row7b x z) 73 z
    (all_below (fun x => allBelow (fun z => row7b x z) 73) 73 x tab7b_ok hx) hz

theorem beq0 {n : Nat} (h : n = 0) : Nat.beq n 0 = true := by rw [h]; exact LibMod.beq_self 0

/-! ## Residues of the forms -/

theorem res_h2 (X Z qx qz : Int) (rx rz : Nat) (hX : X = Int.ofNat 73 * qx + Int.ofNat rx)
    (hZ : Z = Int.ofNat 73 * qz + Int.ofNat rz) :
    IDv (Int.ofNat 73) (ResDiv.H2 X Z - Int.ofNat (h2_73 rx rz)) := by
  have e : ResDiv.H2 X Z = QuadShift.Q 9 (-8) (-9) X Z := by
    show 9 * X * X - 8 * X * Z - 9 * Z * Z = (9 : Int) * X * X + (-8) * X * Z + (-9) * Z * Z
    lib_int
  rw [e, hX, hZ]
  exact quad_res 73 (Nat.succ_pos 72) 9 (-8) (-9) 0 1 1 9 65 64 rfl rfl rfl qx qz rx rz

theorem res_h1 (X Z qx qz : Int) (rx rz : Nat) (hX : X = Int.ofNat 73 * qx + Int.ofNat rx)
    (hZ : Z = Int.ofNat 73 * qz + Int.ofNat rz) :
    IDv (Int.ofNat 73) (ResDiv.H1 X Z - Int.ofNat (h1_73 rx rz)) := by
  have e : ResDiv.H1 X Z = QuadShift.Q 2 9 (-2) X Z := by
    show 2 * X * X + 9 * X * Z - 2 * Z * Z = (2 : Int) * X * X + 9 * X * Z + (-2) * Z * Z
    lib_int
  rw [e, hX, hZ]
  exact quad_res 73 (Nat.succ_pos 72) 2 9 (-2) 0 0 1 2 9 71 rfl rfl rfl qx qz rx rz

theorem res_s6h1 (X Z qx qz : Int) (rx rz : Nat) (hX : X = Int.ofNat 73 * qx + Int.ofNat rx)
    (hZ : Z = Int.ofNat 73 * qz + Int.ofNat rz) :
    IDv (Int.ofNat 73) (6 * ResDiv.H1 X Z - Int.ofNat (s6h1_73 rx rz)) := by
  have e : 6 * ResDiv.H1 X Z = QuadShift.Q 12 54 (-12) X Z := by
    show 6 * (2 * X * X + 9 * X * Z - 2 * Z * Z) = (12 : Int) * X * X + 54 * X * Z + (-12) * Z * Z
    lib_int
  rw [e, hX, hZ]
  exact quad_res 73 (Nat.succ_pos 72) 12 54 (-12) 0 0 1 12 54 61 rfl rfl rfl qx qz rx rz

/-! ## Coprimality -/

theorem not_both_zero (X Z u v qx qz : Int) (rx rz : Nat) (huv : u * X + v * Z = 1)
    (hX : X = Int.ofNat 73 * qx + Int.ofNat rx) (hZ : Z = Int.ofNat 73 * qz + Int.ofNat rz)
    (h : rx + rz = 0) : False := by
  obtain ⟨ex, ez⟩ := nat_add_zero h
  rw [ex] at hX
  rw [ez] at hZ
  have h1 : IDv (Int.ofNat 73) (Int.ofNat 1) := ⟨u * qx + v * qz, by
    have e1 : u * X + v * Z = Int.ofNat 73 * (u * qx + v * qz) := by
      rw [hX, hZ]
      show u * ((73 : Int) * qx + 0) + v * ((73 : Int) * qz + 0) = (73 : Int) * (u * qx + v * qz)
      lib_int
    exact huv.symm.trans e1⟩
  have h2 : 73 = 1 := dvd_one' (idv_nat h1)
  exact Nat.noConfusion (Nat.succ.inj (h2 : Nat.succ 72 = Nat.succ 0) : Nat.succ 71 = 0)

/-- 73 ∣ 6·H ⇒ 73 ∣ H  (H = 61·(6H) − 73·(5H)) -/
theorem idv_of_6 (H : Int) (h : IDv (Int.ofNat 73) (6 * H)) : IDv (Int.ofNat 73) H := by
  obtain ⟨c, hc⟩ := h
  have d : ∀ q : Int, 61 * (q * c) - q * (5 * H) = q * (61 * c - 5 * H) := fun q => by lib_int
  exact ⟨61 * c - 5 * H, by
    calc H = 61 * (6 * H) - Int.ofNat 73 * (5 * H) := lin2 61 6 (Int.ofNat 73) 5 H rfl
      _ = 61 * (Int.ofNat 73 * c) - Int.ofNat 73 * (5 * H) := by rw [hc]
      _ = Int.ofNat 73 * (61 * c - 5 * H) := d (Int.ofNat 73)⟩

theorem res_zero {T : Int} {r : Nat} (hr : r < 73) (h1 : IDv (Int.ofNat 73) (T - Int.ofNat r))
    (h2 : IDv (Int.ofNat 73) T) : r = 0 :=
  res_eq 73 r 0 hr (Nat.succ_pos 72) T h1 (idv_sub_zero h2)

/-! ## The covering -/

/-- **C7 : y² = 438·H1(X, Z)·H2(X, Z) has no solution with X, Z coprime** -/
theorem cover7_none (X Z y u v : Int) (huv : u * X + v * Z = 1)
    (h : y * y = 438 * ResDiv.H1 X Z * ResDiv.H2 X Z) : False := by
  have hp : 0 < 73 := Nat.succ_pos 72
  obtain ⟨qx, rx, hrx, hX⟩ := IntDivMod.int_divmod 73 hp X
  obtain ⟨qz, rz, hrz, hZ⟩ := IntDivMod.int_divmod 73 hp Z
  have r2 := res_h2 X Z qx qz rx rz hX hZ
  have r1 := res_h1 X Z qx qz rx rz hX hZ
  have r6 := res_s6h1 X Z qx qz rx rz hX hZ
  -- signs and the square split
  obtain ⟨a, ha⟩ := pm_exists (ResDiv.H2 X Z)
  obtain ⟨t, ht⟩ := pm_exists (6 * ResDiv.H1 X Z)
  obtain ⟨n, hn⟩ := pm_exists y
  have hB : PM (73 * (6 * ResDiv.H1 X Z)) (73 * t) := pm_mul (Or.inl rfl) ht
  have hAB : ResDiv.H2 X Z * (73 * (6 * ResDiv.H1 X Z)) = y * y := by
    rw [mul3 73 6 438 _ _ rfl, h]
  obtain ⟨g, u', w', hag, hbg⟩ := sq_split a (73 * t) n (pm_nat_sq ha hB hn hAB)
  -- g ∣ 42486
  have hgA : IDv (Int.ofNat g) (ResDiv.H2 X Z) := pm_dvd ha ⟨u' * u', hag⟩
  have hgB : IDv (Int.ofNat g) (73 * (6 * ResDiv.H1 X Z)) := pm_dvd hB ⟨w' * w', hbg⟩
  have hx := idv_lin hgB hgA (8 * X + 9 * Z) (438 * (9 * X - 2 * Z))
  rw [key4p 73 6 438 _ _ _ _ rfl, ResDiv.c7_res_x, scale 438 97 42486 _ rfl] at hx
  have hz := idv_lin hgB hgA (9 * X - 8 * Z) (438 * (-2 * X - 9 * Z))
  rw [key4p 73 6 438 _ _ _ _ rfl, ResDiv.c7_res_z, scale 438 97 42486 _ rfl] at hz
  have hgN : g ∣ 73 * 582 := idv_nat (ResDiv.dvd_of_cubes X Z u v (Int.ofNat g) 42486 huv hx hz)
  cases DivSplit.dvd_prime_mul prime73 hp hgN with
  | inl hg582 =>
    -- 73 ∤ g: 73 ∣ w′, so 73 ∣ H1, and H2 = ±g·u′² is a square mod 73
    have h73 : 73 ∣ g * (w' * w') := ⟨t, hbg.symm⟩
    have hw : 73 ∣ w' := by
      cases euclid_prime prime73 h73 with
      | inl h73g =>
        have h0 : 582 % 73 = 0 := ModLink.mod_of_dvd 73 hp 582 (dvd_trans' h73g hg582)
        exact Nat.noConfusion (h0 : Nat.succ 70 = 0)
      | inr h73w =>
        cases euclid_prime prime73 h73w with
        | inl h' => exact h'
        | inr h' => exact h'
    obtain ⟨w1, hw1⟩ := hw
    have et : t * 73 = (73 * (g * (w1 * w1))) * 73 := by
      rw [show t * 73 = 73 * t by lib_nat, hbg, hw1]; lib_nat
    have ht73 : IDv (Int.ofNat 73) (6 * ResDiv.H1 X Z) := pm_dvd ht ⟨g * (w1 * w1), nat_cancel hp _ _ et⟩
    have hh1 : h1_73 rx rz = 0 := res_zero (Nat.mod_lt _ hp) r1 (idv_of_6 _ ht73)
    rw [hag] at ha
    obtain ⟨S, hS⟩ := sq_of_pm 73 72 rfl _ g u' (div582 g hg582).1 (div582 g hg582).2 ha
    have hsq : isSq 73 (h2_73 rx rz) = true := isSq_of 73 hp _ S _ (Nat.mod_lt _ hp) hS r2
    have hrow := row_b rx rz hrx hrz
    exact not_both_zero X Z u v qx qz rx rz huv hX hZ
      (LibMod.beq_true (imp_mp (imp_mp hrow (beq0 hh1)) hsq))
  | inr hg73 =>
    -- g = 73·g′: 73 ∣ H2, and 6·H1 = ±g′·w′² is a square mod 73
    obtain ⟨g', hg, hg'⟩ := hg73
    have hA73 : IDv (Int.ofNat 73) (ResDiv.H2 X Z) := pm_dvd ha ⟨g' * (u' * u'), by rw [hag, hg]; lib_nat⟩
    have hh2 : h2_73 rx rz = 0 := res_zero (Nat.mod_lt _ hp) r2 hA73
    have et : t * 73 = (g' * (w' * w')) * 73 := by
      rw [show t * 73 = 73 * t by lib_nat, hbg, hg]; lib_nat
    rw [nat_cancel hp _ _ et] at ht
    obtain ⟨S, hS⟩ := sq_of_pm 73 72 rfl _ g' w' (div582 g' hg').1 (div582 g' hg').2 ht
    have hsq : isSq 73 (s6h1_73 rx rz) = true := isSq_of 73 hp _ S _ (Nat.mod_lt _ hp) hS r6
    have hrow := row_a rx rz hrx hrz
    exact not_both_zero X Z u v qx qz rx rz huv hX hZ
      (LibMod.beq_true (imp_mp (imp_mp hrow (beq0 hh2)) hsq))

end Cover7None

#print axioms Cover7None.mul3
#print axioms Cover7None.key4
#print axioms Cover7None.key4p
#print axioms Cover7None.scale
#print axioms Cover7None.lin1
#print axioms Cover7None.lin2
#print axioms Cover7None.tab7a_ok
#print axioms Cover7None.tab7b_ok
#print axioms Cover7None.prime73_ok
#print axioms Cover7None.div582_ok
#print axioms Cover7None.prime73
#print axioms Cover7None.div582
#print axioms Cover7None.row_a
#print axioms Cover7None.row_b
#print axioms Cover7None.beq0
#print axioms Cover7None.res_h2
#print axioms Cover7None.res_h1
#print axioms Cover7None.res_s6h1
#print axioms Cover7None.not_both_zero
#print axioms Cover7None.idv_of_6
#print axioms Cover7None.res_zero
#print axioms Cover7None.cover7_none
