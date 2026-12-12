/-
  bsd/Cover5None.lean — T39 (goal G289e-5): the 2-covering C5 of E_42486 (Sha[2] candidate class (1, 73)),
      y² = −582·G1(X, Z)·G2(X, Z),   G1 = 3X² − 16XZ − 3Z²,   G2 = 4X² + 3XZ − 4Z²,
  has no point with X, Z coprime integers.
  Second descent: write G2 = ±g·u², −582·G1 = ±g·w² (g = gcd, sq_split); g ∣ 42486 = 97·438 (ResDiv);
    if 97 ∤ g then 97 ∣ G1 and G2 ≡ ±g·u² is a square mod 97;
    if g = 97·g′ then 97 ∣ G2 and −6·G1 ≡ ±g′·w² is a square mod 97;
  every ±divisor of 438 = 2·3·73 is a square mod 97 (table div438), and the residue tables tab5a, tab5b show that
  both cases force X ≡ Z ≡ 0 (mod 97), contradicting coprimality.
  Lean 4 core plus lib/Gcd, lib/ModN, lib/Semi and bsd/SqRes, bsd/ResDiv, bsd/DivSplit, bsd/IntDivMod.
-/
import bsd.SqRes
import bsd.ResDiv
import bsd.DivSplit
import bsd.IntDivMod

set_option maxRecDepth 100000

namespace Cover5None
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

def row5a (x z : Nat) : Bool := imp (Nat.beq (g2_97 x z) 0) (imp (isSq 97 (m6g1_97 x z)) (Nat.beq (x + z) 0))
def row5b (x z : Nat) : Bool := imp (Nat.beq (g1_97 x z) 0) (imp (isSq 97 (g2_97 x z)) (Nat.beq (x + z) 0))

theorem tab5a_ok : allBelow (fun x => allBelow (fun z => row5a x z) 97) 97 = true := rfl
theorem tab5b_ok : allBelow (fun x => allBelow (fun z => row5b x z) 97) 97 = true := rfl

theorem prime97_ok : allBelow (fun k => imp (Nat.beq (97 % k) 0) (Nat.beq k 1 || Nat.beq k 97)) (97 + 1) = true := rfl

theorem div438_ok :
    allBelow (fun k => imp (Nat.beq (438 % k) 0) (isSq 97 (k % 97) && isSq 97 (k * 96 % 97))) (438 + 1) = true := rfl

theorem prime97 : ∀ d, d ∣ 97 → d = 1 ∨ d = 97 := fun d hd => by
  have h : (Nat.beq d 1 || Nat.beq d 97) = true :=
    dvd_tab 97 (Nat.succ_pos 96) (fun k => Nat.beq k 1 || Nat.beq k 97) prime97_ok d hd
  cases or_cases h with
  | inl h1 => exact Or.inl (LibMod.beq_true h1)
  | inr h2 => exact Or.inr (LibMod.beq_true h2)

theorem div438 (k : Nat) (hk : k ∣ 438) : isSq 97 (k % 97) = true ∧ isSq 97 (k * 96 % 97) = true := by
  have h : (isSq 97 (k % 97) && isSq 97 (k * 96 % 97)) = true :=
    dvd_tab 438 (Nat.succ_pos 437) (fun k => isSq 97 (k % 97) && isSq 97 (k * 96 % 97)) div438_ok k hk
  exact ⟨and_left h, and_right h⟩

theorem row_a (x z : Nat) (hx : x < 97) (hz : z < 97) : row5a x z = true :=
  all_below (fun z => row5a x z) 97 z
    (all_below (fun x => allBelow (fun z => row5a x z) 97) 97 x tab5a_ok hx) hz

theorem row_b (x z : Nat) (hx : x < 97) (hz : z < 97) : row5b x z = true :=
  all_below (fun z => row5b x z) 97 z
    (all_below (fun x => allBelow (fun z => row5b x z) 97) 97 x tab5b_ok hx) hz

theorem beq0 {n : Nat} (h : n = 0) : Nat.beq n 0 = true := by rw [h]; exact LibMod.beq_self 0

/-! ## Residues of the forms -/

theorem res_g2 (X Z qx qz : Int) (rx rz : Nat) (hX : X = Int.ofNat 97 * qx + Int.ofNat rx)
    (hZ : Z = Int.ofNat 97 * qz + Int.ofNat rz) :
    IDv (Int.ofNat 97) (ResDiv.G2 X Z - Int.ofNat (g2_97 rx rz)) := by
  have e : ResDiv.G2 X Z = QuadShift.Q 4 3 (-4) X Z := by
    show 4 * X * X + 3 * X * Z - 4 * Z * Z = (4 : Int) * X * X + 3 * X * Z + (-4) * Z * Z
    lib_int
  rw [e, hX, hZ]
  exact quad_res 97 (Nat.succ_pos 96) 4 3 (-4) 0 0 1 4 3 93 rfl rfl rfl qx qz rx rz

theorem res_g1 (X Z qx qz : Int) (rx rz : Nat) (hX : X = Int.ofNat 97 * qx + Int.ofNat rx)
    (hZ : Z = Int.ofNat 97 * qz + Int.ofNat rz) :
    IDv (Int.ofNat 97) (ResDiv.G1 X Z - Int.ofNat (g1_97 rx rz)) := by
  have e : ResDiv.G1 X Z = QuadShift.Q 3 (-16) (-3) X Z := by
    show 3 * X * X - 16 * X * Z - 3 * Z * Z = (3 : Int) * X * X + (-16) * X * Z + (-3) * Z * Z
    lib_int
  rw [e, hX, hZ]
  exact quad_res 97 (Nat.succ_pos 96) 3 (-16) (-3) 0 1 1 3 81 94 rfl rfl rfl qx qz rx rz

theorem res_m6g1 (X Z qx qz : Int) (rx rz : Nat) (hX : X = Int.ofNat 97 * qx + Int.ofNat rx)
    (hZ : Z = Int.ofNat 97 * qz + Int.ofNat rz) :
    IDv (Int.ofNat 97) (-6 * ResDiv.G1 X Z - Int.ofNat (m6g1_97 rx rz)) := by
  have e : -6 * ResDiv.G1 X Z = QuadShift.Q (-18) 96 18 X Z := by
    show -6 * (3 * X * X - 16 * X * Z - 3 * Z * Z) = (-18 : Int) * X * X + 96 * X * Z + 18 * Z * Z
    lib_int
  rw [e, hX, hZ]
  exact quad_res 97 (Nat.succ_pos 96) (-18) 96 18 1 0 0 79 96 18 rfl rfl rfl qx qz rx rz

/-! ## Coprimality -/

theorem not_both_zero (X Z u v qx qz : Int) (rx rz : Nat) (huv : u * X + v * Z = 1)
    (hX : X = Int.ofNat 97 * qx + Int.ofNat rx) (hZ : Z = Int.ofNat 97 * qz + Int.ofNat rz)
    (h : rx + rz = 0) : False := by
  obtain ⟨ex, ez⟩ := nat_add_zero h
  rw [ex] at hX
  rw [ez] at hZ
  have h1 : IDv (Int.ofNat 97) (Int.ofNat 1) := ⟨u * qx + v * qz, by
    have e1 : u * X + v * Z = Int.ofNat 97 * (u * qx + v * qz) := by
      rw [hX, hZ]
      show u * ((97 : Int) * qx + 0) + v * ((97 : Int) * qz + 0) = (97 : Int) * (u * qx + v * qz)
      lib_int
    exact huv.symm.trans e1⟩
  have h2 : 97 = 1 := dvd_one' (idv_nat h1)
  exact Nat.noConfusion (Nat.succ.inj (h2 : Nat.succ 96 = Nat.succ 0) : Nat.succ 95 = 0)

/-- 97 ∣ −6·G ⇒ 97 ∣ G -/
theorem idv_of_m6 (G : Int) (h : IDv (Int.ofNat 97) (-6 * G)) : IDv (Int.ofNat 97) G := by
  obtain ⟨c, hc⟩ := h
  have d : ∀ q : Int, 16 * (q * c) + q * G = q * (16 * c + G) := fun q => by lib_int
  exact ⟨16 * c + G, by
    calc G = 16 * (-6 * G) + Int.ofNat 97 * G := lin1 16 (-6) (Int.ofNat 97) G rfl
      _ = 16 * (Int.ofNat 97 * c) + Int.ofNat 97 * G := by rw [hc]
      _ = Int.ofNat 97 * (16 * c + G) := d (Int.ofNat 97)⟩

theorem res_zero {T : Int} {r : Nat} (hr : r < 97) (h1 : IDv (Int.ofNat 97) (T - Int.ofNat r))
    (h2 : IDv (Int.ofNat 97) T) : r = 0 :=
  res_eq 97 r 0 hr (Nat.succ_pos 96) T h1 (idv_sub_zero h2)

/-! ## The covering -/

/-- **C5 : y² = −582·G1(X, Z)·G2(X, Z) has no solution with X, Z coprime** -/
theorem cover5_none (X Z y u v : Int) (huv : u * X + v * Z = 1)
    (h : y * y = -582 * ResDiv.G1 X Z * ResDiv.G2 X Z) : False := by
  have hp : 0 < 97 := Nat.succ_pos 96
  obtain ⟨qx, rx, hrx, hX⟩ := IntDivMod.int_divmod 97 hp X
  obtain ⟨qz, rz, hrz, hZ⟩ := IntDivMod.int_divmod 97 hp Z
  have r2 := res_g2 X Z qx qz rx rz hX hZ
  have r1 := res_g1 X Z qx qz rx rz hX hZ
  have r6 := res_m6g1 X Z qx qz rx rz hX hZ
  -- signs and the square split
  obtain ⟨a, ha⟩ := pm_exists (ResDiv.G2 X Z)
  obtain ⟨t, ht⟩ := pm_exists (-6 * ResDiv.G1 X Z)
  obtain ⟨n, hn⟩ := pm_exists y
  have hB : PM (97 * (-6 * ResDiv.G1 X Z)) (97 * t) := pm_mul (Or.inl rfl) ht
  have hAB : ResDiv.G2 X Z * (97 * (-6 * ResDiv.G1 X Z)) = y * y := by
    rw [mul3 97 (-6) (-582) _ _ rfl, h]
  obtain ⟨g, u', w', hag, hbg⟩ := sq_split a (97 * t) n (pm_nat_sq ha hB hn hAB)
  -- g ∣ 42486
  have hgA : IDv (Int.ofNat g) (ResDiv.G2 X Z) := pm_dvd ha ⟨u' * u', hag⟩
  have hgB : IDv (Int.ofNat g) (97 * (-6 * ResDiv.G1 X Z)) := pm_dvd hB ⟨w' * w', hbg⟩
  have hx := idv_lin hgB hgA (-(3 * X - 4 * Z)) (582 * (16 * X + 3 * Z))
  rw [key4 97 (-6) 582 _ _ _ _ rfl, ResDiv.c5_res_x, scale 582 73 42486 _ rfl] at hx
  have hz := idv_lin hgB hgA (-(-4 * X - 3 * Z)) (582 * (3 * X - 16 * Z))
  rw [key4 97 (-6) 582 _ _ _ _ rfl, ResDiv.c5_res_z, scale 582 73 42486 _ rfl] at hz
  have hgN : g ∣ 97 * 438 := idv_nat (ResDiv.dvd_of_cubes X Z u v (Int.ofNat g) 42486 huv hx hz)
  cases DivSplit.dvd_prime_mul prime97 hp hgN with
  | inl hg438 =>
    -- 97 ∤ g: 97 ∣ w′, so 97 ∣ G1, and G2 = ±g·u′² is a square mod 97
    have h97 : 97 ∣ g * (w' * w') := ⟨t, hbg.symm⟩
    have hw : 97 ∣ w' := by
      cases euclid_prime prime97 h97 with
      | inl h97g =>
        have h0 : 438 % 97 = 0 := ModLink.mod_of_dvd 97 hp 438 (dvd_trans' h97g hg438)
        exact Nat.noConfusion (h0 : Nat.succ 49 = 0)
      | inr h97w =>
        cases euclid_prime prime97 h97w with
        | inl h' => exact h'
        | inr h' => exact h'
    obtain ⟨w1, hw1⟩ := hw
    have et : t * 97 = (97 * (g * (w1 * w1))) * 97 := by
      rw [show t * 97 = 97 * t by lib_nat, hbg, hw1]; lib_nat
    have ht97 : IDv (Int.ofNat 97) (-6 * ResDiv.G1 X Z) := pm_dvd ht ⟨g * (w1 * w1), nat_cancel hp _ _ et⟩
    have hg1 : g1_97 rx rz = 0 := res_zero (Nat.mod_lt _ hp) r1 (idv_of_m6 _ ht97)
    rw [hag] at ha
    obtain ⟨S, hS⟩ := sq_of_pm 97 96 rfl _ g u' (div438 g hg438).1 (div438 g hg438).2 ha
    have hsq : isSq 97 (g2_97 rx rz) = true := isSq_of 97 hp _ S _ (Nat.mod_lt _ hp) hS r2
    have hrow := row_b rx rz hrx hrz
    exact not_both_zero X Z u v qx qz rx rz huv hX hZ
      (LibMod.beq_true (imp_mp (imp_mp hrow (beq0 hg1)) hsq))
  | inr hg97 =>
    -- g = 97·g′: 97 ∣ G2, and −6·G1 = ±g′·w′² is a square mod 97
    obtain ⟨g', hg, hg'⟩ := hg97
    have hA97 : IDv (Int.ofNat 97) (ResDiv.G2 X Z) := pm_dvd ha ⟨g' * (u' * u'), by rw [hag, hg]; lib_nat⟩
    have hg2 : g2_97 rx rz = 0 := res_zero (Nat.mod_lt _ hp) r2 hA97
    have et : t * 97 = (g' * (w' * w')) * 97 := by
      rw [show t * 97 = 97 * t by lib_nat, hbg, hg]; lib_nat
    rw [nat_cancel hp _ _ et] at ht
    obtain ⟨S, hS⟩ := sq_of_pm 97 96 rfl _ g' w' (div438 g' hg').1 (div438 g' hg').2 ht
    have hsq : isSq 97 (m6g1_97 rx rz) = true := isSq_of 97 hp _ S _ (Nat.mod_lt _ hp) hS r6
    have hrow := row_a rx rz hrx hrz
    exact not_both_zero X Z u v qx qz rx rz huv hX hZ
      (LibMod.beq_true (imp_mp (imp_mp hrow (beq0 hg2)) hsq))

end Cover5None

#print axioms Cover5None.mul3
#print axioms Cover5None.key4
#print axioms Cover5None.key4p
#print axioms Cover5None.scale
#print axioms Cover5None.lin1
#print axioms Cover5None.lin2
#print axioms Cover5None.tab5a_ok
#print axioms Cover5None.tab5b_ok
#print axioms Cover5None.prime97_ok
#print axioms Cover5None.div438_ok
#print axioms Cover5None.prime97
#print axioms Cover5None.div438
#print axioms Cover5None.row_a
#print axioms Cover5None.row_b
#print axioms Cover5None.beq0
#print axioms Cover5None.res_g2
#print axioms Cover5None.res_g1
#print axioms Cover5None.res_m6g1
#print axioms Cover5None.not_both_zero
#print axioms Cover5None.idv_of_m6
#print axioms Cover5None.res_zero
#print axioms Cover5None.cover5_none
