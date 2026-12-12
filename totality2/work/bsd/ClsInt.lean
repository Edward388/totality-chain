/-
  bsd/ClsInt.lean — T39 (goal G289e-6c): the descent class of an integral point of E_n (n = 42486) is supported on
  {−1, 2, 3, 73, 97}.  For X, Z with u·X + v·Z = 1 and Y² = X·(X − nZ²)(X + nZ²):
    cls_X     X = cls(s, a, b, c, d)·U²           (g = gcd(X, (X − nZ²)(X + nZ²)) divides n²)
    cls_Xm    X − nZ² = cls(s, a, b, c, d)·U²     (g divides 2n², since X(X + nZ²) ≡ 2n²Z⁴ mod X − nZ²)
  Lean 4 core plus bsd/SqRes (sq_split, PM), bsd/DivBits (split_p1, split_p2, primes), bsd/SqClass (cls), bsd/Cover5None,
  bsd/Cover7None (prime97, prime73), lib/Gcd (gauss).
-/
import bsd.DivBits
import bsd.SqClass
import bsd.Cover5None
import bsd.Cover7None

namespace ClsInt
open LibGcd LibInt SqRes DivBits

theorem fbm1 : SqClass.fb (-1) false = 1 := rfl
theorem fb2 : ∀ b, SqClass.fb 2 b = Int.ofNat (fbN 2 b) | true => rfl | false => rfl
theorem fb3 : ∀ b, SqClass.fb 3 b = Int.ofNat (fbN 3 b) | true => rfl | false => rfl
theorem fb73 : ∀ b, SqClass.fb 73 b = Int.ofNat (fbN 73 b) | true => rfl | false => rfl
theorem fb97 : ∀ b, SqClass.fb 97 b = Int.ofNat (fbN 97 b) | true => rfl | false => rfl

/-- a natural divisor of 2²·3²·73²·97² is a class times a square -/
theorem bits_n2 (g : Nat) (h : g ∣ 2 * (2 * (3 * (3 * (73 * (73 * (97 * (97 * 1)))))))) :
    ∃ a b c d : Bool, ∃ M : Int, Int.ofNat g = SqClass.cls false a b c d * (M * M) := by
  obtain ⟨a, g1, m1, e1, h1⟩ := split_p2 prime2 (Nat.succ_pos 1) h
  obtain ⟨b, g2, m2, e2, h2⟩ := split_p2 prime3 (Nat.succ_pos 2) h1
  obtain ⟨c, g3, m3, e3, h3⟩ := split_p2 Cover7None.prime73 (Nat.succ_pos 72) h2
  obtain ⟨d, g4, m4, e4, h4⟩ := split_p2 Cover5None.prime97 (Nat.succ_pos 96) h3
  have g41 : g4 = 1 := dvd_one' h4
  refine ⟨a, b, c, d, Int.ofNat (m1 * m2 * m3 * m4), ?_⟩
  rw [e1, e2, e3, e4, g41]
  unfold SqClass.cls
  rw [fbm1, fb2, fb3, fb73, fb97]
  lib_int

theorem key_mul (A B C D E F G H M : Int) (h : A * B = C * (D * D)) :
    A * (E * B * F * G * H * (M * M)) = E * C * F * G * H * ((M * D) * (M * D)) := by
  calc A * (E * B * F * G * H * (M * M)) = (A * B) * (E * F * G * H * (M * M)) := by lib_int
    _ = C * (D * D) * (E * F * G * H * (M * M)) := by rw [h]
    _ = E * C * F * G * H * ((M * D) * (M * D)) := by lib_int

/-- a natural divisor of 2³·3²·73²·97² is a class times a square -/
theorem bits_2n2 (g : Nat) (h : g ∣ 2 * (2 * (2 * (3 * (3 * (73 * (73 * (97 * (97 * 1))))))))) :
    ∃ a b c d : Bool, ∃ M : Int, Int.ofNat g = SqClass.cls false a b c d * (M * M) := by
  obtain ⟨a0, g0, e0, h0⟩ := split_p1 prime2 (Nat.succ_pos 1) h
  obtain ⟨a, b, c, d, M, hm⟩ := bits_n2 g0 h0
  refine ⟨xor a0 a, b, c, d, M * SqClass.fb 2 (a0 && a), ?_⟩
  rw [e0]
  have e5 : Int.ofNat (fbN 2 a0 * g0) = SqClass.fb 2 a0 * Int.ofNat g0 := by rw [fb2]; lib_int
  rw [e5, hm]
  unfold SqClass.cls
  exact key_mul _ _ _ _ _ _ _ _ _ (SqClass.fb_mul 2 a0 a)

/-- coprimality with Z from u·X + v·Z = 1 -/
theorem cop_Z {X Z u v G : Int} {g zn : Nat} (huv : u * X + v * Z = 1) (hg : IDv (Int.ofNat g) G)
    (hGX : ∀ d : Int, IDv d G → IDv d Z → IDv d X) (hz : PM Z zn) : ∀ d, d ∣ g → d ∣ zn → d = 1 := by
  intro d hdg hdz
  have h1 : IDv (Int.ofNat d) G := by
    obtain ⟨k, hk⟩ := hdg; obtain ⟨c, hc⟩ := hg
    exact ⟨Int.ofNat k * c, by rw [hc, hk]; lib_int⟩
  have h2 : IDv (Int.ofNat d) Z := pm_dvd hz hdz
  have h3 := hGX _ h1 h2
  have h4 := idv_lin h3 h2 u v
  rw [huv] at h4
  exact dvd_one' (idv_nat h4)

/-- g ∣ N·z⁴ with g, z coprime ⇒ g ∣ N -/
theorem dvd_of_z4 {g N zn : Nat} (hc : ∀ d, d ∣ g → d ∣ zn → d = 1) (h : g ∣ N * zn * zn * zn * zn) : g ∣ N :=
  gauss hc (gauss hc (gauss hc (gauss hc h)))

theorem cls_neg (a b c d : Bool) : SqClass.cls true a b c d = -SqClass.cls false a b c d := by
  unfold SqClass.cls
  show (-1 : Int) * SqClass.fb 2 a * SqClass.fb 3 b * SqClass.fb 73 c * SqClass.fb 97 d
    = -(1 * SqClass.fb 2 a * SqClass.fb 3 b * SqClass.fb 73 c * SqClass.fb 97 d)
  lib_int

/-- from A = ±g·u² and g = cls·M²: A = cls′·U² -/
theorem cls_of_pm {A : Int} {g u : Nat} {a b c d : Bool} {M : Int} (hA : PM A (g * (u * u)))
    (hg : Int.ofNat g = SqClass.cls false a b c d * (M * M)) :
    ∃ s : Bool, ∃ U : Int, A = SqClass.cls s a b c d * (U * U) := by
  cases hA with
  | inl e =>
    refine ⟨false, M * Int.ofNat u, ?_⟩
    rw [e, show Int.ofNat (g * (u * u)) = Int.ofNat g * (Int.ofNat u * Int.ofNat u) by lib_int, hg]; lib_int
  | inr e =>
    refine ⟨true, M * Int.ofNat u, ?_⟩
    rw [e, show Int.ofNat (g * (u * u)) = Int.ofNat g * (Int.ofNat u * Int.ofNat u) by lib_int, hg, cls_neg]; lib_int

theorem z4_nat {Z : Int} {zn : Nat} (hz : PM Z zn) (N : Nat) :
    Int.ofNat N * (Z * Z * Z * Z) = Int.ofNat (N * zn * zn * zn * zn) := by
  have e := pm_sq hz
  calc Int.ofNat N * (Z * Z * Z * Z) = Int.ofNat N * ((Z * Z) * (Z * Z)) := by lib_int
    _ = Int.ofNat N * (Int.ofNat (zn * zn) * Int.ofNat (zn * zn)) := by rw [e]
    _ = Int.ofNat (N * zn * zn * zn * zn) := by lib_int

/-! ## Generic identities (symbolic n) -/

theorem gid1 (n X Z : Int) :
    X * X + -1 * ((X - n * (Z * Z)) * (X + n * (Z * Z))) = n * n * (Z * Z * Z * Z) := by lib_int

theorem gid2 (n X Z : Int) :
    1 * (X * (X + n * (Z * Z))) + -(X + 2 * n * (Z * Z)) * (X - n * (Z * Z)) = 2 * n * n * (Z * Z * Z * Z) := by lib_int

theorem gid3 (n X Z : Int) : 1 * (X - n * (Z * Z)) + n * Z * Z = X := by lib_int

theorem gid4 (n X Z Y : Int) (h : Y * Y = X * ((X - n * (Z * Z)) * (X + n * (Z * Z)))) :
    (X - n * (Z * Z)) * (X * (X + n * (Z * Z))) = Y * Y := by rw [h]; lib_int

/-- **The class of X.** -/
theorem cls_X (X Z Y u v : Int) (huv : u * X + v * Z = 1)
    (h : Y * Y = X * ((X - 42486 * (Z * Z)) * (X + 42486 * (Z * Z)))) :
    ∃ s a b c d : Bool, ∃ U : Int, X = SqClass.cls s a b c d * (U * U) := by
  obtain ⟨xa, hx⟩ := pm_exists X
  obtain ⟨bb, hb⟩ := pm_exists ((X - 42486 * (Z * Z)) * (X + 42486 * (Z * Z)))
  obtain ⟨yn, hy⟩ := pm_exists Y
  obtain ⟨zn, hz⟩ := pm_exists Z
  obtain ⟨g, u1, w1, hag, hbg⟩ := sq_split xa bb yn (pm_nat_sq hx hb hy h.symm)
  have hgX : IDv (Int.ofNat g) X := pm_dvd hx ⟨u1 * u1, hag⟩
  have hgB : IDv (Int.ofNat g) ((X - 42486 * (Z * Z)) * (X + 42486 * (Z * Z))) := pm_dvd hb ⟨w1 * w1, hbg⟩
  have hgN := idv_lin hgX hgB X (-1)
  rw [gid1, show (42486 * 42486 : Int) = Int.ofNat (42486 * 42486) from rfl, z4_nat hz] at hgN
  have hcop := cop_Z huv hgX (fun _ h1 _ => h1) hz
  have hg0 := dvd_of_z4 hcop (idv_nat hgN)
  have hg : g ∣ 2 * (2 * (3 * (3 * (73 * (73 * (97 * (97 * 1))))))) := hg0
  obtain ⟨a, b, c, d, M, hM⟩ := bits_n2 g hg
  rw [hag] at hx
  obtain ⟨s, U, hU⟩ := cls_of_pm hx hM
  exact ⟨s, a, b, c, d, U, hU⟩

/-- **The class of X − nZ².** -/
theorem cls_Xm (X Z Y u v : Int) (huv : u * X + v * Z = 1)
    (h : Y * Y = X * ((X - 42486 * (Z * Z)) * (X + 42486 * (Z * Z)))) :
    ∃ s a b c d : Bool, ∃ U : Int, X - 42486 * (Z * Z) = SqClass.cls s a b c d * (U * U) := by
  obtain ⟨xa, hx⟩ := pm_exists (X - 42486 * (Z * Z))
  obtain ⟨bb, hb⟩ := pm_exists (X * (X + 42486 * (Z * Z)))
  obtain ⟨yn, hy⟩ := pm_exists Y
  obtain ⟨zn, hz⟩ := pm_exists Z
  have hAB : (X - 42486 * (Z * Z)) * (X * (X + 42486 * (Z * Z))) = Y * Y := gid4 42486 X Z Y h
  obtain ⟨g, u1, w1, hag, hbg⟩ := sq_split xa bb yn (pm_nat_sq hx hb hy hAB)
  have hgA : IDv (Int.ofNat g) (X - 42486 * (Z * Z)) := pm_dvd hx ⟨u1 * u1, hag⟩
  have hgB : IDv (Int.ofNat g) (X * (X + 42486 * (Z * Z))) := pm_dvd hb ⟨w1 * w1, hbg⟩
  have hgN := idv_lin hgB hgA 1 (-(X + 2 * 42486 * (Z * Z)))
  rw [gid2, show (2 * 42486 * 42486 : Int) = Int.ofNat (2 * 42486 * 42486) from rfl, z4_nat hz] at hgN
  have hGX : ∀ d : Int, IDv d (X - 42486 * (Z * Z)) → IDv d Z → IDv d X := fun d h1 h2 => by
    have h3 := idv_lin h1 h2 1 (42486 * Z)
    rw [gid3] at h3
    exact h3
  have hcop := cop_Z huv hgA hGX hz
  have hg0 := dvd_of_z4 hcop (idv_nat hgN)
  have hg : g ∣ 2 * (2 * (2 * (3 * (3 * (73 * (73 * (97 * (97 * 1)))))))) := hg0
  obtain ⟨a, b, c, d, M, hM⟩ := bits_2n2 g hg
  rw [hag] at hx
  obtain ⟨s, U, hU⟩ := cls_of_pm hx hM
  exact ⟨s, a, b, c, d, U, hU⟩

end ClsInt

#print axioms ClsInt.fbm1
#print axioms ClsInt.fb2
#print axioms ClsInt.fb3
#print axioms ClsInt.fb73
#print axioms ClsInt.fb97
#print axioms ClsInt.key_mul
#print axioms ClsInt.bits_n2
#print axioms ClsInt.bits_2n2
#print axioms ClsInt.cop_Z
#print axioms ClsInt.dvd_of_z4
#print axioms ClsInt.gid1
#print axioms ClsInt.gid2
#print axioms ClsInt.gid3
#print axioms ClsInt.gid4
#print axioms ClsInt.cls_neg
#print axioms ClsInt.cls_of_pm
#print axioms ClsInt.z4_nat
#print axioms ClsInt.cls_X
#print axioms ClsInt.cls_Xm
