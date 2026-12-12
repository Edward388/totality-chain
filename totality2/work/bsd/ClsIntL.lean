/-
  bsd/ClsIntL.lean — T39 (goal G289f-4h-5b): the descent class of an integral point of E_n is supported on a prime
  list ps = 2 :: qs (bsd/ClsInt is the case n = 42486, ps = [2, 3, 73, 97]). For a natural N with N² ∣ ∏ p²
  (product over ps) and X, Z with u·X + v·Z = 1, Y² = X·(X − NZ²)(X + NZ²):
    primeOK, prime_of_ok   primality of p by a divisor table (rfl at each instance)
    okL, prodSq            every entry of ps is a positive prime; ∏_{p ∈ ps} p²
    bitsL                  g ∣ ∏ p²  ⇒  g = prodL ps bs · M²
    bits2L                 g ∣ 2·∏ p² (ps = 2 :: qs)  ⇒  g = prodL ps bs · M²
    cls_of_pmL             A = ±g·u², g = prodL ps bs · M²  ⇒  A = clsL s ps bs · U²
    cls_XL, cls_XmL        X = clsL s ps bs · U²  and  X − NZ² = clsL s′ ps bs′ · V²
  Lean 4 core plus bsd/ClsInt, bsd/SqUniqueL.
-/
import bsd.ClsInt
import bsd.SqUniqueL

namespace ClsIntL
open LibGcd LibInt SqRes Res97b DivBits SqUniqueL ClsInt

def primeOK (p : Nat) : Bool := allBelow (fun k => imp (Nat.beq (p % k) 0) (Nat.beq k 1 || Nat.beq k p)) (p + 1)

theorem prime_of_ok {p : Nat} (hp0 : 0 < p) (h : primeOK p = true) : ∀ d, d ∣ p → d = 1 ∨ d = p := fun d hd => by
  have h' : (Nat.beq d 1 || Nat.beq d p) = true := dvd_tab p hp0 (fun k => Nat.beq k 1 || Nat.beq k p) h d hd
  cases SqRes.or_cases h' with
  | inl h1 => exact Or.inl (LibMod.beq_true h1)
  | inr h2 => exact Or.inr (LibMod.beq_true h2)

def okL : List Nat → Bool
  | [] => true
  | 0 :: _ => false
  | (p + 1) :: ps => primeOK (p + 1) && okL ps

def prodSq : List Nat → Nat
  | [] => 1
  | p :: ps => p * (p * prodSq ps)

theorem fb_nat (p : Nat) : ∀ b : Bool, SqClass.fb (Int.ofNat p) b = Int.ofNat (fbN p b)
  | true => rfl
  | false => rfl

theorem dvd_trans' {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨k1, e1⟩ := h1
  obtain ⟨k2, e2⟩ := h2
  exact ⟨k1 * k2, by rw [e2, e1]; lib_nat⟩

/-- a natural divisor of ∏ p² is a class times a square -/
theorem bitsL : ∀ (ps : List Nat), okL ps = true → ∀ g : Nat, g ∣ prodSq ps →
    ∃ bs : List Bool, bs.length = ps.length ∧ ∃ M : Int, Int.ofNat g = prodL ps bs * (M * M)
  | [], _, g, h => ⟨[], rfl, 1, by rw [dvd_one' h]; show Int.ofNat 1 = 1 * (1 * 1); rfl⟩
  | 0 :: _, hk, _, _ => by
    have h : false = true := hk
    exact Bool.noConfusion h
  | (p + 1) :: ps, hk, g, h => by
    have hk1 : primeOK (p + 1) = true := and_l hk
    have hk2 : okL ps = true := and_r hk
    obtain ⟨a, g1, m, e, h1⟩ := split_p2 (prime_of_ok (Nat.succ_pos p) hk1) (Nat.succ_pos p) h
    obtain ⟨bs, hl, M, hM⟩ := bitsL ps hk2 g1 h1
    refine ⟨a :: bs, congrArg Nat.succ hl, M * Int.ofNat m, ?_⟩
    show Int.ofNat g = SqClass.fb (Int.ofNat (p + 1)) a * prodL ps bs * (M * Int.ofNat m * (M * Int.ofNat m))
    rw [e, fb_nat]
    calc Int.ofNat (fbN (p + 1) a * g1 * (m * m))
        = Int.ofNat (fbN (p + 1) a) * Int.ofNat g1 * (Int.ofNat m * Int.ofNat m) := by lib_int
      _ = Int.ofNat (fbN (p + 1) a) * (prodL ps bs * (M * M)) * (Int.ofNat m * Int.ofNat m) := by rw [hM]
      _ = Int.ofNat (fbN (p + 1) a) * prodL ps bs * (M * Int.ofNat m * (M * Int.ofNat m)) := by lib_int

/-- a natural divisor of 2·∏ p² (2 first in the list) is a class times a square -/
theorem bits2L (qs : List Nat) (hk : okL (2 :: qs) = true) (g : Nat) (h : g ∣ 2 * prodSq (2 :: qs)) :
    ∃ bs : List Bool, bs.length = (2 :: qs).length ∧ ∃ M : Int, Int.ofNat g = prodL (2 :: qs) bs * (M * M) := by
  obtain ⟨a0, g0, e0, h0⟩ := split_p1 prime2 (Nat.succ_pos 1) h
  obtain ⟨bs, hl, M, hM⟩ := bitsL (2 :: qs) hk g0 h0
  cases bs with
  | nil => exact absurd hl (fun e => Nat.noConfusion e)
  | cons b bs' =>
    refine ⟨xor a0 b :: bs', hl, M * SqClass.fb 2 (a0 && b), ?_⟩
    rw [e0]
    have e5 : Int.ofNat (fbN 2 a0 * g0) = SqClass.fb 2 a0 * Int.ofNat g0 := by rw [fb2]; lib_int
    rw [e5, hM]
    show SqClass.fb 2 a0 * (SqClass.fb 2 b * prodL qs bs' * (M * M))
      = SqClass.fb 2 (xor a0 b) * prodL qs bs' * (M * SqClass.fb 2 (a0 && b) * (M * SqClass.fb 2 (a0 && b)))
    have f := SqClass.fb_mul 2 a0 b
    calc SqClass.fb 2 a0 * (SqClass.fb 2 b * prodL qs bs' * (M * M))
        = (SqClass.fb 2 a0 * SqClass.fb 2 b) * prodL qs bs' * (M * M) := by lib_int
      _ = SqClass.fb 2 (xor a0 b) * (SqClass.fb 2 (a0 && b) * SqClass.fb 2 (a0 && b)) * prodL qs bs' * (M * M) := by
          rw [f]
      _ = SqClass.fb 2 (xor a0 b) * prodL qs bs' * (M * SqClass.fb 2 (a0 && b) * (M * SqClass.fb 2 (a0 && b))) := by
          lib_int

/-- from A = ±g·u² and g = prodL·M²: A = clsL·U² -/
theorem cls_of_pmL {A : Int} {g u : Nat} (ps : List Nat) (bs : List Bool) {M : Int} (hA : PM A (g * (u * u)))
    (hg : Int.ofNat g = prodL ps bs * (M * M)) :
    ∃ s : Bool, ∃ U : Int, A = clsL s ps bs * (U * U) := by
  cases hA with
  | inl e =>
    refine ⟨false, M * Int.ofNat u, ?_⟩
    rw [e, show Int.ofNat (g * (u * u)) = Int.ofNat g * (Int.ofNat u * Int.ofNat u) by lib_int, hg]
    show prodL ps bs * (M * M) * (Int.ofNat u * Int.ofNat u) = 1 * prodL ps bs * (M * Int.ofNat u * (M * Int.ofNat u))
    lib_int
  | inr e =>
    refine ⟨true, M * Int.ofNat u, ?_⟩
    rw [e, show Int.ofNat (g * (u * u)) = Int.ofNat g * (Int.ofNat u * Int.ofNat u) by lib_int, hg]
    show -(prodL ps bs * (M * M) * (Int.ofNat u * Int.ofNat u)) = -1 * prodL ps bs * (M * Int.ofNat u * (M * Int.ofNat u))
    lib_int

theorem nn_eq (N : Nat) (Z : Int) :
    Int.ofNat N * Int.ofNat N * (Z * Z * Z * Z) = Int.ofNat (N * N) * (Z * Z * Z * Z) := by lib_int

theorem nn2_eq (N : Nat) (Z : Int) :
    2 * Int.ofNat N * Int.ofNat N * (Z * Z * Z * Z) = Int.ofNat (2 * (N * N)) * (Z * Z * Z * Z) := by lib_int

/-- **The class of X, prime-list version.** -/
theorem cls_XL (ps : List Nat) (hk : okL ps = true) (N : Nat) (hN : N * N ∣ prodSq ps) (X Z Y u v : Int)
    (huv : u * X + v * Z = 1)
    (h : Y * Y = X * ((X - Int.ofNat N * (Z * Z)) * (X + Int.ofNat N * (Z * Z)))) :
    ∃ s : Bool, ∃ bs : List Bool, bs.length = ps.length ∧ ∃ U : Int, X = clsL s ps bs * (U * U) := by
  obtain ⟨xa, hx⟩ := pm_exists X
  obtain ⟨bb, hb⟩ := pm_exists ((X - Int.ofNat N * (Z * Z)) * (X + Int.ofNat N * (Z * Z)))
  obtain ⟨yn, hy⟩ := pm_exists Y
  obtain ⟨zn, hz⟩ := pm_exists Z
  obtain ⟨g, u1, w1, hag, hbg⟩ := sq_split xa bb yn (pm_nat_sq hx hb hy h.symm)
  have hgX : IDv (Int.ofNat g) X := pm_dvd hx ⟨u1 * u1, hag⟩
  have hgB : IDv (Int.ofNat g) ((X - Int.ofNat N * (Z * Z)) * (X + Int.ofNat N * (Z * Z))) := pm_dvd hb ⟨w1 * w1, hbg⟩
  have hgN := idv_lin hgX hgB X (-1)
  rw [gid1, nn_eq, z4_nat hz] at hgN
  have hcop := cop_Z huv hgX (fun _ h1 _ => h1) hz
  have hg0 := dvd_of_z4 hcop (idv_nat hgN)
  obtain ⟨bs, hl, M, hM⟩ := bitsL ps hk g (dvd_trans' hg0 hN)
  rw [hag] at hx
  obtain ⟨s, U, hU⟩ := cls_of_pmL ps bs hx hM
  exact ⟨s, bs, hl, U, hU⟩

/-- **The class of X − NZ², prime-list version (2 first).** -/
theorem cls_XmL (qs : List Nat) (hk : okL (2 :: qs) = true) (N : Nat) (hN : N * N ∣ prodSq (2 :: qs))
    (X Z Y u v : Int) (huv : u * X + v * Z = 1)
    (h : Y * Y = X * ((X - Int.ofNat N * (Z * Z)) * (X + Int.ofNat N * (Z * Z)))) :
    ∃ s : Bool, ∃ bs : List Bool, bs.length = (2 :: qs).length ∧ ∃ U : Int,
      X - Int.ofNat N * (Z * Z) = clsL s (2 :: qs) bs * (U * U) := by
  obtain ⟨xa, hx⟩ := pm_exists (X - Int.ofNat N * (Z * Z))
  obtain ⟨bb, hb⟩ := pm_exists (X * (X + Int.ofNat N * (Z * Z)))
  obtain ⟨yn, hy⟩ := pm_exists Y
  obtain ⟨zn, hz⟩ := pm_exists Z
  have hAB : (X - Int.ofNat N * (Z * Z)) * (X * (X + Int.ofNat N * (Z * Z))) = Y * Y := gid4 (Int.ofNat N) X Z Y h
  obtain ⟨g, u1, w1, hag, hbg⟩ := sq_split xa bb yn (pm_nat_sq hx hb hy hAB)
  have hgA : IDv (Int.ofNat g) (X - Int.ofNat N * (Z * Z)) := pm_dvd hx ⟨u1 * u1, hag⟩
  have hgB : IDv (Int.ofNat g) (X * (X + Int.ofNat N * (Z * Z))) := pm_dvd hb ⟨w1 * w1, hbg⟩
  have hgN := idv_lin hgB hgA 1 (-(X + 2 * Int.ofNat N * (Z * Z)))
  rw [gid2, nn2_eq, z4_nat hz] at hgN
  have hGX : ∀ d : Int, IDv d (X - Int.ofNat N * (Z * Z)) → IDv d Z → IDv d X := fun d h1 h2 => by
    have h3 := idv_lin h1 h2 1 (Int.ofNat N * Z)
    rw [gid3] at h3
    exact h3
  have hcop := cop_Z huv hgA hGX hz
  have hg0 := dvd_of_z4 hcop (idv_nat hgN)
  have hN2 : 2 * (N * N) ∣ 2 * prodSq (2 :: qs) := by
    obtain ⟨k, hk'⟩ := hN
    exact ⟨k, by rw [hk']; lib_nat⟩
  obtain ⟨bs, hl, M, hM⟩ := bits2L qs hk g (dvd_trans' hg0 hN2)
  rw [hag] at hx
  obtain ⟨s, U, hU⟩ := cls_of_pmL (2 :: qs) bs hx hM
  exact ⟨s, bs, hl, U, hU⟩

end ClsIntL

#print axioms ClsIntL.prime_of_ok
#print axioms ClsIntL.fb_nat
#print axioms ClsIntL.dvd_trans'
#print axioms ClsIntL.bitsL
#print axioms ClsIntL.bits2L
#print axioms ClsIntL.cls_of_pmL
#print axioms ClsIntL.nn_eq
#print axioms ClsIntL.nn2_eq
#print axioms ClsIntL.cls_XL
#print axioms ClsIntL.cls_XmL
