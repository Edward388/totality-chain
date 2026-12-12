/-
  lang/Euc5UBal — T49 (ℓ = 5, symbols step 5, units u1): **every unit of ℤ[ζ_5] is ±ζ^k times a product of
  (1 + ζ)^(±1)**. The descent of Euc5Bal, recording the steps u = 1 + ζ, v = u⁻¹ as a list L, gives x·ps(L) with
  5|R| ≤ T; for N(x) = 1 this forces T ≤ 2 (T² ≤ 5), so x·ps(L) is one of the ten ±ζ^k (Euc5Unit), and
  x = (x·ps(L))·ips(L).
    stp, istp, ps, ips, ps_ips, sq_le5, coords2, ubal, unit_class
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc5Unit

namespace Euc5UBal

open Euc5Form Euc5Bal

def stp : Bool → Int × Int × Int × Int
  | true => (1, 1, 0, 0)
  | false => (0, -1, 0, -1)

def istp : Bool → Int × Int × Int × Int
  | true => (0, -1, 0, -1)
  | false => (1, 1, 0, 0)

def ps : List Bool → Int × Int × Int × Int
  | [] => (Cyclo5.cyc5 LibInt.intR).one
  | b :: L => (Cyclo5.cyc5 LibInt.intR).mul (stp b) (ps L)

def ips : List Bool → Int × Int × Int × Int
  | [] => (Cyclo5.cyc5 LibInt.intR).one
  | b :: L => (Cyclo5.cyc5 LibInt.intR).mul (istp b) (ips L)

theorem stp_inv : ∀ b : Bool, (Cyclo5.cyc5 LibInt.intR).mul (stp b) (istp b) = (Cyclo5.cyc5 LibInt.intR).one
  | true => uv
  | false => vu

theorem ps_ips : ∀ L : List Bool, (Cyclo5.cyc5 LibInt.intR).mul (ps L) (ips L) = (Cyclo5.cyc5 LibInt.intR).one
  | [] => by show (Cyclo5.cyc5 LibInt.intR).mul (Cyclo5.cyc5 LibInt.intR).one (Cyclo5.cyc5 LibInt.intR).one = (Cyclo5.cyc5 LibInt.intR).one; lib_ring
  | b :: L => by
    show (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (stp b) (ps L)) ((Cyclo5.cyc5 LibInt.intR).mul (istp b) (ips L)) = (Cyclo5.cyc5 LibInt.intR).one
    rw [show (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (stp b) (ps L)) ((Cyclo5.cyc5 LibInt.intR).mul (istp b) (ips L))
        = (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (stp b) (istp b)) ((Cyclo5.cyc5 LibInt.intR).mul (ps L) (ips L)) by lib_ring, stp_inv b, ps_ips L]
    lib_ring

theorem sq_le5 (n : Nat) (h : n * n ≤ 5) : n ≤ 2 :=
  match Nat.lt_or_ge 2 n with
  | .inr h' => h'
  | .inl h' => absurd (Nat.le_trans (Nat.mul_le_mul h' h') h) (fun h9 => Nat.lt_irrefl 5
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 5) (Nat.le_add_left 6 3)) h9))

theorem coords2 : ∀ (y : Int × Int × Int × Int) (t : Nat), Tq y = Int.ofNat t →
    Int.natAbs y.1 * Int.natAbs y.1 ≤ 2 * t ∧ Int.natAbs y.2.1 * Int.natAbs y.2.1 ≤ 2 * t ∧
      Int.natAbs y.2.2.1 * Int.natAbs y.2.2.1 ≤ 2 * t ∧ Int.natAbs y.2.2.2 * Int.natAbs y.2.2.2 ≤ 2 * t
  | (a, b, c, d), t, ht =>
    match Euc5Ord.sq_nat (a - b), Euc5Ord.sq_nat (a - c), Euc5Ord.sq_nat (a - d),
      Euc5Ord.sq_nat (b - c), Euc5Ord.sq_nat (b - d), Euc5Ord.sq_nat (c - d) with
    | ⟨m1, h1⟩, ⟨m2, h2⟩, ⟨m3, h3⟩, ⟨m5, h5⟩, ⟨m6, h6⟩, ⟨m8, h8⟩ => by
      have hP : Int.ofNat (2 * t) = Int.ofNat (m1 * m1 + m2 * m2 + m3 * m3 + Int.natAbs a * Int.natAbs a + m5 * m5 + m6 * m6
          + Int.natAbs b * Int.natAbs b + m8 * m8 + Int.natAbs c * Int.natAbs c + Int.natAbs d * Int.natAbs d) := by
        show 2 * Int.ofNat t = _
        rw [← (show T5 a b c d = Int.ofNat t from ht), t5_pairs, h1, h2, h3, ← GaussEuclid.nas a, h5, h6, ← GaussEuclid.nas b, h8,
          ← GaussEuclid.nas c, ← GaussEuclid.nas d]
        all_goals exact rfl
      have S := Euc5Box.sum10 (m1 * m1) (m2 * m2) (m3 * m3) (Int.natAbs a * Int.natAbs a) (m5 * m5) (m6 * m6)
        (Int.natAbs b * Int.natAbs b) (m8 * m8) (Int.natAbs c * Int.natAbs c) (Int.natAbs d * Int.natAbs d)
      rw [← Int.ofNat.inj hP] at S
      exact S

def Good (x : Int × Int × Int × Int) : Prop :=
  ∃ (L : List Bool) (s : Nat), Tq ((Cyclo5.cyc5 LibInt.intR).mul x (ps L)) = Int.ofNat s ∧ s ≤ 2

theorem lift1 (x : Int × Int × Int × Int) (b : Bool) (h : Good ((Cyclo5.cyc5 LibInt.intR).mul x (stp b))) : Good x :=
  match h with
  | ⟨L, s, hs, hle⟩ => ⟨b :: L, s, by
      show Tq ((Cyclo5.cyc5 LibInt.intR).mul x ((Cyclo5.cyc5 LibInt.intR).mul (stp b) (ps L))) = _
      rw [show (Cyclo5.cyc5 LibInt.intR).mul x ((Cyclo5.cyc5 LibInt.intR).mul (stp b) (ps L)) = (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul x (stp b)) (ps L) by lib_ring]
      exact hs, hle⟩

theorem fin1 (x : Int × Int × Int × Int) (hN : Nq x = 1) (t r : Nat) (ht : Tq x = Int.ofNat t)
    (hr : Rq x * Rq x = Int.ofNat (r * r)) (h5 : 5 * r ≤ t) : Good x :=
  match done x t r ht hr h5 with
  | ⟨m, hm⟩ => by
    rw [hN, ht] at hm
    have e : 5 = t * t + m := Int.ofNat.inj (show Int.ofNat 5 = Int.ofNat t * Int.ofNat t + Int.ofNat m by
      rw [← hm]
      all_goals exact rfl)
    exact ⟨[], t, by
      show Tq ((Cyclo5.cyc5 LibInt.intR).mul x (Cyclo5.cyc5 LibInt.intR).one) = _
      rw [show (Cyclo5.cyc5 LibInt.intR).mul x (Cyclo5.cyc5 LibInt.intR).one = x by lib_ring]
      exact ht, sq_le5 t (Nat.le_trans (Nat.le_add_right (t * t) m) (Nat.le_of_eq e.symm))⟩

theorem core1 (x : Int × Int × Int × Int) (hN : Nq x = 1) (t : Nat) (ht : Tq x = Int.ofNat t)
    (IH : ∀ (y : Int × Int × Int × Int) (t' : Nat), Nq y = 1 → Tq y = Int.ofNat t' → t' < t → Good y) : Good x := by
  cases hR : Rq x with
  | ofNat r =>
    match Nat.lt_or_ge t (5 * r) with
    | .inr h5 => exact fin1 x hN t r ht (congrArg (fun z => z * z) hR) h5
    | .inl hlt =>
      match tq_nat ((Cyclo5.cyc5 LibInt.intR).mul x (1, 1, 0, 0)) with
      | ⟨t', ht'⟩ =>
        have e := tu x
        rw [ht', ht, hR] at e
        have e2 : 2 * t' + 5 * r = 3 * t := Int.ofNat.inj (show 2 * Int.ofNat t' + 5 * Int.ofNat r = 3 * Int.ofNat t by
          rw [e]
          lib_int)
        have hlt' : t' < t := half t' t (Nat.lt_of_add_lt_add_right (show 2 * t' + 5 * r < 2 * t + 5 * r by
          rw [e2, show 3 * t = t + 2 * t by lib_nat, show 2 * t + 5 * r = 5 * r + 2 * t by lib_nat]
          exact Nat.add_lt_add_right hlt (2 * t)))
        have hNy : Nq ((Cyclo5.cyc5 LibInt.intR).mul x (1, 1, 0, 0)) = 1 := by
          rw [Euc5Box.nq_mul, hN, show Nq ((1, 1, 0, 0) : Int × Int × Int × Int) = 1 from rfl]
          all_goals exact rfl
        exact lift1 x true (IH _ t' hNy ht' hlt')
  | negSucc r =>
    match Nat.lt_or_ge t (5 * (r + 1)) with
    | .inr h5 => exact fin1 x hN t (r + 1) ht ((congrArg (fun z => z * z) hR).trans rfl) h5
    | .inl hlt =>
      match tq_nat ((Cyclo5.cyc5 LibInt.intR).mul x (0, -1, 0, -1)) with
      | ⟨t', ht'⟩ =>
        have e := tv x
        rw [ht', ht, hR] at e
        have e2 : 2 * t' + 5 * (r + 1) = 3 * t := Int.ofNat.inj (show 2 * Int.ofNat t' + 5 * (Int.ofNat r + 1) = 3 * Int.ofNat t by
          rw [e, show Int.negSucc r = -(Int.ofNat r + 1) from rfl]
          lib_int)
        have hlt' : t' < t := half t' t (Nat.lt_of_add_lt_add_right (show 2 * t' + 5 * (r + 1) < 2 * t + 5 * (r + 1) by
          rw [e2, show 3 * t = t + 2 * t by lib_nat, show 2 * t + 5 * (r + 1) = 5 * (r + 1) + 2 * t by lib_nat]
          exact Nat.add_lt_add_right hlt (2 * t)))
        have hNy : Nq ((Cyclo5.cyc5 LibInt.intR).mul x (0, -1, 0, -1)) = 1 := by
          rw [Euc5Box.nq_mul, hN, show Nq ((0, -1, 0, -1) : Int × Int × Int × Int) = 1 from rfl]
          all_goals exact rfl
        exact lift1 x false (IH _ t' hNy ht' hlt')

theorem ubal : ∀ (F : Nat) (x : Int × Int × Int × Int) (t : Nat), Nq x = 1 → Tq x = Int.ofNat t → t ≤ F → Good x
  | 0, x, t, hN, ht, hF => core1 x hN t ht (fun _ t' _ _ hlt => absurd (Nat.lt_of_lt_of_le hlt hF) (Nat.not_lt_zero t'))
  | F + 1, x, t, hN, ht, hF => core1 x hN t ht (fun y t' hNy hy hlt => ubal F y t' hNy hy (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hF)))

/-- **Units: x = s · ips(L) with s one of the ten ±ζ^k.** -/
theorem unit_class (x : Int × Int × Int × Int) (hN : Nq x = 1) :
    ∃ L : List Bool, x = (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul x (ps L)) (ips L) ∧ Nq ((Cyclo5.cyc5 LibInt.intR).mul x (ps L)) = 1 ∧
      ∃ s : Nat, Tq ((Cyclo5.cyc5 LibInt.intR).mul x (ps L)) = Int.ofNat s ∧ s ≤ 2 :=
  match tq_nat x with
  | ⟨t, ht⟩ =>
    match ubal t x t hN ht (Nat.le_refl t) with
    | ⟨L, s, hs, hle⟩ => ⟨L, by
        rw [show (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul x (ps L)) (ips L) = (Cyclo5.cyc5 LibInt.intR).mul x ((Cyclo5.cyc5 LibInt.intR).mul (ps L) (ips L)) by lib_ring, ps_ips L]
        lib_ring, by
        rw [Euc5Box.nq_mul, hN, Euc5Box.unit_norm (ps L) (ips L) (ps_ips L)]
        all_goals exact rfl, s, hs, hle⟩

/-- **The balanced unit is one of the ten roots of unity ±ζ^k.** -/
theorem unit_ten (y : Int × Int × Int × Int) (hN : Nq y = 1) (s : Nat) (hs : Tq y = Int.ofNat s) (hle : s ≤ 2) :
    y = (1, 0, 0, 0) ∨ y = (0, 1, 0, 0) ∨ y = (0, 0, 1, 0) ∨ y = (0, 0, 0, 1) ∨ y = (-1, -1, -1, -1) ∨
      y = (-1, 0, 0, 0) ∨ y = (0, -1, 0, 0) ∨ y = (0, 0, -1, 0) ∨ y = (0, 0, 0, -1) ∨ y = (1, 1, 1, 1) :=
  match y, hN, hs, coords2 y s hs with
  | (a, b, c, d), hN, hs, ⟨c0, c1, c2, c3⟩ =>
    have h4 : 2 * s ≤ 4 := Nat.mul_le_mul_left 2 hle
    Euc5Unit.unit_box a b c d (sq_le5 _ (Nat.le_succ_of_le (Nat.le_trans c0 h4))) (sq_le5 _ (Nat.le_succ_of_le (Nat.le_trans c1 h4)))
      (sq_le5 _ (Nat.le_succ_of_le (Nat.le_trans c2 h4))) (sq_le5 _ (Nat.le_succ_of_le (Nat.le_trans c3 h4))) hN s hs hle

end Euc5UBal

#print axioms Euc5UBal.stp
#print axioms Euc5UBal.istp
#print axioms Euc5UBal.ps
#print axioms Euc5UBal.ips
#print axioms Euc5UBal.stp_inv
#print axioms Euc5UBal.ps_ips
#print axioms Euc5UBal.sq_le5
#print axioms Euc5UBal.coords2
#print axioms Euc5UBal.Good
#print axioms Euc5UBal.lift1
#print axioms Euc5UBal.fin1
#print axioms Euc5UBal.core1
#print axioms Euc5UBal.ubal
#print axioms Euc5UBal.unit_class
#print axioms Euc5UBal.unit_ten
