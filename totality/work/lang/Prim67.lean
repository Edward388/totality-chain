/-
  lang/Prim67 — T48/T50: **the primary class in ℤ[(1 + √−67)/2] through the Legendre symbol** (no residue enumeration):
  ρ(a + bθ) = a + 34b is the reduction mod √−67 (θ ≡ 34), and H67 = {z : χ₆₇(ρ z) = 1} (QChar.chi with p = 67).
    prime67      67 is prime (ZMod.md certificates)
    chi_m1       χ(−1) = −1 (67 ≡ 3 mod 4);  chi_neg  χ(−x) = −χ(x)
    cr_mul       ρ(xy) ≡ ρ(x)ρ(y) (mod 67)
    prim_mul, prim_cj, unit_pm, normalize, unit_one    the interface used by the Hecke files
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc67
import lang.GaussQR
import lang.CubicTwo
import lang.PencilClosed
import lang.W36Mul

set_option maxRecDepth 20000

namespace Prim67

open FTAChain DetChain LibInt Euc67 ZMod QChar
open LibRing (castZ castN)

theorem prime67 : ∀ d, Dv d (2 * 32 + 1 + 1 + 1) → d = 1 ∨ d = 2 * 32 + 1 + 1 + 1 := by
  intro d ⟨q, hq⟩
  match d with
  | 0 => exact absurd (hq.trans (Nat.mul_zero q)) (fun h => Nat.noConfusion h)
  | e + 1 =>
    match e with
    | 0 => exact Or.inl rfl
    | 1 => exact absurd (ZMod.dv_md_zero 1 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 2 => exact absurd (ZMod.dv_md_zero 2 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 3 => exact absurd (ZMod.dv_md_zero 3 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 4 => exact absurd (ZMod.dv_md_zero 4 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 5 => exact absurd (ZMod.dv_md_zero 5 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 6 => exact absurd (ZMod.dv_md_zero 6 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 7 => exact absurd (ZMod.dv_md_zero 7 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 8 => exact absurd (ZMod.dv_md_zero 8 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 9 => exact absurd (ZMod.dv_md_zero 9 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 10 => exact absurd (ZMod.dv_md_zero 10 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 11 => exact absurd (ZMod.dv_md_zero 11 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 12 => exact absurd (ZMod.dv_md_zero 12 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 13 => exact absurd (ZMod.dv_md_zero 13 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 14 => exact absurd (ZMod.dv_md_zero 14 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 15 => exact absurd (ZMod.dv_md_zero 15 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 16 => exact absurd (ZMod.dv_md_zero 16 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 17 => exact absurd (ZMod.dv_md_zero 17 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 18 => exact absurd (ZMod.dv_md_zero 18 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 19 => exact absurd (ZMod.dv_md_zero 19 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 20 => exact absurd (ZMod.dv_md_zero 20 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 21 => exact absurd (ZMod.dv_md_zero 21 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 22 => exact absurd (ZMod.dv_md_zero 22 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 23 => exact absurd (ZMod.dv_md_zero 23 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 24 => exact absurd (ZMod.dv_md_zero 24 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 25 => exact absurd (ZMod.dv_md_zero 25 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 26 => exact absurd (ZMod.dv_md_zero 26 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 27 => exact absurd (ZMod.dv_md_zero 27 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 28 => exact absurd (ZMod.dv_md_zero 28 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 29 => exact absurd (ZMod.dv_md_zero 29 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 30 => exact absurd (ZMod.dv_md_zero 30 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 31 => exact absurd (ZMod.dv_md_zero 31 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 32 => exact absurd (ZMod.dv_md_zero 32 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 33 => exact absurd (ZMod.dv_md_zero 33 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 34 => exact absurd (ZMod.dv_md_zero 34 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 35 => exact absurd (ZMod.dv_md_zero 35 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 36 => exact absurd (ZMod.dv_md_zero 36 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 37 => exact absurd (ZMod.dv_md_zero 37 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 38 => exact absurd (ZMod.dv_md_zero 38 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 39 => exact absurd (ZMod.dv_md_zero 39 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 40 => exact absurd (ZMod.dv_md_zero 40 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 41 => exact absurd (ZMod.dv_md_zero 41 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 42 => exact absurd (ZMod.dv_md_zero 42 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 43 => exact absurd (ZMod.dv_md_zero 43 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 44 => exact absurd (ZMod.dv_md_zero 44 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 45 => exact absurd (ZMod.dv_md_zero 45 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 46 => exact absurd (ZMod.dv_md_zero 46 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 47 => exact absurd (ZMod.dv_md_zero 47 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 48 => exact absurd (ZMod.dv_md_zero 48 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 49 => exact absurd (ZMod.dv_md_zero 49 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 50 => exact absurd (ZMod.dv_md_zero 50 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 51 => exact absurd (ZMod.dv_md_zero 51 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 52 => exact absurd (ZMod.dv_md_zero 52 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 53 => exact absurd (ZMod.dv_md_zero 53 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 54 => exact absurd (ZMod.dv_md_zero 54 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 55 => exact absurd (ZMod.dv_md_zero 55 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 56 => exact absurd (ZMod.dv_md_zero 56 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 57 => exact absurd (ZMod.dv_md_zero 57 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 58 => exact absurd (ZMod.dv_md_zero 58 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 59 => exact absurd (ZMod.dv_md_zero 59 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 60 => exact absurd (ZMod.dv_md_zero 60 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 61 => exact absurd (ZMod.dv_md_zero 61 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 62 => exact absurd (ZMod.dv_md_zero 62 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 63 => exact absurd (ZMod.dv_md_zero 63 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 64 => exact absurd (ZMod.dv_md_zero 64 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 65 => exact absurd (ZMod.dv_md_zero 65 67 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 66 => exact Or.inr rfl
    | e' + 67 =>
      exfalso
      cases q with
      | zero => exact Nat.noConfusion (hq.trans (Nat.zero_mul _))
      | succ q' =>
        have : 68 ≤ 67 := by
          calc 68 ≤ 68 + (e' + q' * (e' + 67 + 1)) := Nat.le_add_right _ _
            _ = (q' + 1) * (e' + 67 + 1) := by lib_nat
            _ = 67 := hq.symm
        exact Nat.not_succ_le_self 67 this

theorem pw_neg_one : ∀ k, Frobenius.pw (ZMod.ring (2 * 32 + 1 + 1)) ((ZMod.ring (2 * 32 + 1 + 1)).neg (ZMod.ring (2 * 32 + 1 + 1)).one) (2 * k + 1) = (ZMod.ring (2 * 32 + 1 + 1)).neg (ZMod.ring (2 * 32 + 1 + 1)).one
  | 0 => by show (ZMod.ring (2 * 32 + 1 + 1)).mul (ZMod.ring (2 * 32 + 1 + 1)).one ((ZMod.ring (2 * 32 + 1 + 1)).neg (ZMod.ring (2 * 32 + 1 + 1)).one) = _; lib_ring
  | k + 1 => by
    show (ZMod.ring (2 * 32 + 1 + 1)).mul ((ZMod.ring (2 * 32 + 1 + 1)).mul (Frobenius.pw (ZMod.ring (2 * 32 + 1 + 1)) ((ZMod.ring (2 * 32 + 1 + 1)).neg (ZMod.ring (2 * 32 + 1 + 1)).one) (2 * k + 1)) ((ZMod.ring (2 * 32 + 1 + 1)).neg (ZMod.ring (2 * 32 + 1 + 1)).one)) ((ZMod.ring (2 * 32 + 1 + 1)).neg (ZMod.ring (2 * 32 + 1 + 1)).one) = _
    rw [pw_neg_one k]; lib_ring

theorem chi_m1 : chi 32 ((ZMod.ring (2 * 32 + 1 + 1)).neg (ZMod.ring (2 * 32 + 1 + 1)).one) = -1 :=
  chi_neg_of 32 _ (PencilClosed.negnz 32 _ (PowerSum.one_ne_zero' (2 * 32 + 1))) (by rw [show 32 + 1 = 2 * 16 + 1 from rfl, pw_neg_one 16]; exact ne_pm 32)

theorem chi_neg (x : Zp (2 * 32 + 1 + 1)) : chi 32 ((ZMod.ring (2 * 32 + 1 + 1)).neg x) = -chi 32 x := by
  rw [show (ZMod.ring (2 * 32 + 1 + 1)).neg x = (ZMod.ring (2 * 32 + 1 + 1)).mul ((ZMod.ring (2 * 32 + 1 + 1)).neg (ZMod.ring (2 * 32 + 1 + 1)).one) x by lib_ring, chi_mul 32 prime67, chi_m1]; lib_int

def rho (z : Int × Int) : Int := z.1 + 34 * z.2

def cr (z : Int × Int) : Zp (2 * 32 + 1 + 1) := castZ (ZMod.ring (2 * 32 + 1 + 1)) (rho z)

theorem rho_mul (x y : Int × Int) : rho ((Ring67.ring67 LibInt.intR).mul x y) = rho x * rho y + -(67 * (17 * (x.2 * y.2))) := by
  show x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2) + 34 * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2) = (x.1 + 34 * x.2) * (y.1 + 34 * y.2) + -(67 * (17 * (x.2 * y.2)))
  lib_int

theorem cz67 (w : Int) : castZ (ZMod.ring (2 * 32 + 1 + 1)) (67 * w) = (ZMod.ring (2 * 32 + 1 + 1)).zero := by
  rw [HasseDavenport.castZ_mul, show castZ (ZMod.ring (2 * 32 + 1 + 1)) 67 = (ZMod.ring (2 * 32 + 1 + 1)).zero from rfl]; lib_ring

theorem cr_mul (x y : Int × Int) : cr ((Ring67.ring67 LibInt.intR).mul x y) = (ZMod.ring (2 * 32 + 1 + 1)).mul (cr x) (cr y) := by
  unfold cr; rw [rho_mul, IntCast.castZ_add, HasseDavenport.castZ_mul, HasseDavenport.castZ_neg, cz67]; lib_ring

theorem cr_neg (z : Int × Int) : cr (-z.1, -z.2) = (ZMod.ring (2 * 32 + 1 + 1)).neg (cr z) := by
  unfold cr; rw [show rho (-z.1, -z.2) = -rho z by show -z.1 + 34 * -z.2 = -(z.1 + 34 * z.2); lib_int, HasseDavenport.castZ_neg]

def Prim67 (z : Int × Int) : Prop := chi 32 (cr z) = 1

instance (z : Int × Int) : Decidable (Prim67 z) := inferInstanceAs (Decidable (_ = _))

theorem prim_mul (x y : Int × Int) (hx : Prim67 x) (hy : Prim67 y) : Prim67 ((Ring67.ring67 LibInt.intR).mul x y) := by
  show chi 32 (cr _) = 1
  rw [cr_mul, chi_mul 32 prime67, show chi 32 (cr x) = 1 from hx, show chi 32 (cr y) = 1 from hy]; rfl

theorem prim_cj (z : Int × Int) (hz : Prim67 z) : Prim67 (cj z) := by
  have e : cr (cj z) = cr z := by
    unfold cr
    rw [show rho (cj z) = rho z + 67 * -z.2 by show z.1 + z.2 + 34 * -z.2 = z.1 + 34 * z.2 + 67 * -z.2; lib_int, IntCast.castZ_add, cz67]; lib_ring
  show chi 32 (cr (cj z)) = 1; rw [e]; exact hz

theorem unit_pm (u : Int × Int) (h : en u = 1) : u = (Ring67.ring67 LibInt.intR).one ∨ u = (-1, 0) := by
  have h4 := four_nrm u
  have hn : nrm u = 1 := Int.ofNat.inj (by rw [nrm_cast, h]; rfl)
  rw [hn] at h4
  have hB : Int.natAbs u.2 * Int.natAbs u.2 = 0 := by
    cases hb : Int.natAbs u.2 * Int.natAbs u.2 with
    | zero => rfl
    | succ t => rw [hb, show Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 67 * (t + 1) = (Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 67 * t + 63) + 4 by lib_nat] at h4
                exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h4))))
  have b0 : u.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hB with | inl e => exact e | inr e => exact e)
  rw [hB] at h4
  have hT : Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) = 2 * 2 := h4.symm
  have hT2 : Int.natAbs (2 * u.1 + u.2) = 2 := by
    match hx : Int.natAbs (2 * u.1 + u.2) with
    | 0 => rw [hx] at hT; exact Nat.noConfusion hT
    | 1 => rw [hx] at hT; exact Nat.noConfusion (Nat.succ.inj hT)
    | 2 => rfl
    | t + 3 => rw [hx, show (t + 3) * (t + 3) = (t * t + 6 * t + 5) + 4 by lib_nat] at hT; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hT))))
  rw [b0] at hT2
  obtain ⟨a, b⟩ := u
  show (a, b) = (1, 0) ∨ (a, b) = (-1, 0)
  have b0' : b = 0 := b0
  rcases EisEuclid.sgn (2 * a + 0) with s | s <;> rw [hT2] at s
  · exact Or.inl (Prod.ext (W36Mul.two_cancel_int a 1 (by rw [show 2 * a = 2 * a + 0 by lib_int, s]; rfl)) b0')
  · exact Or.inr (Prod.ext (W36Mul.two_cancel_int a (-1) (by rw [show 2 * a = 2 * a + 0 by lib_int, s]; rfl)) b0')

theorem neg_mul' (z : Int × Int) : (Ring67.ring67 LibInt.intR).mul (-1, 0) z = (-z.1, -z.2) :=
  Prod.ext (by show -1 * z.1 + -(0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2) = -z.1; lib_int) (by show -1 * z.2 + 0 * z.1 + 0 * z.2 = -z.2; lib_int)

/-- Generic factorization: (a + c b)(a − c' b) + D t b² = a² + ab + t b² when c = c' + 1 and D t = c c' + t, with D | a + c b. -/
theorem fac_gen (a b c c' D t q : Int) (h1 : c = c' + 1) (h2 : D * t = c * c' + t) (hq : a + c * b = D * q) :
    a * a + a * b + t * (b * b) = D * (q * (a + -(c' * b)) + t * (b * b)) := by
  calc a * a + a * b + t * (b * b) = (a + c * b) * (a + -(c' * b)) + (c * c' + t) * (b * b) + (c' + 1 + -c) * (a * b) := by lib_int
    _ = D * q * (a + -(c' * b)) + D * t * (b * b) + (c' + 1 + -c) * (a * b) := by rw [hq, h2]
    _ = D * q * (a + -(c' * b)) + D * t * (b * b) := by rw [h1]; lib_int
    _ = _ := by lib_int

theorem cr_ne (α : Int × Int) (hd : ∀ k, en α ≠ 67 * k) : cr α ≠ (ZMod.ring (2 * 32 + 1 + 1)).zero := fun h0 => by
  obtain ⟨q, hq⟩ := CubicTwo.cast_zero_gen (2 * 32 + 1 + 1) (rho α) h0
  obtain ⟨a, b⟩ := α
  exact hd _ (fac_gen a b 34 33 67 17 q rfl rfl hq)

/-- 67 ∤ N(α) ⇒ ±α ∈ H67. -/
theorem normalize (α : Int × Int) (hd : ∀ k, en α ≠ 67 * k) : ∃ u, en u = 1 ∧ Prim67 ((Ring67.ring67 LibInt.intR).mul u α) := by
  rcases GaussQR.chi_pm 32 _ (cr_ne α hd) with h | h
  · exact ⟨(Ring67.ring67 LibInt.intR).one, rfl, by rw [(Ring67.ring67 LibInt.intR).one_mul]; exact h⟩
  · refine ⟨(-1, 0), rfl, ?_⟩
    show chi 32 (cr _) = 1
    rw [neg_mul', cr_neg, chi_neg, h]; rfl

theorem unit_one (u α : Int × Int) (hu : en u = 1) (pα : Prim67 α) (pu : Prim67 ((Ring67.ring67 LibInt.intR).mul u α)) : u = (Ring67.ring67 LibInt.intR).one := by
  rcases unit_pm u hu with e0 | e0
  · exact e0
  exfalso
  rw [e0, neg_mul'] at pu
  have h1 : chi 32 (cr α) = 1 := pα
  have h2 : chi 32 (cr (-α.1, -α.2)) = 1 := pu
  rw [cr_neg, chi_neg, h1] at h2
  exact Int.noConfusion h2

end Prim67

#print axioms Prim67.prime67
#print axioms Prim67.pw_neg_one
#print axioms Prim67.chi_m1
#print axioms Prim67.chi_neg
#print axioms Prim67.rho_mul
#print axioms Prim67.cz67
#print axioms Prim67.cr_mul
#print axioms Prim67.fac_gen
#print axioms Prim67.cr_neg
#print axioms Prim67.prim_mul
#print axioms Prim67.prim_cj
#print axioms Prim67.unit_pm
#print axioms Prim67.neg_mul'
#print axioms Prim67.fac_gen
#print axioms Prim67.cr_ne
#print axioms Prim67.normalize
#print axioms Prim67.unit_one
