/-
  lang/Prim43 — T48/T50: **the primary class in ℤ[(1 + √−43)/2] through the Legendre symbol** (no residue enumeration):
  ρ(a + bθ) = a + 22b is the reduction mod √−43 (θ ≡ 22), and H43 = {z : χ₄₃(ρ z) = 1} (QChar.chi with p = 43).
    prime43      43 is prime (ZMod.md certificates)
    chi_m1       χ(−1) = −1 (43 ≡ 3 mod 4);  chi_neg  χ(−x) = −χ(x)
    cr_mul       ρ(xy) ≡ ρ(x)ρ(y) (mod 43)
    prim_mul, prim_cj, unit_pm, normalize, unit_one    the interface used by the Hecke files
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc43
import lang.GaussQR
import lang.CubicTwo
import lang.PencilClosed
import lang.W36Mul

namespace Prim43

open FTAChain DetChain LibInt Euc43 ZMod QChar
open LibRing (castZ castN)

theorem prime43 : ∀ d, Dv d (2 * 20 + 1 + 1 + 1) → d = 1 ∨ d = 2 * 20 + 1 + 1 + 1 := by
  intro d ⟨q, hq⟩
  match d with
  | 0 => exact absurd (hq.trans (Nat.mul_zero q)) (fun h => Nat.noConfusion h)
  | e + 1 =>
    match e with
    | 0 => exact Or.inl rfl
    | 1 => exact absurd (ZMod.dv_md_zero 1 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 2 => exact absurd (ZMod.dv_md_zero 2 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 3 => exact absurd (ZMod.dv_md_zero 3 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 4 => exact absurd (ZMod.dv_md_zero 4 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 5 => exact absurd (ZMod.dv_md_zero 5 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 6 => exact absurd (ZMod.dv_md_zero 6 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 7 => exact absurd (ZMod.dv_md_zero 7 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 8 => exact absurd (ZMod.dv_md_zero 8 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 9 => exact absurd (ZMod.dv_md_zero 9 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 10 => exact absurd (ZMod.dv_md_zero 10 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 11 => exact absurd (ZMod.dv_md_zero 11 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 12 => exact absurd (ZMod.dv_md_zero 12 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 13 => exact absurd (ZMod.dv_md_zero 13 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 14 => exact absurd (ZMod.dv_md_zero 14 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 15 => exact absurd (ZMod.dv_md_zero 15 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 16 => exact absurd (ZMod.dv_md_zero 16 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 17 => exact absurd (ZMod.dv_md_zero 17 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 18 => exact absurd (ZMod.dv_md_zero 18 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 19 => exact absurd (ZMod.dv_md_zero 19 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 20 => exact absurd (ZMod.dv_md_zero 20 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 21 => exact absurd (ZMod.dv_md_zero 21 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 22 => exact absurd (ZMod.dv_md_zero 22 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 23 => exact absurd (ZMod.dv_md_zero 23 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 24 => exact absurd (ZMod.dv_md_zero 24 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 25 => exact absurd (ZMod.dv_md_zero 25 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 26 => exact absurd (ZMod.dv_md_zero 26 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 27 => exact absurd (ZMod.dv_md_zero 27 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 28 => exact absurd (ZMod.dv_md_zero 28 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 29 => exact absurd (ZMod.dv_md_zero 29 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 30 => exact absurd (ZMod.dv_md_zero 30 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 31 => exact absurd (ZMod.dv_md_zero 31 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 32 => exact absurd (ZMod.dv_md_zero 32 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 33 => exact absurd (ZMod.dv_md_zero 33 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 34 => exact absurd (ZMod.dv_md_zero 34 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 35 => exact absurd (ZMod.dv_md_zero 35 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 36 => exact absurd (ZMod.dv_md_zero 36 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 37 => exact absurd (ZMod.dv_md_zero 37 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 38 => exact absurd (ZMod.dv_md_zero 38 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 39 => exact absurd (ZMod.dv_md_zero 39 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 40 => exact absurd (ZMod.dv_md_zero 40 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 41 => exact absurd (ZMod.dv_md_zero 41 43 ⟨q, hq⟩) (fun h => Nat.noConfusion h)
    | 42 => exact Or.inr rfl
    | e' + 43 =>
      exfalso
      cases q with
      | zero => exact Nat.noConfusion (hq.trans (Nat.zero_mul _))
      | succ q' =>
        have : 44 ≤ 43 := by
          calc 44 ≤ 44 + (e' + q' * (e' + 43 + 1)) := Nat.le_add_right _ _
            _ = (q' + 1) * (e' + 43 + 1) := by lib_nat
            _ = 43 := hq.symm
        exact Nat.not_succ_le_self 43 this

theorem pw_neg_one : ∀ k, Frobenius.pw (ZMod.ring (2 * 20 + 1 + 1)) ((ZMod.ring (2 * 20 + 1 + 1)).neg (ZMod.ring (2 * 20 + 1 + 1)).one) (2 * k + 1) = (ZMod.ring (2 * 20 + 1 + 1)).neg (ZMod.ring (2 * 20 + 1 + 1)).one
  | 0 => by show (ZMod.ring (2 * 20 + 1 + 1)).mul (ZMod.ring (2 * 20 + 1 + 1)).one ((ZMod.ring (2 * 20 + 1 + 1)).neg (ZMod.ring (2 * 20 + 1 + 1)).one) = _; lib_ring
  | k + 1 => by
    show (ZMod.ring (2 * 20 + 1 + 1)).mul ((ZMod.ring (2 * 20 + 1 + 1)).mul (Frobenius.pw (ZMod.ring (2 * 20 + 1 + 1)) ((ZMod.ring (2 * 20 + 1 + 1)).neg (ZMod.ring (2 * 20 + 1 + 1)).one) (2 * k + 1)) ((ZMod.ring (2 * 20 + 1 + 1)).neg (ZMod.ring (2 * 20 + 1 + 1)).one)) ((ZMod.ring (2 * 20 + 1 + 1)).neg (ZMod.ring (2 * 20 + 1 + 1)).one) = _
    rw [pw_neg_one k]; lib_ring

theorem chi_m1 : chi 20 ((ZMod.ring (2 * 20 + 1 + 1)).neg (ZMod.ring (2 * 20 + 1 + 1)).one) = -1 :=
  chi_neg_of 20 _ (PencilClosed.negnz 20 _ (PowerSum.one_ne_zero' (2 * 20 + 1))) (by rw [show 20 + 1 = 2 * 10 + 1 from rfl, pw_neg_one 10]; exact ne_pm 20)

theorem chi_neg (x : Zp (2 * 20 + 1 + 1)) : chi 20 ((ZMod.ring (2 * 20 + 1 + 1)).neg x) = -chi 20 x := by
  rw [show (ZMod.ring (2 * 20 + 1 + 1)).neg x = (ZMod.ring (2 * 20 + 1 + 1)).mul ((ZMod.ring (2 * 20 + 1 + 1)).neg (ZMod.ring (2 * 20 + 1 + 1)).one) x by lib_ring, chi_mul 20 prime43, chi_m1]; lib_int

def rho (z : Int × Int) : Int := z.1 + 22 * z.2

def cr (z : Int × Int) : Zp (2 * 20 + 1 + 1) := castZ (ZMod.ring (2 * 20 + 1 + 1)) (rho z)

theorem rho_mul (x y : Int × Int) : rho ((Ring43.ring43 LibInt.intR).mul x y) = rho x * rho y + -(43 * (11 * (x.2 * y.2))) := by
  show x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2) + 22 * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2) = (x.1 + 22 * x.2) * (y.1 + 22 * y.2) + -(43 * (11 * (x.2 * y.2)))
  lib_int

theorem cz43 (w : Int) : castZ (ZMod.ring (2 * 20 + 1 + 1)) (43 * w) = (ZMod.ring (2 * 20 + 1 + 1)).zero := by
  rw [HasseDavenport.castZ_mul, show castZ (ZMod.ring (2 * 20 + 1 + 1)) 43 = (ZMod.ring (2 * 20 + 1 + 1)).zero from rfl]; lib_ring

theorem cr_mul (x y : Int × Int) : cr ((Ring43.ring43 LibInt.intR).mul x y) = (ZMod.ring (2 * 20 + 1 + 1)).mul (cr x) (cr y) := by
  unfold cr; rw [rho_mul, IntCast.castZ_add, HasseDavenport.castZ_mul, HasseDavenport.castZ_neg, cz43]; lib_ring

theorem cr_neg (z : Int × Int) : cr (-z.1, -z.2) = (ZMod.ring (2 * 20 + 1 + 1)).neg (cr z) := by
  unfold cr; rw [show rho (-z.1, -z.2) = -rho z by show -z.1 + 22 * -z.2 = -(z.1 + 22 * z.2); lib_int, HasseDavenport.castZ_neg]

def Prim43 (z : Int × Int) : Prop := chi 20 (cr z) = 1

instance (z : Int × Int) : Decidable (Prim43 z) := inferInstanceAs (Decidable (_ = _))

theorem prim_mul (x y : Int × Int) (hx : Prim43 x) (hy : Prim43 y) : Prim43 ((Ring43.ring43 LibInt.intR).mul x y) := by
  show chi 20 (cr _) = 1
  rw [cr_mul, chi_mul 20 prime43, show chi 20 (cr x) = 1 from hx, show chi 20 (cr y) = 1 from hy]; rfl

theorem prim_cj (z : Int × Int) (hz : Prim43 z) : Prim43 (cj z) := by
  have e : cr (cj z) = cr z := by
    unfold cr
    rw [show rho (cj z) = rho z + 43 * -z.2 by show z.1 + z.2 + 22 * -z.2 = z.1 + 22 * z.2 + 43 * -z.2; lib_int, IntCast.castZ_add, cz43]; lib_ring
  show chi 20 (cr (cj z)) = 1; rw [e]; exact hz

theorem unit_pm (u : Int × Int) (h : en u = 1) : u = (Ring43.ring43 LibInt.intR).one ∨ u = (-1, 0) := by
  have h4 := four_nrm u
  have hn : nrm u = 1 := Int.ofNat.inj (by rw [nrm_cast, h]; rfl)
  rw [hn] at h4
  have hB : Int.natAbs u.2 * Int.natAbs u.2 = 0 := by
    cases hb : Int.natAbs u.2 * Int.natAbs u.2 with
    | zero => rfl
    | succ t => rw [hb, show Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 43 * (t + 1) = (Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 43 * t + 39) + 4 by lib_nat] at h4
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

theorem neg_mul' (z : Int × Int) : (Ring43.ring43 LibInt.intR).mul (-1, 0) z = (-z.1, -z.2) :=
  Prod.ext (by show -1 * z.1 + -(0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2) = -z.1; lib_int) (by show -1 * z.2 + 0 * z.1 + 0 * z.2 = -z.2; lib_int)

theorem cr_ne (α : Int × Int) (hd : ∀ k, en α ≠ 43 * k) : cr α ≠ (ZMod.ring (2 * 20 + 1 + 1)).zero := fun h0 => by
  obtain ⟨q, hq⟩ := CubicTwo.cast_zero_gen (2 * 20 + 1 + 1) (rho α) h0
  obtain ⟨a, b⟩ := α
  have hq' : a + 22 * b = 43 * q := hq
  exact hd (q * (a + -(21 * b)) + 11 * (b * b)) (by
    show a * a + a * b + 11 * (b * b) = _
    calc a * a + a * b + 11 * (b * b) = (a + 22 * b) * (a + -(21 * b)) + 43 * (11 * (b * b)) := by lib_int
      _ = 43 * q * (a + -(21 * b)) + 43 * (11 * (b * b)) := by rw [hq']
      _ = _ := by lib_int)

/-- 43 ∤ N(α) ⇒ ±α ∈ H43. -/
theorem normalize (α : Int × Int) (hd : ∀ k, en α ≠ 43 * k) : ∃ u, en u = 1 ∧ Prim43 ((Ring43.ring43 LibInt.intR).mul u α) := by
  rcases GaussQR.chi_pm 20 _ (cr_ne α hd) with h | h
  · exact ⟨(Ring43.ring43 LibInt.intR).one, rfl, by rw [(Ring43.ring43 LibInt.intR).one_mul]; exact h⟩
  · refine ⟨(-1, 0), rfl, ?_⟩
    show chi 20 (cr _) = 1
    rw [neg_mul', cr_neg, chi_neg, h]; rfl

theorem unit_one (u α : Int × Int) (hu : en u = 1) (pα : Prim43 α) (pu : Prim43 ((Ring43.ring43 LibInt.intR).mul u α)) : u = (Ring43.ring43 LibInt.intR).one := by
  rcases unit_pm u hu with e0 | e0
  · exact e0
  exfalso
  rw [e0, neg_mul'] at pu
  have h1 : chi 20 (cr α) = 1 := pα
  have h2 : chi 20 (cr (-α.1, -α.2)) = 1 := pu
  rw [cr_neg, chi_neg, h1] at h2
  exact Int.noConfusion h2

end Prim43

#print axioms Prim43.prime43
#print axioms Prim43.pw_neg_one
#print axioms Prim43.chi_m1
#print axioms Prim43.chi_neg
#print axioms Prim43.rho_mul
#print axioms Prim43.cz43
#print axioms Prim43.cr_mul
#print axioms Prim43.cr_neg
#print axioms Prim43.prim_mul
#print axioms Prim43.prim_cj
#print axioms Prim43.unit_pm
#print axioms Prim43.neg_mul'
#print axioms Prim43.cr_ne
#print axioms Prim43.normalize
#print axioms Prim43.unit_one
