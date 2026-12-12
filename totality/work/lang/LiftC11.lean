/-
  lang/LiftC11 — T51 / G4 (b2), (E1b uniform) step (L1b): **integer lifts of residues mod p and the divisibility
  test**, p = 2m + 3:
    cz_val      castZ (x.val) = x                  (lift of a residue reduces to it)
    red_lift    red (lift c) = c
    cz_zero     castZ z = 0 ⇔ ResP.rs (2m + 2) z = 0   (rs_of_cz, cz_of_rs)
    mem_red     α ≡ c β (mod p) coordinatewise ⇔ red α = c · red β (c = lift of a residue)
    norm_lift   N c + 1 = 0 in O/p ⇒ N(lift c) + 1 = p A for an integer A
  so the ideal I_c of a residue c is read off from its integer lift (lang/IdealCnt11 uses the lift).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.RedO11
import lang.IdealCnt11
import lang.HasseDavenport
import lib.RingTac
import lib.IntRing

namespace LiftC11

open FTAChain ZMod
open LibRing (castZ castN)
open Euc11 (en)
open HermRed (ml)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- the integer lift of a residue pair. -/
def lift (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Int × Int := (Int.ofNat c.1.val, Int.ofNat c.2.val)

theorem cz_val (x : Zp (2 * m + 1 + 1)) : castZ (𝔽) (Int.ofNat x.val) = x :=
  (IntCast.castN_mk (2 * m + 1 + 1) x.val).trans (mk_val (2 * m + 1 + 1) x)

theorem red_lift (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : RedO11.red m (lift m c) = c :=
  Prod.ext (cz_val m c.1) (cz_val m c.2)

theorem cz_p : castZ (𝔽) (((2 * m + 1 + 1 + 1 : Nat) : Int)) = (𝔽).zero :=
  (IntCast.castN_mk (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)).trans (Subtype.ext (md_self (2 * m + 1 + 1)))

theorem rs_of_cz (z : Int) (h : castZ (𝔽) z = (𝔽).zero) : ResP.rs (2 * m + 1 + 1) z = 0 := by
  obtain ⟨q, hq⟩ := HasseDavenport.castZ_zero_dvd (2 * m + 1 + 1) z h
  exact ResP.rs_eq (2 * m + 1 + 1) z 0 (Nat.zero_le _) q (by rw [hq]; exact (ScaleCnt11.zadd _).symm)

theorem cz_of_rs (z : Int) (h : ResP.rs (2 * m + 1 + 1) z = 0) : castZ (𝔽) z = (𝔽).zero := by
  rw [ScaleCnt11.of_rs (2 * m + 1 + 1) z h, RedO11.cz_mul, cz_p]
  lib_ring

/-- castZ (a − b) = 0 ⇔ castZ a = castZ b. -/
theorem cz_sub_zero (a b : Int) : castZ (𝔽) (a - b) = (𝔽).zero ↔ castZ (𝔽) a = castZ (𝔽) b := by
  rw [RedO11.cz_sub]
  constructor
  · intro h
    calc castZ (𝔽) a = (𝔽).add ((𝔽).add (castZ (𝔽) a) ((𝔽).neg (castZ (𝔽) b))) (castZ (𝔽) b) := by lib_ring
      _ = castZ (𝔽) b := by rw [h]; lib_ring
  · intro h
    rw [h]; lib_ring

/-- **membership in I_c is read off mod p.** -/
theorem mem_red (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (x : BijCount.P4) :
    (ResP.rs (2 * m + 1 + 1) (IdealCnt11.dif (lift m c) x).1 = 0 ∧ ResP.rs (2 * m + 1 + 1) (IdealCnt11.dif (lift m c) x).2 = 0)
      ↔ RedO11.red m x.1 = CUnique11.mO m c (RedO11.red m x.2) := by
  have e : CUnique11.mO m c (RedO11.red m x.2) = RedO11.red m (ml (lift m c) x.2) := by
    rw [RedO11.red_ml, red_lift]
  rw [e]
  constructor
  · intro ⟨h1, h2⟩
    exact Prod.ext ((cz_sub_zero m _ _).1 (cz_of_rs m _ h1)) ((cz_sub_zero m _ _).1 (cz_of_rs m _ h2))
  · intro h
    exact ⟨rs_of_cz m _ ((cz_sub_zero m _ _).2 (congrArg Prod.fst h)), rs_of_cz m _ ((cz_sub_zero m _ _).2 (congrArg Prod.snd h))⟩

/-- **N c + 1 = 0 in O/p ⇒ N(lift c) + 1 = p A.** -/
theorem norm_lift (c : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (h : (𝔽).add (CUnique11.nO m c) (𝔽).one = (𝔽).zero) :
    ∃ A : Int, en (lift m c) + 1 = ((2 * m + 1 + 1 + 1 : Nat) : Int) * A := by
  have z : castZ (𝔽) (en (lift m c) + 1) = (𝔽).zero := by
    rw [RedO11.cz_add, RedO11.red_en, red_lift, show castZ (𝔽) 1 = (𝔽).one by lib_ring]
    exact h
  obtain ⟨q, hq⟩ := HasseDavenport.castZ_zero_dvd (2 * m + 1 + 1) _ z
  exact ⟨q, hq⟩

end LiftC11

#print axioms LiftC11.lift
#print axioms LiftC11.cz_val
#print axioms LiftC11.red_lift
#print axioms LiftC11.cz_p
#print axioms LiftC11.rs_of_cz
#print axioms LiftC11.cz_of_rs
#print axioms LiftC11.cz_sub_zero
#print axioms LiftC11.mem_red
#print axioms LiftC11.norm_lift
