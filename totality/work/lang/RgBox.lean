/-
  lang/RgBox — T51 / G4 (b1) at all n, (sw1b′) step 1: **the primary element count R(d) as an integer sum over one
  common box**: for 11 ∤ d and d ≤ n,
    fst_list   the first coordinate of cw11 one11 is the integer count Σ [PD11 d z]
    rg_box     R(d) = Σ_{z ∈ box11 d} [N z = d, z primary]
    supp       [N z = d, z primary] vanishes outside [−12d, 12d]²   (HeckeMult11.abs_le11)
    rg_big     R(d) = Σ_{z ∈ box11 n} [N z = d, z primary]          (lang/BoxMono.box_mono)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.RMult11
import lang.BoxMono
import lib.IntRing
import lib.RingTac

namespace RgBox

open FTAChain DetChain LibInt YMChain FiniteRecChain HeckeMult11 ZMod

local notation "𝕆" => Ring11.ring11 LibInt.intR
local notation "Z" => LibInt.intR

def ind11 (n : Nat) (z : Int × Int) : Int := if PD11 n z then 1 else 0

theorem fst_list (n : Nat) : ∀ l : List (Int × Int),
    (sumK (𝕆) (fun z => (𝕆).mul (I11 n z) (RMult11.one11 z)) l).1 = sumK Z (ind11 n) l
  | [] => rfl
  | a :: l => by
    show (Z).add ((𝕆).mul (I11 n a) (𝕆).one).1 (sumK (𝕆) (fun z => (𝕆).mul (I11 n z) (RMult11.one11 z)) l).1
      = (Z).add (ind11 n a) (sumK Z (ind11 n) l)
    rw [fst_list n l]
    exact Decidable.byCases (p := PD11 n a)
      (fun h => by
        rw [I11_pos n a h, show (𝕆).mul (𝕆).one (𝕆).one = (𝕆).one by lib_ring]
        unfold ind11
        rw [ite_pos' _ _ h]
        rfl)
      (fun h => by
        rw [I11_neg n a h, show (𝕆).mul (𝕆).zero (𝕆).one = (𝕆).zero by lib_ring]
        unfold ind11
        rw [ite_neg' _ _ h]
        rfl)

theorem rg_box (d : Nat) (h : ¬ md 10 d = 0) : RMult11.Rg d = sumK Z (ind11 d) (box11 d) :=
  (RMult11.rg_ne d h).trans (fst_list d _)

theorem supp (d : Nat) : ∀ w : Int × Int, ¬ (Int.natAbs w.1 ≤ 12 * d ∧ Int.natAbs w.2 ≤ 12 * d) → ind11 d w = (Z).zero :=
  fun w hw => by
    unfold ind11
    exact ite_neg' _ _ (fun hp => hw (abs_le11 w d hp.1))

theorem rg_big (d n : Nat) (hdn : d ≤ n) (h : ¬ md 10 d = 0) : RMult11.Rg d = sumK Z (ind11 d) (box11 n) :=
  (rg_box d h).trans (BoxMono.box_mono Z (ind11 d) (12 * d) (12 * n) (Nat.mul_le_mul_left 12 hdn) (supp d))

end RgBox

#print axioms RgBox.ind11
#print axioms RgBox.fst_list
#print axioms RgBox.rg_box
#print axioms RgBox.supp
#print axioms RgBox.rg_big
