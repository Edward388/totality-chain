/-
  lib/F2Data.lean — T46 shared library (G1603): the field 𝔽_2 (on Bool) as LibKumTower.FFData, and the p = 2 case of
  LibMixTower.ell_any.

    f2R            CRing Bool (xor, and)
    f2Data         FFData Bool, characteristic 2, |U| = 1
    ell_two        ℓ odd prime ⇒ ∃ finite-field data G of characteristic 2 with ℓ ∣ |G^×|
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MixTower

namespace LibF2Data
open DetChain LibRing LibKumUnits LibKumTower LibKumTowerList

def xr : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

def an : Bool → Bool → Bool
  | false, _ => false
  | true, b => b

/-- **𝔽_2.** -/
def f2R : CRing Bool where
  add := xr
  mul := an
  neg := fun a => a
  zero := false
  one := true
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := rfl
  add_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := rfl
  distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

theorem prime1_one : LibZp.Prime1 1 := fun d ⟨c, hc⟩ => by
  cases d with
  | zero => rw [Nat.zero_mul] at hc; exact Nat.noConfusion hc
  | succ d =>
    cases d with
    | zero => exact Or.inl rfl
    | succ d =>
      cases d with
      | zero => exact Or.inr rfl
      | succ d =>
        cases c with
        | zero => rw [Nat.mul_zero] at hc; exact Nat.noConfusion hc
        | succ c =>
          have h3 : 3 ≤ (d + 3) * (c + 1) := Nat.le_trans (Nat.le_add_left 3 d) (Nat.le_mul_of_pos_right _ (Nat.succ_pos c))
          rw [← hc] at h3
          exact absurd h3 (by decide)

def f2els : List Bool := [false, true]

theorem f2_comp : ∀ a, a ∈ f2els
  | false => List.Mem.head _
  | true => List.Mem.tail _ (List.Mem.head _)

theorem f2_dist0 : ∀ b, b ∈ [true] → b ≠ false := fun b hb => by
  cases hb with
  | head => exact Bool.noConfusion
  | tail _ h => exact nomatch h

theorem f2_dist : LibPoly.Dist f2els :=
  And.intro f2_dist0 (And.intro (fun _ h => (nomatch h)) trivial)

theorem f2_nozd : NoZD f2R := fun x y h => by
  cases x with
  | false => exact Or.inl rfl
  | true => exact Or.inr h

theorem f2_U : erase instDecidableEqBool false f2els = [true] := rfl

/-- **𝔽_2 as finite-field data.** -/
def f2Data : FFData Bool where
  K := f2R
  dec := instDecidableEqBool
  els := f2els
  comp := f2_comp
  dist := f2_dist
  nozd := f2_nozd
  one_ne := Bool.noConfusion
  fer := fun x hx => by
    rw [show erase instDecidableEqBool f2R.zero f2els = [true] from rfl] at hx ⊢
    cases hx with
    | head => rfl
    | tail _ h => exact nomatch h
  p1 := 1
  hp := prime1_one
  hch := rfl
  e := 1
  hQ := rfl

/-- **Fields of characteristic 2 with ℓ ∣ |F^×|.** -/
theorem ell_two (l1 : Nat) (hl : LibPrimePow.Prime (l1 + 1)) (hne : l1 + 1 ≠ 2) :
    ∃ T : Type, ∃ G : FFData T, G.p1 = 1 ∧ ∃ M, usz G = (l1 + 1) * M := by
  have hl1 : 1 ≤ l1 := Nat.le_of_succ_le_succ hl.1
  obtain ⟨T, G, hpG, D, k1, hD, hG⟩ := LibMixTower.deg_mult f2Data rfl l1 l1 (Nat.le_refl l1) hl1
  have hnd : ¬ (l1 + 1) ∣ 2 := fun hd =>
    match prime1_one (l1 + 1) hd with
    | Or.inl h1 => LibMixTower.not_one hl1 h1
    | Or.inr h2 => hne h2
  obtain ⟨M, hM⟩ := LibKumStepNat.step_nat l1 hl 2 hnd D k1 hD
  refine ⟨T, G, hpG, M, Nat.succ.inj ?_⟩
  show usz G + 1 = (l1 + 1) * M + 1
  rw [hG, ← hM]; rfl

end LibF2Data

#print axioms LibF2Data.f2R
#print axioms LibF2Data.prime1_one
#print axioms LibF2Data.f2Data
#print axioms LibF2Data.ell_two

#print axioms LibF2Data.f2_comp
#print axioms LibF2Data.f2_dist0
#print axioms LibF2Data.f2_dist
#print axioms LibF2Data.f2_nozd
#print axioms LibF2Data.f2_U
