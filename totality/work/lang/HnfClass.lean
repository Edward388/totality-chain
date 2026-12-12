/-
  lang/HnfClass — T51 / G4 (b1) at all n, (sw4) part (b′): **for m = M + 1 > 0 and N c + 1 = m t, t ≥ 1, so the unimodular
  form (t, −c, m) of lang/HnfUnimod is, in a suitable basis, N(x + B y) + N(y) or (2, θ, 2)** (lang/HermFinal.final).
    pos_t, class2
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.HnfUnimod
import lang.HermFinal
import lib.IntRing

namespace HnfClass

open Euc11 (en nrm)
open HermRed (ml)
open HermChange (Hi add)

theorem pos_t (M : Nat) (t : Int) (c : Int × Int) (ht : en c + 1 = ((M + 1 : Nat) : Int) * t) :
    ∃ a0 : Nat, t = ((a0 + 1 : Nat) : Int) := by
  rw [← Euc11.nrm_cast c] at ht
  have h' : Int.ofNat (nrm c + 1) = Int.ofNat (M + 1) * t := ht
  cases t with
  | ofNat k =>
    cases k with
    | zero =>
      have e : Int.ofNat (M + 1) * Int.ofNat 0 = Int.ofNat 0 := rfl
      rw [e] at h'
      exact Nat.noConfusion (Int.ofNat.inj h')
    | succ a => exact ⟨a, rfl⟩
  | negSucc j =>
    have e : Int.ofNat (M + 1) * Int.negSucc j = Int.negSucc ((M + 1) * j + M) := rfl
    rw [e] at h'
    exact Int.noConfusion h'

theorem class2 (M : Nat) (t : Int) (c : Int × Int) (ht : en c + 1 = ((M + 1 : Nat) : Int) * t) :
    (∃ u1 u2 w1 w2 Bv : Int × Int, ∀ x y : Int × Int,
      Hi t (HnfUnimod.neg c) ((M + 1 : Nat) : Int) (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2))
        = en (add x (ml Bv y)) + en y) ∨
    (∃ u1 u2 w1 w2 : Int × Int, ∀ x y : Int × Int,
      Hi t (HnfUnimod.neg c) ((M + 1 : Nat) : Int) (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2))
        = Hi 2 (0, 1) 2 x y) := by
  obtain ⟨a0, hA⟩ := pos_t M t c ht
  have hE := HnfUnimod.unimod c ((M + 1 : Nat) : Int) t ht
  rw [hA] at hE ⊢
  exact HermFinal.final a0 (M + 1) (HnfUnimod.neg c) hE

end HnfClass

#print axioms HnfClass.pos_t
#print axioms HnfClass.class2
