/-
  lang/GoodT — a good parameter from a unit at 0 (LGL P2d-0, T4, good shift). Let S be a field with a zero test
  and no zero divisors, 1 ≠ 0, and N a norm-down for φ : S → T (lang/NormDown). If P is a list over T with
  P(φ 0) a unit, there is a bound M such that every list of more than M pairwise distinct elements of S contains
  an x with P(φ x) a unit.                                                                      (good_t)
  (The norm polynomial P' of P has P'(0) = nrm(P(φ 0)) a unit, so P' ≠ 0 has at most |P'| roots.)
    bcase, ev_allZ, find_nz, good_t
  Lean 4 core plus lang/NormDown and lang/ResEuclid; proofs by hand (lib_ring), no axioms.
-/
import lang.NormDown
import lang.ResEuclid

namespace GoodT

open DetChain
open LibPoly (ev AllZ Dist allZ_of_roots)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest)
open ResEuclid (FieldT)
open SplitUnit (Unit)
open NormDown (ND)

theorem bcase (b : Bool) : b = true ∨ b = false := by
  cases b with
  | false => exact Or.inr rfl
  | true => exact Or.inl rfl

variable {S : Type} (KS : CRing S)

theorem ev_allZ (x : S) : ∀ p : List S, AllZ KS p → ev KS p x = KS.zero
  | [], _ => rfl
  | c :: p, h => by
    show KS.add c (KS.mul x (ev KS p x)) = KS.zero
    rw [h.1, ev_allZ x p h.2, mul_zero KS, KS.zero_add]

/-- either some x in l has a nonzero value, or all values vanish. -/
theorem find_nz (Z : ZTest KS) (p : List S) : ∀ l : List S,
    (Exists fun x => x ∈ l ∧ Z.isZ (ev KS p x) = false) ∨ (∀ x, x ∈ l → ev KS p x = KS.zero)
  | [] => Or.inr (fun _ hx => nomatch hx)
  | a :: l => by
    cases bcase (Z.isZ (ev KS p a)) with
    | inr hf => exact Or.inl ⟨a, List.Mem.head l, hf⟩
    | inl ht =>
      cases find_nz Z p l with
      | inl hx => cases hx with
        | intro x hx => exact Or.inl ⟨x, List.Mem.tail a hx.1, hx.2⟩
      | inr hall => exact Or.inr (fun x hx => by
          cases hx with
          | head => exact Z.sound _ ht
          | tail _ hm => exact hall x hm)

/-- **a good parameter**. -/
theorem good_t {T : Type} (F : FieldT KS) (hK : NoZD KS) (h10 : KS.one = KS.zero → False)
    (L : CRing T) (φ : RHom KS L) (N : ND KS L φ) (P : List T) (h0 : Unit L (ev L P (φ.f KS.zero))) :
    Exists fun M : Nat => ∀ l : List S, Dist l → M < l.length →
      Exists fun x => x ∈ l ∧ Unit L (ev L P (φ.f x)) := by
  cases N.poly P with
  | intro P' hP' => exact ⟨P'.length, fun l hd hl => by
      cases find_nz KS F.Z P' l with
      | inl hx => cases hx with
        | intro x hx => exact ⟨x, hx.1, N.unit_of _ (F.inv (ev KS P' x)) (by
            rw [hP', KS.mul_comm]
            exact F.inv_mul _ hx.2)⟩
      | inr hall =>
        have hz := ev_allZ KS KS.zero P' (allZ_of_roots KS hK l P' hd (Nat.le_of_lt hl) hall)
        cases N.of_unit _ h0 with
        | intro w hw =>
          rw [hP', hz, zero_mul' KS] at hw
          exact absurd hw.symm h10⟩

end GoodT

#print axioms GoodT.bcase
#print axioms GoodT.ev_allZ
#print axioms GoodT.find_nz
#print axioms GoodT.good_t
