/-
  lang/Euc7Lst — T49 (ℓ = 7, symbols step 3): **factor lists in the group-ring frame**. A nonzero x ∈ ℤ[ζ_7] is a
  product of a list of units and irreducibles (Euc7Fact); for α ∈ V Int 7 with red α ≠ 0 the lifts αs of such a list for
  red α satisfy phz(prodV αs) = phz(α) at every root z of Φ_7 (Euc7Ev), the form used by EisFProd.
    prodC, AllP, prodC_app, allP_app, fac_list, mem_map_lift, phz_prodV, phz_red_lift, alpha_list
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Euc7Ev
import lang.Euc7Fact
import lang.EisAlphaMul

namespace Euc7Lst

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob GEval CharSumGen
open LibRing (castZ castN)
open Euc7Gal Euc7Nm Euc7Fact Euc7Ev

def prodC : List (Z7) → Z7
  | [] => C7.one
  | a :: as => C7.mul a (prodC as)

def AllP (P : Z7 → Prop) : List (Z7) → Prop
  | [] => True
  | a :: as => P a ∧ AllP P as

theorem prodC_app : ∀ L1 L2 : List (Z7), prodC (L1 ++ L2) = C7.mul (prodC L1) (prodC L2)
  | [], L2 => by
    show prodC L2 = C7.mul C7.one (prodC L2)
    lib_ring
  | a :: L1, L2 => by
    show C7.mul a (prodC (L1 ++ L2)) = C7.mul (C7.mul a (prodC L1)) (prodC L2)
    rw [prodC_app L1 L2]
    lib_ring

theorem allP_app (P : Z7 → Prop) : ∀ L1 L2, AllP P L1 → AllP P L2 → AllP P (L1 ++ L2)
  | [], _, _, h2 => h2
  | _ :: L1, L2, h1, h2 => ⟨h1.1, allP_app P L1 L2 h1.2 h2⟩

/-- **A factor list of units and irreducibles.** -/
theorem fac_list (x : Z7) (h : Fac x) :
    ∃ L, prodC L = x ∧ AllP (fun a => Euc7Div.NN a = 1 ∨ Irr a) L := by
  induction h with
  | unit x hx => exact ⟨[x], by show C7.mul x C7.one = x; lib_ring, ⟨Or.inl hx, trivial⟩⟩
  | irr x hx => exact ⟨[x], by show C7.mul x C7.one = x; lib_ring, ⟨Or.inr hx, trivial⟩⟩
  | mul x y _ _ ihx ihy =>
    match ihx, ihy with
    | ⟨L1, h1, a1⟩, ⟨L2, h2, a2⟩ => exact ⟨L1 ++ L2, by rw [prodC_app, h1, h2], allP_app _ L1 L2 a1 a2⟩

theorem mem_map_lift (P : Z7 → Prop) :
    ∀ L, AllP P L → ∀ a, a ∈ L.map Euc7Ev.lift → ∃ b, a = Euc7Ev.lift b ∧ P b
  | [], _, _, h => nomatch h
  | b :: L, hP, a, h =>
    have h2 : List.Mem a (Euc7Ev.lift b :: L.map Euc7Ev.lift) := h
    match a, h2 with
    | _, .head _ => ⟨b, rfl, hP.1⟩
    | a, .tail _ h' => mem_map_lift P L hP.2 a h'

theorem phz_prodV {S : Type} (E : CRing S) (z : S) (hz : Phi E z) :
    ∀ L : List (Z7), CycEis.phz E 6 z (EisAlphaMul.prodV 5 (L.map Euc7Ev.lift)) = CycEis.phz E 6 z (Euc7Ev.lift (prodC L))
  | [] => by
    show CycEis.phz E 6 z (gring LibInt.intR 6).one = _
    rw [CycEis.phz_one, phz_lift E z hz]
    show E.one = (E.add (E.add (E.add (E.add (E.add (E.add E.one E.zero) (E.mul E.zero z)) (E.mul E.zero (E.mul z z))) (E.mul E.zero (E.mul (E.mul z z) z))) (E.mul E.zero (E.mul (E.mul (E.mul z z) z) z))) (E.mul E.zero (E.mul (E.mul (E.mul (E.mul z z) z) z) z)))
    lib_ring
  | a :: L => by
    show CycEis.phz E 6 z ((gring LibInt.intR 6).mul (Euc7Ev.lift a) (EisAlphaMul.prodV 5 (L.map Euc7Ev.lift))) = _
    rw [CycEis.phz_mul E 6 z (z7 E z hz), phz_prodV E z hz L, ← CycEis.phz_mul E 6 z (z7 E z hz), phz_lift_mul E z hz]
    rfl

theorem phz_red_lift {S : Type} (E : CRing S) (z : S) (hz : Phi E z) (v : V Int 7) :
    CycEis.phz E 6 z (Euc7Ev.lift (red v)) = CycEis.phz E 6 z v := by
  rw [phz_lift E z hz, phz_ev E z hz]

/-- **α ∈ V Int 7 with red α ≠ 0: lifts of units and irreducibles whose product has the same phz.** -/
theorem alpha_list (α : V Int 7) (n : Nat) (hn : Euc7Div.NN (red α) = Int.ofNat (n + 1)) :
    ∃ αs : List (V Int 7), (∀ a, a ∈ αs → ∃ b, a = Euc7Ev.lift b ∧ (Euc7Div.NN b = 1 ∨ Irr b)) ∧
      ∀ {S : Type} (E : CRing S) (z : S), Phi E z →
        CycEis.phz E 6 z (EisAlphaMul.prodV 5 αs) = CycEis.phz E 6 z α :=
  match fac_list (red α) (fac_all (red α) n hn) with
  | ⟨L, hL, hA⟩ => ⟨L.map Euc7Ev.lift, mem_map_lift _ L hA, fun E z hz => by
      rw [phz_prodV E z hz L, hL, phz_red_lift E z hz]⟩

end Euc7Lst

#print axioms Euc7Lst.prodC
#print axioms Euc7Lst.AllP
#print axioms Euc7Lst.prodC_app
#print axioms Euc7Lst.allP_app
#print axioms Euc7Lst.fac_list
#print axioms Euc7Lst.mem_map_lift
#print axioms Euc7Lst.phz_prodV
#print axioms Euc7Lst.phz_red_lift
#print axioms Euc7Lst.alpha_list
