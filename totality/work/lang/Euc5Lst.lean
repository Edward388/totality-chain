/-
  lang/Euc5Lst — T49 (ℓ = 5, symbols step 2): **factor lists in the group-ring frame**. A nonzero x ∈ ℤ[ζ_5] is a
  product of a list of units and irreducibles (Euc5Fact); for α ∈ V Int 5 with red α ≠ 0 the lifts αs of such a list for
  red α satisfy phz(prodV αs) = phz(α) at every root z of Φ_5 (Euc5Ev), the form used by EisFProd.
    prodC, AllP, prodC_app, allP_app, fac_list, mem_map_lift, phz_prodV, phz_red_lift, alpha_list
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Euc5Ev
import lang.EisAlphaMul

namespace Euc5Lst

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob GEval CharSumGen
open LibRing (castZ castN)
open Euc5Bal Euc5Fact Euc5Ev

def prodC : List (Int × Int × Int × Int) → Int × Int × Int × Int
  | [] => (Cyclo5.cyc5 LibInt.intR).one
  | a :: as => (Cyclo5.cyc5 LibInt.intR).mul a (prodC as)

def AllP (P : Int × Int × Int × Int → Prop) : List (Int × Int × Int × Int) → Prop
  | [] => True
  | a :: as => P a ∧ AllP P as

theorem prodC_app : ∀ L1 L2 : List (Int × Int × Int × Int), prodC (L1 ++ L2) = (Cyclo5.cyc5 LibInt.intR).mul (prodC L1) (prodC L2)
  | [], L2 => by
    show prodC L2 = (Cyclo5.cyc5 LibInt.intR).mul (Cyclo5.cyc5 LibInt.intR).one (prodC L2)
    lib_ring
  | a :: L1, L2 => by
    show (Cyclo5.cyc5 LibInt.intR).mul a (prodC (L1 ++ L2)) = (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul a (prodC L1)) (prodC L2)
    rw [prodC_app L1 L2]
    lib_ring

theorem allP_app (P : Int × Int × Int × Int → Prop) : ∀ L1 L2, AllP P L1 → AllP P L2 → AllP P (L1 ++ L2)
  | [], _, _, h2 => h2
  | _ :: L1, L2, h1, h2 => ⟨h1.1, allP_app P L1 L2 h1.2 h2⟩

/-- **A factor list of units and irreducibles.** -/
theorem fac_list (x : Int × Int × Int × Int) (h : Fac x) :
    ∃ L, prodC L = x ∧ AllP (fun a => Nq a = 1 ∨ Irr a) L := by
  induction h with
  | unit x hx => exact ⟨[x], by show (Cyclo5.cyc5 LibInt.intR).mul x (Cyclo5.cyc5 LibInt.intR).one = x; lib_ring, ⟨Or.inl hx, trivial⟩⟩
  | irr x hx => exact ⟨[x], by show (Cyclo5.cyc5 LibInt.intR).mul x (Cyclo5.cyc5 LibInt.intR).one = x; lib_ring, ⟨Or.inr hx, trivial⟩⟩
  | mul x y _ _ ihx ihy =>
    match ihx, ihy with
    | ⟨L1, h1, a1⟩, ⟨L2, h2, a2⟩ => exact ⟨L1 ++ L2, by rw [prodC_app, h1, h2], allP_app _ L1 L2 a1 a2⟩

theorem mem_map_lift (P : Int × Int × Int × Int → Prop) :
    ∀ L, AllP P L → ∀ a, a ∈ L.map Euc5Ev.lift → ∃ b, a = Euc5Ev.lift b ∧ P b
  | [], _, _, h => nomatch h
  | b :: L, hP, a, h =>
    have h2 : List.Mem a (Euc5Ev.lift b :: L.map Euc5Ev.lift) := h
    match a, h2 with
    | _, .head _ => ⟨b, rfl, hP.1⟩
    | a, .tail _ h' => mem_map_lift P L hP.2 a h'

theorem phz_prodV {S : Type} (E : CRing S) (z : S) (hz : Phi E z) :
    ∀ L : List (Int × Int × Int × Int), CycEis.phz E 4 z (EisAlphaMul.prodV 3 (L.map Euc5Ev.lift)) = CycEis.phz E 4 z (Euc5Ev.lift (prodC L))
  | [] => by
    show CycEis.phz E 4 z (gring LibInt.intR 4).one = _
    rw [CycEis.phz_one, phz_lift E z hz]
    show E.one = E.add (E.add (E.add (E.add E.one E.zero) (E.mul E.zero z)) (E.mul E.zero (E.mul z z))) (E.mul E.zero (E.mul (E.mul z z) z))
    lib_ring
  | a :: L => by
    show CycEis.phz E 4 z ((gring LibInt.intR 4).mul (Euc5Ev.lift a) (EisAlphaMul.prodV 3 (L.map Euc5Ev.lift))) = _
    rw [CycEis.phz_mul E 4 z (z5 E z hz), phz_prodV E z hz L, ← CycEis.phz_mul E 4 z (z5 E z hz), phz_lift_mul E z hz]
    rfl

theorem phz_red_lift {S : Type} (E : CRing S) (z : S) (hz : Phi E z) (v : V Int 5) :
    CycEis.phz E 4 z (Euc5Ev.lift (red v)) = CycEis.phz E 4 z v := by
  rw [phz_lift E z hz, phz_ev E z hz]

/-- **α ∈ V Int 5 with red α ≠ 0: lifts of units and irreducibles whose product has the same phz.** -/
theorem alpha_list (α : V Int 5) (n : Nat) (hn : Nq (red α) = Int.ofNat (n + 1)) :
    ∃ αs : List (V Int 5), (∀ a, a ∈ αs → ∃ b, a = Euc5Ev.lift b ∧ (Nq b = 1 ∨ Irr b)) ∧
      ∀ {S : Type} (E : CRing S) (z : S), Phi E z →
        CycEis.phz E 4 z (EisAlphaMul.prodV 3 αs) = CycEis.phz E 4 z α :=
  match fac_list (red α) (fac_all (red α) n hn) with
  | ⟨L, hL, hA⟩ => ⟨L.map Euc5Ev.lift, mem_map_lift _ L hA, fun E z hz => by
      rw [phz_prodV E z hz L, hL, phz_red_lift E z hz]⟩

end Euc5Lst

#print axioms Euc5Lst.prodC
#print axioms Euc5Lst.AllP
#print axioms Euc5Lst.prodC_app
#print axioms Euc5Lst.allP_app
#print axioms Euc5Lst.fac_list
#print axioms Euc5Lst.mem_map_lift
#print axioms Euc5Lst.phz_prodV
#print axioms Euc5Lst.phz_red_lift
#print axioms Euc5Lst.alpha_list
