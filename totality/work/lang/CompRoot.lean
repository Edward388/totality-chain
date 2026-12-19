/-
  lang/CompRoot — an element near θ is an approximate root of G (LGL P2d-0, K7c, MG9d-3c-3h). In
  Q = ℤ[y]/(G), G = h ++ [1] monic of degree n + 1, let b ∈ Q have coordinates congruent to those of θ modulo M.
  Its transposed multiplication matrix has charPoly ≡ G (mod M) (lang/CompCong.cp_near), and b is a root of that
  characteristic polynomial (lang/CompCH.cayley_hamilton). Writing G = charPoly + M E coefficientwise (split, with
  the congruence turned into an integer polynomial E without choice: the witnesses are taken inside the proof of an
  existential), evaluation at b gives
      G (b) = M · E (b)   in Q, for some E ∈ ℤ[x]                                                  (near_root)
  so b is a root of G modulo M in the layer.
    fixk, split_nilL, split_nilR, split, near_root
  Lean 4 core plus lang/CompCH, lang/CompCong, lang/ZPDeg; proofs by hand (lib_int), no axioms.
-/
import lang.CompCH
import lang.CompCong
import lang.ZPDeg
import lib.IntRing

namespace CompRoot

open DetChain LibRing
open LibInt (intR)
open NumField (ZP cf PEqMod addZ scZ)
open ZPDeg (cf_nil cf_addZ cf_scZ)
open GalRep (charPoly)
open DetPEval (evR)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open LocDich (intZT)
open CompMul (mulMatT)

section
variable (M : Int)

theorem fixk (a b k : Int) (e : a - b = M * k) : b = a + M * -k := by
  have e2 : b = a - (a - b) := by lib_int
  rw [e2, e]
  lib_int

theorem split_nilL : ∀ q : ZP, PEqMod M [] q → Exists fun E : ZP => ∀ i, cf q i = cf [] i + M * cf E i
  | [], _ => ⟨[], fun i => by rw [cf_nil]; lib_int⟩
  | b :: q, h => by
    obtain ⟨k0, e0⟩ := h 0
    obtain ⟨E, hE⟩ := split_nilL q (fun i => match h (i + 1) with
      | ⟨k, e⟩ => ⟨k, by
        rw [cf_nil] at e
        rw [cf_nil]
        exact e⟩)
    exact ⟨(-k0) :: E, fun i => match i with
      | 0 => fixk M (cf [] 0) (cf (b :: q) 0) k0 e0
      | j + 1 => by
        have e := hE j
        rw [cf_nil] at e
        rw [cf_nil]
        exact e⟩

theorem split_nilR : ∀ p : ZP, PEqMod M p [] → Exists fun E : ZP => ∀ i, cf [] i = cf p i + M * cf E i
  | [], _ => ⟨[], fun i => by rw [cf_nil]; lib_int⟩
  | a :: p, h => by
    obtain ⟨k0, e0⟩ := h 0
    obtain ⟨E, hE⟩ := split_nilR p (fun i => match h (i + 1) with
      | ⟨k, e⟩ => ⟨k, by
        rw [cf_nil] at e
        rw [cf_nil]
        exact e⟩)
    exact ⟨(-k0) :: E, fun i => match i with
      | 0 => fixk M (cf (a :: p) 0) (cf [] 0) k0 e0
      | j + 1 => by
        have e := hE j
        rw [cf_nil] at e
        rw [cf_nil]
        exact e⟩

/-- **a congruence modulo M as an integer polynomial**: q = p + M E coefficientwise. -/
theorem split : ∀ p q : ZP, PEqMod M p q → Exists fun E : ZP => ∀ i, cf q i = cf p i + M * cf E i
  | [], q, h => split_nilL M q h
  | a :: p, [], h => split_nilR M (a :: p) h
  | a :: p, b :: q, h => by
    obtain ⟨k0, e0⟩ := h 0
    obtain ⟨E, hE⟩ := split p q (fun i => h (i + 1))
    exact ⟨(-k0) :: E, fun i => match i with
      | 0 => fixk M a b k0 e0
      | j + 1 => hE j⟩

end

/-- **near θ ⇒ approximate root of G**: G (b) = M · E (b) in ℤ[y]/(G). -/
theorem near_root (h : List Int) (n : Nat) (hn : h.length = n + 1) (M : Int) (b : QT intR intZT h)
    (k : Nat → Int)
    (hk : ∀ s, MulMat.coord intR intZT h s b = MulMat.coord intR intZT h s (theta intR intZT h) + M * k s) :
    Exists fun E : ZP => evR (qRing intR intZT h) (iota intR intZT h) b (h ++ [1])
      = (qRing intR intZT h).mul ((iota intR intZT h).f M) (evR (qRing intR intZT h) (iota intR intZT h) b E) := by
  obtain ⟨E, hE⟩ := split M (charPoly (n + 1) (mulMatT h b)) (h ++ [1]) (CompCong.cp_near h n hn M b k hk)
  refine ⟨E, ?_⟩
  have e1 := DetPEval.evR_cf (qRing intR intZT h) (iota intR intZT h) b (h ++ [1])
    (addZ (charPoly (n + 1) (mulMatT h b)) (scZ M E)) (fun i => by
      rw [cf_addZ, cf_scZ]
      exact hE i)
  rw [e1, DetPEval.evR_addZ, DetPEval.evR_scZ, CompCH.cayley_hamilton h n b hn]
  exact (qRing intR intZT h).zero_add _

end CompRoot

#print axioms CompRoot.fixk
#print axioms CompRoot.split_nilL
#print axioms CompRoot.split_nilR
#print axioms CompRoot.split
#print axioms CompRoot.near_root
