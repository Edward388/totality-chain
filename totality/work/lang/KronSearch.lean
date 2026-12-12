/-
  lang/KronSearch — Kronecker's finite search for a monic factor of an integer polynomial (TowerExists step T4,
  number-field route, step K6c-3). For each degree d = m, m − 1, …, 1: take the nodes x_0, …, x_d at which f is
  not zero (lang/KronNodes2), run through the product of the signed divisor lists of f(x_i) (lang/KronCand), form
  the Newton interpolant over ℚ of each value tuple, keep its first d numerators as a candidate g, and accept g when
  it has length d and f leaves remainder 0 modulo g ++ [1] (lang/KronDivZ.divTest).
    candG, cands             the candidate built from a value tuple; all candidates of degree d
    eqN, eqN_sound, eqN_refl equality test on Nat by structural recursion
    okC                      the acceptance test (length d and divTest)
    findL, findL_some, findL_of_mem
                             the first list entry passing a test; soundness and completeness of the scan
    orO, searchD             the search over d = m, …, 1
    search_sound             searchD f m = some g ⇒ g has length d with 1 ≤ d ≤ m and divTest g f
  Lean 4 core plus lang/KronDivZ, lang/KronNodes2 and lang/KronCand; proofs by hand, no axioms.
-/
import lang.KronDivZ
import lang.KronNodes2
import lang.KronCand

namespace KronSearch

open NumField (ZP)
open LibRat (ratR)
open RatFieldT (ratFT)
open KronCast (castQ numL and_left and_right)
open KronDivZ (divTest)
open KronSDivs (prodL)
open KronCand (valLists)

/-- the candidate from a value tuple vs at the nodes xs: the first d numerators of the interpolant over ℚ. -/
def candG (xs : List Int) (d : Nat) (vs : List Int) : ZP :=
  (numL (KronInterp.interp ratR ratFT (xs.map castQ) (vs.map castQ))).take d

/-- all candidates of degree d. -/
def cands (f : ZP) (d : Nat) : List ZP :=
  (prodL (valLists f (KronNodes2.nodes f d))).map (candG (KronNodes2.nodes f d) d)

def eqN : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => eqN a b

theorem eqN_sound : ∀ a b : Nat, eqN a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (eqN_sound a b h)

theorem eqN_refl : ∀ a : Nat, eqN a a = true
  | 0 => rfl
  | a + 1 => eqN_refl a

/-- the acceptance test. -/
def okC (f : ZP) (d : Nat) (g : ZP) : Bool := eqN g.length d && divTest g f

/-- the first entry passing p. -/
def findL (p : ZP → Bool) : List ZP → Option ZP
  | [] => none
  | g :: gs => cond (p g) (some g) (findL p gs)

theorem findL_some (p : ZP → Bool) : ∀ (gs : List ZP) (g : ZP), findL p gs = some g → p g = true
  | [], g, h => by
    have h' : (none : Option ZP) = some g := h
    exact nomatch h'
  | a :: gs, g, h => by
    cases hp : p a with
    | true =>
      have h' : cond (p a) (some a) (findL p gs) = some g := h
      rw [hp] at h'
      have h2 : some a = some g := h'
      have e : a = g := Option.some.inj h2
      exact e ▸ hp
    | false =>
      have h' : cond (p a) (some a) (findL p gs) = some g := h
      rw [hp] at h'
      exact findL_some p gs g h'

theorem findL_of_mem (p : ZP → Bool) : ∀ (gs : List ZP) (g : ZP), List.Mem g gs → p g = true →
    Exists fun g' => findL p gs = some g'
  | [], _, h, _ => nomatch h
  | a :: gs, g, hm, hg => by
    cases hp : p a with
    | true => exact ⟨a, (congrArg (fun b => cond b (some a) (findL p gs)) hp).trans rfl⟩
    | false =>
      cases hm with
      | head => exact Bool.noConfusion (hp.symm.trans hg)
      | tail _ ht =>
        match findL_of_mem p gs g ht hg with
        | ⟨g', e⟩ => exact ⟨g', (congrArg (fun b => cond b (some a) (findL p gs)) hp).trans e⟩

def orO : Option ZP → Option ZP → Option ZP
  | some g, _ => some g
  | none, o => o

/-- the search over the degrees m, m − 1, …, 1. -/
def searchD (f : ZP) : Nat → Option ZP
  | 0 => none
  | d + 1 => orO (findL (okC f (d + 1)) (cands f (d + 1))) (searchD f d)

/-- **soundness of the search**. -/
theorem search_sound (f : ZP) : ∀ (m : Nat) (g : ZP), searchD f m = some g →
    Exists fun d => 1 ≤ d ∧ d ≤ m ∧ g.length = d ∧ divTest g f = true
  | 0, g, h => by
    have h' : (none : Option ZP) = some g := h
    exact nomatch h'
  | d + 1, g, h => by
    have h' : orO (findL (okC f (d + 1)) (cands f (d + 1))) (searchD f d) = some g := h
    cases hf : findL (okC f (d + 1)) (cands f (d + 1)) with
    | some g0 =>
      rw [hf] at h'
      have h2 : some g0 = some g := h'
      have e : g0 = g := Option.some.inj h2
      have ok : okC f (d + 1) g0 = true := findL_some _ _ _ hf
      rw [e] at ok
      exact ⟨d + 1, Nat.succ_le_succ (Nat.zero_le d), Nat.le_refl _,
        eqN_sound _ _ (and_left (eqN g.length (d + 1)) (divTest g f) ok),
        and_right (eqN g.length (d + 1)) (divTest g f) ok⟩
    | none =>
      rw [hf] at h'
      have h2 : searchD f d = some g := h'
      match search_sound f d g h2 with
      | ⟨d', h1, hd, h3, h4⟩ => exact ⟨d', h1, Nat.le_succ_of_le hd, h3, h4⟩

end KronSearch

#print axioms KronSearch.candG
#print axioms KronSearch.cands
#print axioms KronSearch.eqN
#print axioms KronSearch.eqN_sound
#print axioms KronSearch.eqN_refl
#print axioms KronSearch.okC
#print axioms KronSearch.findL
#print axioms KronSearch.findL_some
#print axioms KronSearch.findL_of_mem
#print axioms KronSearch.orO
#print axioms KronSearch.searchD
#print axioms KronSearch.search_sound
