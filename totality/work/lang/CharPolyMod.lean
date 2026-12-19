/-
  lang/CharPolyMod — congruent integer matrices have congruent characteristic polynomials (LGL P2d-0, K7c, MG9d-3c-3h;
  Frobenius polynomials of GalRep): if A ≡ B (mod m) entrywise then charPoly n A ≡ charPoly n B (mod m) coefficientwise.
  The Laplace expansion GalRep.detP respects entrywise congruences of polynomial matrices (pm_detP).
    pm_refl, pm_symm, pm_add, pm_sc, LMod, MMod, lmod_dropAt, mmod_drop, pm_lapSum, pm_detP, mmod_xMinus,
    charPoly_mod, frob_transfer
  Lean 4 core plus lang/GalRep, lang/IrrEx, lang/ZPDeg, lib/IntRing (lib_int); proofs by hand, no axioms.
-/
import lang.GalRep
import lang.IrrEx
import lang.ZPDeg
import lib.IntRing

namespace CharPolyMod

open NumField GalRep ZPDeg

theorem pm_refl (m : Int) (p : ZP) : PEqMod m p p := fun i => ⟨0, by lib_int⟩

theorem pm_symm (m : Int) (p q : ZP) (h : PEqMod m p q) : PEqMod m q p := fun i =>
  match h i with
  | ⟨k, hk⟩ => ⟨-k, by
      rw [(by lib_int : cf q i - cf p i = -(cf p i - cf q i)), hk]
      lib_int⟩

theorem pm_add (m : Int) (a a' b b' : ZP) (ha : PEqMod m a a') (hb : PEqMod m b b') :
    PEqMod m (addZ a b) (addZ a' b') := fun i =>
  match ha i, hb i with
  | ⟨s, hs⟩, ⟨t, ht⟩ => ⟨s + t, by
      rw [cf_addZ, cf_addZ,
        (by lib_int : cf a i + cf b i - (cf a' i + cf b' i) = (cf a i - cf a' i) + (cf b i - cf b' i)), hs, ht]
      lib_int⟩

theorem pm_sc (m c : Int) (a a' : ZP) (ha : PEqMod m a a') : PEqMod m (scZ c a) (scZ c a') := fun i =>
  match ha i with
  | ⟨s, hs⟩ => ⟨c * s, by
      rw [cf_scZ, cf_scZ, (by lib_int : c * cf a i - c * cf a' i = c * (cf a i - cf a' i)), hs]
      lib_int⟩

/-- two lists of polynomials of the same length, congruent entry by entry modulo m. -/
def LMod (m : Int) : List ZP → List ZP → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: r, b :: s => PEqMod m a b ∧ LMod m r s

/-- two polynomial matrices with the same number of rows, congruent row by row modulo m. -/
def MMod (m : Int) : PMat → PMat → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: r, b :: s => LMod m a b ∧ MMod m r s

theorem lmod_dropAt (m : Int) : ∀ (r s : List ZP) (j : Nat), LMod m r s → LMod m (dropAt r j) (dropAt s j)
  | [], [], _, _ => True.intro
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, 0, h => h.2
  | _ :: r, _ :: s, j + 1, h => ⟨h.1, lmod_dropAt m r s j h.2⟩

theorem mmod_drop (m : Int) (j : Nat) : ∀ (P Q : PMat), MMod m P Q →
    MMod m (P.map (fun row => dropAt row j)) (Q.map (fun row => dropAt row j))
  | [], [], _ => True.intro
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | a :: P, b :: Q, h => ⟨lmod_dropAt m a b j h.1, mmod_drop m j P Q h.2⟩

theorem pm_lapSum (m : Int) (mi mi' : Nat → ZP) (hm : ∀ j, PEqMod m (mi j) (mi' j)) :
    ∀ (r s : List ZP) (j : Nat), LMod m r s → PEqMod m (lapSum mi r j) (lapSum mi' s j)
  | [], [], _, _ => pm_refl m []
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | c :: r, d :: s, j, h =>
    pm_add m _ _ _ _ (pm_sc m _ _ _ (IrrEx.pm_mul2 m c d (mi j) (mi' j) h.1 (hm j)))
      (pm_lapSum m mi mi' hm r s (j + 1) h.2)

/-- **the Laplace determinant respects entrywise congruences.** -/
theorem pm_detP (m : Int) : ∀ (n : Nat) (P Q : PMat), MMod m P Q → PEqMod m (detP n P) (detP n Q)
  | 0, _, _, _ => pm_refl m [1]
  | _ + 1, [], [], _ => pm_refl m [1]
  | _ + 1, [], _ :: _, h => h.elim
  | _ + 1, _ :: _, [], h => h.elim
  | k + 1, r :: rs, t :: ts, h =>
    pm_lapSum m _ _ (fun j => pm_detP m k _ _ (mmod_drop m j rs ts h.2)) r t 0 h.1

theorem lmod_map {α : Type} (m : Int) (f g : α → ZP) (h : ∀ x, PEqMod m (f x) (g x)) :
    ∀ l : List α, LMod m (l.map f) (l.map g)
  | [] => True.intro
  | x :: l => ⟨h x, lmod_map m f g h l⟩

theorem mmod_map {α : Type} (m : Int) (f g : α → List ZP) (h : ∀ x, LMod m (f x) (g x)) :
    ∀ l : List α, MMod m (l.map f) (l.map g)
  | [] => True.intro
  | x :: l => ⟨h x, mmod_map m f g h l⟩

theorem pm_const (m a b : Int) (t : ZP) (h : Exists fun k : Int => a - b = m * k) :
    PEqMod m (-a :: t) (-b :: t) := fun i =>
  match i, h with
  | 0, ⟨k, hk⟩ => ⟨-k, by
      show -a - -b = m * -k
      rw [(by lib_int : -a - -b = -(a - b)), hk]
      lib_int⟩
  | i + 1, _ => ⟨0, by
      show cf t i - cf t i = m * 0
      lib_int⟩

theorem pm_ite (m a b : Int) (h : Exists fun k : Int => a - b = m * k) : ∀ c : Bool,
    PEqMod m (if c = true then [-a, 1] else [-a]) (if c = true then [-b, 1] else [-b])
  | true => pm_const m a b [1] h
  | false => pm_const m a b [] h

theorem mmod_xMinus (m : Int) (n : Nat) (A B : Mat) (h : MatEqMod m A B) :
    MMod m (xMinus n A) (xMinus n B) :=
  mmod_map m _ _ (fun i => lmod_map m _ _ (fun j => pm_ite m (entry A i j) (entry B i j) (h.2 i j) (i == j))
    (List.range n)) (List.range n)

/-- **congruent matrices have congruent characteristic polynomials.** -/
theorem charPoly_mod (m : Int) (n : Nat) (A B : Mat) (h : MatEqMod m A B) :
    PEqMod m (charPoly n A) (charPoly n B) :=
  pm_detP m n _ _ (mmod_xMinus m n A B h)

/-- a Frobenius polynomial modulo m passes to every congruent matrix. -/
theorem frob_transfer (m : Int) (n : Nat) (A B : Mat) (P : ZP) (h : MatEqMod m A B)
    (hA : PEqMod m (charPoly n A) P) : PEqMod m (charPoly n B) P :=
  IrrEx.pm_trans m _ _ _ (pm_symm m _ _ (charPoly_mod m n A B h)) hA

end CharPolyMod

#print axioms CharPolyMod.pm_refl
#print axioms CharPolyMod.pm_symm
#print axioms CharPolyMod.pm_add
#print axioms CharPolyMod.pm_sc
#print axioms CharPolyMod.lmod_dropAt
#print axioms CharPolyMod.mmod_drop
#print axioms CharPolyMod.pm_lapSum
#print axioms CharPolyMod.pm_detP
#print axioms CharPolyMod.lmod_map
#print axioms CharPolyMod.mmod_map
#print axioms CharPolyMod.pm_const
#print axioms CharPolyMod.pm_ite
#print axioms CharPolyMod.mmod_xMinus
#print axioms CharPolyMod.charPoly_mod
#print axioms CharPolyMod.frob_transfer
