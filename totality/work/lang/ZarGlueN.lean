/-
  lang/ZarGlueN — LGL Shimura step, piece E2 (gluing on a finite cover by basic opens). Let Σ a_i f_i = 1 and let
  x_i / f_i^n be sections on D(f_i), compatible on the overlaps in the cleared form f_j^n x_i = f_i^n x_j. With the
  coefficients Σ C_i f_i^n = 1 of lang/PowPartN, the global section s = Σ C_i x_i satisfies, for every (g, y)
  compatible with the whole family,
      g^n s = y · Σ C_i f_i^n = y                                              (glue_at, zar_glueN)
  in particular f_j^n s = x_j: s restricts to x_j / f_j^n on each D(f_j). With lang/ZarSepN.zar_uniqueN (sections
  agreeing on every piece are equal) this is the sheaf condition for the structure presheaf on finite basic covers,
  extending lang/ZarGlue from two opens.
    gsum, Compat, glue_at, zar_glueN
  Lean 4 core plus lang/PowPartN; proofs by hand (lib_ring), no axioms.
-/
import lang.PowPartN

namespace ZarGlueN

open DetChain LibRing FrobTrace2 ZarSepN PowPartN

section
variable {R : Type} (K : CRing R)

/-- Σ C_i x_i along the cover. -/
def gsum : List R → List (R × R) → List R → R
  | C :: Cs, _ :: ps, x :: xs => K.add (K.mul C x) (gsum Cs ps xs)
  | [], _, _ => K.zero
  | _ :: _, [], _ => K.zero
  | _ :: _, _ :: _, [] => K.zero

/-- g^n x_i = f_i^n y for every piece (x_i, f_i) of the family (the family has a section for each piece). -/
def Compat (n : Nat) (g y : R) : List (R × R) → List R → Prop
  | p :: ps, x :: xs => K.mul (powR K g n) x = K.mul (powR K p.2 n) y ∧ Compat n g y ps xs
  | [], _ => True
  | _ :: _, [] => False

/-- **g^n Σ C_i x_i = y Σ C_i f_i^n for (g, y) compatible with the family.** -/
theorem glue_at (n : Nat) (g y : R) : ∀ (Cs : List R) (cs : List (R × R)) (xs : List R),
    Compat K n g y cs xs → K.mul (powR K g n) (gsum K Cs cs xs) = K.mul y (wsum K n Cs cs)
  | C :: Cs, p :: ps, x :: xs, h => by
    show K.mul (powR K g n) (K.add (K.mul C x) (gsum K Cs ps xs))
      = K.mul y (K.add (K.mul C (powR K p.2 n)) (wsum K n Cs ps))
    have e : K.mul (powR K g n) (K.add (K.mul C x) (gsum K Cs ps xs))
        = K.add (K.mul C (K.mul (powR K g n) x)) (K.mul (powR K g n) (gsum K Cs ps xs)) := by lib_ring
    rw [e, h.1, glue_at n g y Cs ps xs h.2]
    lib_ring
  | [], _, _, _ => by
    show K.mul (powR K g n) K.zero = K.mul y K.zero
    lib_ring
  | _ :: _, [], _, _ => by
    show K.mul (powR K g n) K.zero = K.mul y K.zero
    lib_ring
  | _ :: _, _ :: _, [], h => absurd h (fun h0 => h0)

/-- **compatible sections on a finite basic cover glue: one s with g^n s = y for every compatible (g, y).** -/
theorem zar_glueN (cs : List (R × R)) (h1 : lc K cs = K.one) (n : Nat) (xs : List R) :
    Exists fun s : R => ∀ g y, Compat K n g y cs xs → K.mul (powR K g n) s = y := by
  obtain ⟨Cs, hC⟩ := pow_partN K n cs h1
  refine ⟨gsum K Cs cs xs, fun g y h => ?_⟩
  rw [glue_at K n g y Cs cs xs h, hC]
  lib_ring

end

end ZarGlueN

#print axioms ZarGlueN.gsum
#print axioms ZarGlueN.Compat
#print axioms ZarGlueN.glue_at
#print axioms ZarGlueN.zar_glueN
