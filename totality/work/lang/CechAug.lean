/-
  lang/CechAug — LGL Shimura step, pieces E2–E3 (augmentation and H^0): global sections g ∈ F(X) (X = U_[] ) restrict
  to a family aug g with (aug g)_i = g|U_i, and aug g is a Čech 0-cocycle (aug_cocycle, from res ∘ res = res).
  A presheaf is a sheaf for the cover when every 0-cocycle comes from a global section (IsSheaf); then
  0-cocycles are exactly the families aug g (h0_iff), i.e. Čech H^0 = F(X).
    aug, aug_cocycle, IsSheaf, h0_iff
  Lean 4 core plus lang/CechCx; proofs by hand (lib_ring), no axioms.
-/
import lang.CechCx

namespace CechAug

open DetChain LibRing CechCx

section
variable {R : Type} (K : CRing R)

/-- (aug g)_i = g|U_i. -/
def aug (res : List Nat → List Nat → R → R) (g : R) (i : Nat) : R := res [] [i] g

/-- **restrictions of a global section form a 0-cocycle.** -/
theorem aug_cocycle (res : List Nat → List Nat → R → R) (htr : ∀ s t u a, res t u (res s t a) = res s u a)
    (g : R) (i j : Nat) : d0 K res (aug res g) i j = K.zero := by
  show K.add (res [j] [i, j] (res [] [j] g)) (K.neg (res [i] [i, j] (res [] [i] g))) = K.zero
  rw [htr [] [j] [i, j] g, htr [] [i] [i, j] g]
  lib_ring

/-- the sheaf condition for the cover: every 0-cocycle comes from a global section. -/
def IsSheaf (res : List Nat → List Nat → R → R) : Prop :=
  ∀ c : Nat → R, (∀ i j, d0 K res c i j = K.zero) → Exists fun g : R => ∀ i, aug res g i = c i

/-- **for a sheaf, the 0-cocycles are exactly the restrictions of global sections.** -/
theorem h0_iff (res : List Nat → List Nat → R → R) (htr : ∀ s t u a, res t u (res s t a) = res s u a)
    (hs : IsSheaf K res) (c : Nat → R) :
    ((∀ i j, d0 K res c i j = K.zero) → Exists fun g : R => ∀ i, aug res g i = c i) ∧
    ((Exists fun g : R => ∀ i, aug res g i = c i) → ∀ i j, d0 K res c i j = K.zero) :=
  ⟨hs c, fun ⟨g, hg⟩ i j => by
    have e := aug_cocycle K res htr g i j
    rw [show d0 K res (aug res g) i j = d0 K res c i j from by
      show K.add (res [j] [i, j] (aug res g j)) (K.neg (res [i] [i, j] (aug res g i)))
        = K.add (res [j] [i, j] (c j)) (K.neg (res [i] [i, j] (c i)))
      rw [hg j, hg i]] at e
    exact e⟩

end

end CechAug

#print axioms CechAug.aug
#print axioms CechAug.aug_cocycle
#print axioms CechAug.IsSheaf
#print axioms CechAug.h0_iff
