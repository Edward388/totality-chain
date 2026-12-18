/-
  lang/PDBall — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction), the base case on the cohomology
  side: a cone has no cohomology in positive degrees, so the cap product on it is injective on classes. A complex X
  (a face-closed predicate on ordered simplices) is a cone on the vertex v when X σ ⇒ X (v :: σ); then every
  (p+1)-cocycle on X is the coboundary of its cone on X (lib/ConeRel.cone_rel), so the cap product with any chain
  of (X, Y) is injective on classes (cone_mono). The closed simplex on the vertex list s, in the ordered model, is
  the predicate wordB s (every vertex of σ lies in s): it is face-closed (closed_word) and a cone on each of its
  vertices (cone_word), so cone_mono applies to it (ball_mono).
    inL, wordB, and_l', and_r', and_t, closed_word, cone_word, cone_mono, ball_mono
  Lean 4 core plus lang/PDCapRel, lib/ConeRel; proofs by hand, no axioms.
-/
import lang.PDCapRel
import lib.ConeRel

namespace PDBall

open DetChain LibRing LibSum SimpCup SimpCob MVGlue LibSimpCap MVCap FiveLemF PDLoc PDRel PDCapRel LibConeVertex

/-- x is one of the entries of l. -/
def inL (x : Nat) : List Nat → Bool
  | [] => false
  | y :: l => Nat.beq x y || inL x l

/-- every vertex of σ lies in s: the closed simplex on s in the ordered model. -/
def wordB (s : List Nat) : List Nat → Bool
  | [] => true
  | x :: σ => inL x s && wordB s σ

theorem and_l' : ∀ a b : Bool, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => h

theorem and_r' : ∀ a b : Bool, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

theorem and_t : ∀ a b : Bool, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, h, _ => h
  | true, false, _, h => h

/-- **the closed simplex is face-closed.** -/
theorem closed_word (s : List Nat) : Closed (wordB s) := fun σ i h => go σ i h
where
  go : ∀ (σ : List Nat) (i : Nat), wordB s σ = true → wordB s (del σ i) = true
    | [], _, h => h
    | x :: σ, 0, h => and_r' (inL x s) (wordB s σ) h
    | x :: σ, i + 1, h => and_t (inL x s) (wordB s (del σ i)) (and_l' (inL x s) (wordB s σ) h)
        (go σ i (and_r' (inL x s) (wordB s σ) h))

/-- **the closed simplex is a cone on each of its vertices.** -/
theorem cone_word (s : List Nat) (v : Nat) (hv : inL v s = true) :
    ∀ σ, wordB s σ = true → wordB s (v :: σ) = true := fun σ h => and_t (inL v s) (wordB s σ) hv h

section
variable {R : Type} (K : CRing R)

/-- **the cap product on a cone is injective on classes in positive degrees.** -/
theorem cone_mono (X Y : List Nat → Bool) (cX : Closed X) (cY : Closed Y) (v : Nat)
    (hv : ∀ σ, X σ = true → X (v :: σ) = true) (p r : Nat) (γ : Chn R) (hS : SuppIn X γ)
    (hbd : SuppIn Y (bdc K (p + 1 + (r + 1)) γ)) : Mono (capR K X Y cX cY p r γ hS hbd) :=
  fun x hx _ => ⟨hc v x, fun τ hτ => LibConeRel.cone_rel K X v (p + 1) hv x hx τ hτ⟩

/-- **the same on the closed simplex.** -/
theorem ball_mono (s : List Nat) (v : Nat) (hv : inL v s = true) (Y : List Nat → Bool) (cY : Closed Y) (p r : Nat)
    (γ : Chn R) (hS : SuppIn (wordB s) γ) (hbd : SuppIn Y (bdc K (p + 1 + (r + 1)) γ)) :
    Mono (capR K (wordB s) Y (closed_word s) cY p r γ hS hbd) :=
  cone_mono K (wordB s) Y (closed_word s) cY v (cone_word s v hv) p r γ hS hbd

end

end PDBall

#print axioms PDBall.inL
#print axioms PDBall.wordB
#print axioms PDBall.and_l'
#print axioms PDBall.and_r'
#print axioms PDBall.and_t
#print axioms PDBall.closed_word
#print axioms PDBall.cone_word
#print axioms PDBall.cone_mono
#print axioms PDBall.ball_mono
