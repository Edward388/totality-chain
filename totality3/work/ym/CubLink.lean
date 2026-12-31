/-
  ym/CubLink — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 30a): finite sums which are equal to the Haar integral
  of SU(2) on polynomials, so that theorems on finite sums with an invariant weight apply to the lattice.
  l is a list of rational unit quaternions with weights w.
    Ex        the weighted sum of P over l is the S³ moment of P
    Her       Ex for every polynomial of one link which occurs when F is integrated link by link
    tens      **Her gives ∫ F over n links = the weighted sum of F over the lists of n points of l**
    inv       so the weighted sum of such polynomials does not change when every link is multiplied on the left by a unit quaternion
    CubEx     for every degree there are such points with weights ≥ 0 (proved in ym/CubSph)
  No finite sum with weights not all 0 is invariant for all functions; for polynomials of bounded degree it can be.
  Lean 4 core only, no axioms.
-/
import ym.LeftInv
import ym.CellPair

namespace CubLink

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LeftInv
open GaussSum (sm)
open CellLoss (sm_sc)

theorem sm_cm {A : Type} (f g : A → Q) : ∀ l : List A, (∀ a, a ∈ l → f a = g a) → sm ratR f l = sm ratR g l
  | [], _ => rfl
  | a :: l, h => by
    show ratR.add (f a) (sm ratR f l) = ratR.add (g a) (sm ratR g l)
    rw [h a (List.Mem.head _), sm_cm f g l (fun b hb => h b (List.Mem.tail _ hb))]

section
variable (w : (Nat → Q) → Q) (l : List (Nat → Q))

/-- exact for P -/
def Ex (P : MP) : Prop := sm ratR (fun ρ => ratR.mul (w ρ) (evP ρ P)) l = momP P

/-- the polynomial of the first link when the others are at rs -/
def one1 (F : MP) (rs : List (Nat → Q)) : MP := subst quatSub (specH SU2.N (restV SU2 (cf rs)) F)

/-- exact for every polynomial of one link met by integrating F over n links one after the other -/
def Her : Nat → MP → Prop
  | 0, _ => True
  | n + 1, F => (∀ rs : List (Nat → Q), rs.length = n → UL rs → Ex w l (one1 F rs)) ∧ Her n (partC SU2 haarSU2 F)

/-- the lists of n points, and their weights -/
def co (rs : List (Nat → Q)) : List (Nat → Q) → List (List (Nat → Q))
  | [] => []
  | ρ :: m => (ρ :: rs) :: co rs m
def nd : Nat → List (List (Nat → Q))
  | 0 => [[]]
  | n + 1 => BoxModes.li (fun rs => co rs l) (nd n)
def wt : List (Nat → Q) → Q
  | [] => ratR.one
  | ρ :: rs => ratR.mul (w ρ) (wt rs)

theorem sm_co (g : List (Nat → Q) → Q) (rs : List (Nat → Q)) : ∀ m, sm ratR g (co rs m) = sm ratR (fun ρ => g (ρ :: rs)) m
  | [] => rfl
  | ρ :: m => by
    show ratR.add (g (ρ :: rs)) (sm ratR g (co rs m)) = ratR.add (g (ρ :: rs)) (sm ratR (fun ρ => g (ρ :: rs)) m)
    rw [sm_co g rs m]

theorem co_mem (rs c : List (Nat → Q)) : ∀ m, c ∈ co rs m → ∃ ρ, ρ ∈ m ∧ c = ρ :: rs
  | [], h => nomatch h
  | ρ :: m, h => by
    cases h with
    | head => exact ⟨ρ, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨σ, hs, e⟩ := co_mem rs c m h'
      exact ⟨σ, List.Mem.tail _ hs, e⟩

theorem app_mem {A : Type} (c : A) (b : List A) : ∀ a : List A, c ∈ a ++ b → c ∈ a ∨ c ∈ b
  | [], h => Or.inr h
  | x :: a, h => by
    have h' : c ∈ x :: (a ++ b) := h
    cases h' with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ k =>
      cases app_mem c b a k with
      | inl p => exact Or.inl (List.Mem.tail _ p)
      | inr q => exact Or.inr q

theorem li_mem {A B : Type} (f : A → List B) (c : B) : ∀ m : List A, c ∈ BoxModes.li f m → ∃ a, a ∈ m ∧ c ∈ f a
  | [], h => nomatch h
  | a :: m, h => by
    cases app_mem c (BoxModes.li f m) (f a) h with
    | inl p => exact ⟨a, List.Mem.head _, p⟩
    | inr q =>
      obtain ⟨b, hb, e⟩ := li_mem f c m q
      exact ⟨b, List.Mem.tail _ hb, e⟩

/-- the lists have length n and unit entries -/
theorem nd_ok (hu : UL l) : ∀ n c, c ∈ nd l n → c.length = n ∧ UL c
  | 0, c, h => by
    cases h with
    | head => exact ⟨rfl, fun _ k => nomatch k⟩
    | tail _ k => exact nomatch k
  | n + 1, c, h => by
    obtain ⟨rs, h1, h2⟩ := li_mem _ c (nd l n) h
    obtain ⟨ρ, h3, e⟩ := co_mem rs c l h2
    obtain ⟨a, b⟩ := nd_ok hu n rs h1
    subst e
    exact ⟨congrArg Nat.succ a, fun σ hs => by
      cases hs with
      | head => exact hu ρ h3
      | tail _ k => exact b σ k⟩

/-- **the integral over n links is the finite sum** -/
theorem tens (hu : UL l) : ∀ (n : Nat) (F : MP), Her w l n F → integN SU2 haarSU2 n F = sm ratR (fun rs => ratR.mul (wt w rs) (evC SU2.N F (cf rs))) (nd l n)
  | 0, F, _ => by
    rw [integN_zeroC]
    show evC SU2.N F [] = ratR.add (ratR.mul ratR.one (evC SU2.N F [])) ratR.zero
    generalize evC SU2.N F [] = x
    lib_ring
  | n + 1, F, h => by
    rw [integN_succ]
    refine (tens hu n (partC SU2 haarSU2 F) h.2).trans ?_
    show _ = sm ratR (fun rs => ratR.mul (wt w rs) (evC SU2.N F (cf rs))) (BoxModes.li (fun rs => co rs l) (nd l n))
    rw [CellPair.sm_li]
    refine sm_cm _ _ _ (fun rs hr => ?_)
    obtain ⟨a, b⟩ := nd_ok l hu n rs hr
    show ratR.mul (wt w rs) (evC SU2.N (partC SU2 haarSU2 F) (cf rs)) = sm ratR (fun rs => ratR.mul (wt w rs) (evC SU2.N F (cf rs))) (co rs l)
    rw [ev_partC SU2 haarSU2 HaarOKSU2.haar_ok, sm_co]
    show ratR.mul (wt w rs) (momP (one1 F rs)) = _
    rw [← h.1 rs a b, ← sm_sc]
    refine sm_cm _ _ _ (fun ρ _ => ?_)
    show ratR.mul (wt w rs) (ratR.mul (w ρ) (evP ρ (one1 F rs))) = ratR.mul (ratR.mul (w ρ) (wt w rs)) (evC SU2.N F (qv ρ :: cf rs))
    rw [show evP ρ (one1 F rs) = evC SU2.N F (qv ρ :: cf rs) from ev_part F ρ (cf rs)]
    generalize evC SU2.N F (qv ρ :: cf rs) = x
    lib_ring

/-- **the finite sum is invariant on these polynomials** -/
theorem inv (hu : UL l) (V : Nat → Nat → Q) (hV : ∀ b, n4 (V b) = ratR.one) (n : Nat) (F F' : MP) (h : Her w l n F) (h' : Her w l n F')
    (e : ∀ rs : List (Nat → Q), rs.length = n → UL rs → evC SU2.N F (cf (mv V 0 rs)) = evC SU2.N F' (cf rs)) :
    sm ratR (fun rs => ratR.mul (wt w rs) (evC SU2.N F (cf (mv V 0 rs)))) (nd l n) = sm ratR (fun rs => ratR.mul (wt w rs) (evC SU2.N F (cf rs))) (nd l n) := by
  rw [← tens w l hu n F h, int_shift V hV n 0 F F' e, tens w l hu n F' h']
  exact sm_cm _ _ _ (fun rs hr => by
    obtain ⟨a, b⟩ := nd_ok l hu n rs hr
    rw [e rs a b])

end

/-- every monomial has at most D factors -/
def DegLe (D : Nat) (P : MP) : Prop := ∀ t, t ∈ P → t.2.length ≤ D

/-- points with weights ≥ 0, exact up to the degree D (ym/CubSph) -/
def CubEx (D : Nat) : Prop := ∃ (w : (Nat → Q) → Q) (l : List (Nat → Q)), UL l ∧ (∀ ρ, ρ ∈ l → ratO.le ratR.zero (w ρ)) ∧
  ∀ P : MP, MPIdent.VarsLt 4 P → DegLe D P → Ex w l P

end CubLink

#print axioms CubLink.sm_cm
#print axioms CubLink.sm_co
#print axioms CubLink.co_mem
#print axioms CubLink.li_mem
#print axioms CubLink.nd_ok
#print axioms CubLink.tens
#print axioms CubLink.inv
