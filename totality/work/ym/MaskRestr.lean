/-
  ym/MaskRestr — T27, cycle 81 (correlation decay, step 2): sums over masks below A are sums over the allowed sub-lattice.
    leBb        Boolean R ≤ A
    selP P A    the plaquettes of P allowed by A
    GA          Σ_{R ≤ A} GM t n P R
    GA_eq       GA t n P A = G t n (selP P A)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.CorrFact

namespace MaskRestr

open YMChain LinkIntegral GKS StrongZ2 S2cMask

def leBb : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: c, y :: d => (!x || y) && leBb c d

def selP : List (List Nat) → List Bool → List (List Nat)
  | [], _ => []
  | _ :: _, [] => []
  | q :: P, a :: A => if a = true then q :: selP P A else selP P A

section Main
variable {R : Type} (K : DetChain.CRing R)

def GA (t : R) (n : List Nat) (P : List (List Nat)) (A : List Bool) : R :=
  sumK K (fun m => if leBb m A = true then GM K t n P m else K.zero) (masks P.length)

theorem sumK_zero' {B : Type} : ∀ l : List B, sumK K (fun _ => K.zero) l = K.zero
  | [] => rfl
  | _ :: l => by show K.add K.zero (sumK K _ l) = K.zero; rw [sumK_zero' l, K.zero_add]

/-- **The restricted mask sum is the surface sum of the allowed sub-lattice.** -/
theorem GA_eq (t : R) : ∀ (P : List (List Nat)) (A : List Bool) (n : List Nat), P.length = A.length →
    GA K t n P A = G K t n (selP P A)
  | [], [], n, _ => by
    show K.add (if leBb [] [] = true then GM K t n [] [] else K.zero) K.zero = G K t n []
    rw [DetChain.add_zero' K]; rfl
  | q :: P, a :: A, n, h => by
    have h' : P.length = A.length := Nat.succ.inj h
    show sumK K (fun m => if leBb m (a :: A) = true then GM K t n (q :: P) m else K.zero)
      ((masks P.length).map (fun m => false :: m) ++ (masks P.length).map (fun m => true :: m)) = _
    rw [sumK_append, sumK_map, sumK_map]
    have e1 : sumK K (fun m => if leBb (false :: m) (a :: A) = true then GM K t n (q :: P) (false :: m) else K.zero) (masks P.length) =
        GA K t n P A := by
      apply sumK_ext; intro m
      show (if ((!false || a) && leBb m A) = true then GM K t n P m else K.zero) = (if leBb m A = true then GM K t n P m else K.zero)
      cases a <;> rfl
    rw [e1, GA_eq t P A n h']
    cases a with
    | false =>
      have e2 : sumK K (fun m => if leBb (true :: m) (false :: A) = true then GM K t n (q :: P) (true :: m) else K.zero) (masks P.length) =
          K.zero := by
        rw [sumK_ext K _ (fun _ => K.zero) (fun m => by
          show (if (false && leBb m A) = true then _ else K.zero) = K.zero; rfl)]
        exact sumK_zero' K _
      rw [e2, DetChain.add_zero' K]; rfl
    | true =>
      have e2 : sumK K (fun m => if leBb (true :: m) (true :: A) = true then GM K t n (q :: P) (true :: m) else K.zero) (masks P.length) =
          K.mul t (GA K t (zadd n q) P A) := by
        show _ = K.mul t (sumK K _ _)
        rw [mul_sumK]
        apply sumK_ext; intro m
        show (if (true && leBb m A) = true then K.mul t (GM K t (zadd n q) P m) else K.zero) =
          K.mul t (if leBb m A = true then GM K t (zadd n q) P m else K.zero)
        cases leBb m A
        · exact (DetChain.mul_zero K t).symm
        · rfl
      rw [e2, GA_eq t P A (zadd n q) h']
      rfl

end Main

end MaskRestr

#print axioms MaskRestr.leBb
#print axioms MaskRestr.selP
#print axioms MaskRestr.GA
#print axioms MaskRestr.sumK_zero'
#print axioms MaskRestr.GA_eq
