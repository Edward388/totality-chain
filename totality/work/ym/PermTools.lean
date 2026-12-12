/-
  ym/PermTools — T27, cycle 74: permutations of plaquette lists.
    perm_app_comm       a ++ b ~ b ++ a
    perm_filt           l ~ filt p l ++ filt (¬p) l
    degV_perm           P ~ P' ⇒ degV P = degV P'
    N_perm              P ~ P' (all of length L, |n| = L) ⇒ N t L n P = N t L n P'
    perm_mem            P ~ P' ⇒ members agree
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GPerm

namespace PermTools

open YMChain GKS StrongZ2 AnimalDeg S2cFinal

theorem perm_middle {A : Type} (x : A) : ∀ (a b : List A), (a ++ x :: b).Perm (x :: (a ++ b))
  | [], _ => List.Perm.refl _
  | y :: a, b => (List.Perm.cons y (perm_middle x a b)).trans (List.Perm.swap x y (a ++ b))

theorem perm_app_comm {A : Type} : ∀ (a b : List A), (a ++ b).Perm (b ++ a)
  | [], b => by rw [AnimalInj.app_nil b]; exact List.Perm.refl b
  | x :: a, b => (List.Perm.cons x (perm_app_comm a b)).trans (perm_middle x b a).symm

theorem perm_filt {A : Type} (p : A → Bool) : ∀ l : List A, l.Perm (filt p l ++ filt (fun a => !(p a)) l)
  | [] => List.Perm.nil
  | x :: l => by
    show (x :: l).Perm ((if p x = true then x :: filt p l else filt p l) ++ (if (!(p x)) = true then x :: filt _ l else filt _ l))
    cases h : p x
    · rw [FiniteRecChain.ite_neg' _ _ (fun c => Bool.noConfusion c : ¬ false = true)]
      show (x :: l).Perm (filt p l ++ x :: filt (fun a => !(p a)) l)
      exact (List.Perm.cons x (perm_filt p l)).trans (perm_middle x _ _).symm
    · rw [FiniteRecChain.ite_pos' _ _ (rfl : true = true)]
      show (x :: l).Perm ((x :: filt p l) ++ filt (fun a => !(p a)) l)
      exact List.Perm.cons x (perm_filt p l)

theorem degV_perm : ∀ (P P' : List (List Nat)), P.Perm P' → degV P = degV P' := by
  intro P P' h
  induction h with
  | nil => rfl
  | cons x _ ih => show zadd (nzv x) (degV _) = zadd (nzv x) (degV _); rw [ih]
  | swap x y l =>
    show zadd (nzv y) (zadd (nzv x) (degV l)) = zadd (nzv x) (zadd (nzv y) (degV l))
    rw [← S2cDec.zadd_assoc, ← S2cDec.zadd_assoc, S2cDec.zadd_comm (nzv y)]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem perm_mem {A : Type} : ∀ (P P' : List A), P.Perm P' → ∀ x, memL x P → memL x P' := by
  intro P P' h
  induction h with
  | nil => intro x hx; exact hx
  | cons y _ ih =>
    intro x hx
    rcases hx with e | e
    · exact Or.inl e
    · exact Or.inr (ih x e)
  | swap y z l =>
    intro x hx
    rcases hx with e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  | trans _ _ ih1 ih2 => intro x hx; exact ih2 x (ih1 x hx)

section Main
variable {R : Type} (K : DetChain.CRing R)

theorem N_perm (t : R) (L : Nat) (n : List Nat) (hn : n.length = L) (P P' : List (List Nat)) (hp : P.Perm P')
    (hP : ∀ q, memL q P → q.length = L) : N K t L n P = N K t L n P' := by
  have e1 := N_eq K t P n (fun q hq => (hP q hq).trans hn.symm)
  have e2 := N_eq K t P' n (fun q hq => (hP q (perm_mem P' P hp.symm q hq)).trans hn.symm)
  rw [hn] at e1 e2
  rw [e1, e2, GPerm.G_perm K t P P' hp n]

end Main

end PermTools

#print axioms PermTools.perm_middle
#print axioms PermTools.perm_app_comm
#print axioms PermTools.perm_filt
#print axioms PermTools.degV_perm
#print axioms PermTools.perm_mem
#print axioms PermTools.N_perm
