/-
  T333 piece Mot37. found/Mot37 -- the transpose of a correspondence (definition ladder toward
  the standard conjectures: the adjoint of a correspondence and the Lefschetz involution).

  Renaming the variables of a polynomial by an index map f keeps the degree of every term
  (len_map', allD_ren on each degree part). The transpose of a closed subvariety G of X x Y is the
  closed subvariety of Y x X whose generators are those of Y x X together with the generators of G
  with the Segre index i (n_Y+1) + j renamed to j (n_X+1) + i (swapIdx, transpose). The transpose
  of a correspondence from X to Y is a correspondence from Y to X.
    * renG, renGens, swapIdx, transpose; len_map', allD_ren, homog_ren, transpose_sub.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot36

namespace Found.Mot37

open DetChain (CRing)
open Found.Mot1 (Mon Pol tdeg Homog)
open Found.Mot2 (PVar)
open Found.Mot3 (IdSub Sub)
open Found.Mot5 (AllD homog_of_terms)
open Found.Mot6 (idxL zvec filtD degs tdeg_zvec len_idxL filtD_deg allD_of_mem mem_map')
open Found.Mot7 (prodV mem_flatMap' inId_mem)
open Found.Mot33 (mem_app_l mem_app_r homog_app)

theorem len_map' {A B : Type} (h : A -> B) : forall l : List A, (l.map h).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map' h l)

/-- The Segre index i m1 + j of X x Y becomes j m0 + i in Y x X. -/
def swapIdx (m0 m1 q : Nat) : Nat := q % m1 * m0 + q / m1

section
variable {R : Type} (K : CRing R)

/-- The degree-e part of g with its variable indices renamed by f. -/
def renG (w : Nat) (f : Nat -> Nat) (e : Nat) (g : Pol R) : Pol R :=
  (filtD e g).map (fun t => (t.1, zvec w ((idxL 0 t.2).map f)))

theorem allD_ren (w : Nat) (f : Nat -> Nat) (e : Nat) (g : Pol R) : AllD e (renG w f e g) := by
  apply allD_of_mem
  intro t ht
  have ⟨s, hs, est⟩ := mem_map' _ t (filtD e g) ht
  rw [<- est]
  show tdeg (zvec w ((idxL 0 s.2).map f)) = e
  rw [tdeg_zvec, len_map', len_idxL]
  exact filtD_deg e g s hs

def renGens (w : Nat) (f : Nat -> Nat) (gs : List (Pol R)) : List (Pol R) :=
  gs.flatMap (fun g => (degs g).map (fun e => renG w f e g))

theorem homog_ren (w : Nat) (f : Nat -> Nat) (gs : List (Pol R)) :
    forall g, g ∈ renGens w f gs -> Exists fun d => Homog K d g := by
  intro g hg
  have ⟨h, _, h3⟩ := mem_flatMap' _ g _ hg
  have ⟨e, _, ea⟩ := mem_map' _ g _ h3
  rw [<- ea]
  exact Exists.intro e (homog_of_terms K e _ (allD_ren w f e h))

/-- The transpose of a correspondence G from X to Y. -/
def transpose (X Y : PVar K) (G : Sub K (prodV K X Y)) : Sub K (prodV K Y X) where
  gens := (prodV K Y X).gens ++ renGens ((prodV K Y X).n + 1) (swapIdx (X.n + 1) (Y.n + 1)) G.gens
  homog := homog_app K _ _ (prodV K Y X).homog (homog_ren K _ _ G.gens)
  contains := fun h hh => inId_mem K h _ (mem_app_l h _ _ hh)

theorem transpose_sub (X Y : PVar K) (G : Sub K (prodV K X Y)) :
    IdSub K (renGens ((prodV K Y X).n + 1) (swapIdx (X.n + 1) (Y.n + 1)) G.gens) (transpose K X Y G).gens :=
  fun g hg => inId_mem K g _ (mem_app_r g _ _ hg)

end

end Found.Mot37

#print axioms Found.Mot37.len_map'
#print axioms Found.Mot37.allD_ren
#print axioms Found.Mot37.homog_ren
#print axioms Found.Mot37.transpose
#print axioms Found.Mot37.transpose_sub
