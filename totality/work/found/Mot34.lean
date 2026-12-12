/-
  T333 piece Mot34. found/Mot34 -- pulling closed subvarieties back along any pairing of Segre
  coordinates, and the three projections of a triple product (definition ladder toward the
  composition of correspondences).

  The Segre coordinates of a product are indexed by pairs; a projection of a product sends a
  coordinate of the big product to a product of coordinates of the small one. Pulling back along
  it multiplies each degree-e part of a generator by every degree-e monomial in the forgotten
  coordinates and renames the paired indices by a pairing f (segF, with zipF; Mot6 segX / segY
  are the pairings i m + j). The result is homogeneous of degree e (allD_segF: only the lengths of
  the index lists matter), so for any variety V, any number n0 of forgotten coordinates and any
  pairing f, a closed subvariety S of some U pulls back to the closed subvariety pullF V n0 f S
  of V. For the triple product T = (X x Y) x Z with coordinate index (i (n_Y+1) + j)(n_Z+1) + k:
    p12^* G = Mot33.pull1 (X x Y) Z G for G on X x Y,
    p23^* G = pullF T (n_X+1) (i, q) -> i (n_Y+1)(n_Z+1) + q for G on Y x Z (q = j (n_Z+1) + k),
    p13^* G = pullF T (n_Y+1) (j, q) -> (q / (n_Z+1)) (n_Y+1)(n_Z+1) + j (n_Z+1) + q mod (n_Z+1)
      for G on X x Z (q = i (n_Z+1) + k),
  and the cycle-side triple meet p12^* G' . p23^* G . p13^* W (tripleMeet) gives the numerical
  composition (G o G') . W without a pushforward (projection formula).
    * zipF, segF, liftGens, pullF, triple, p12, p23, p13, tripleMeet;
    * len_zipF, allD_segF, homog_lift, pullF_sub.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot33

namespace Found.Mot34

open DetChain (CRing)
open Found.Mot1 (Mon Pol tdeg Homog)
open Found.Mot2 (InId PVar)
open Found.Mot3 (IdSub Sub)
open Found.Mot4 (monsDeg)
open Found.Mot5 (AllD homog_of_terms)
open Found.Mot6 (idxL zvec filtD degs tdeg_zvec len_idxL filtD_deg allD_of_mem mem_map')
open Found.Mot7 (prodV mem_app_or mem_flatMap' mons_deg inId_mem)
open Found.Mot33 (mem_app_l mem_app_r homog_app pull1 meet)

/-- Pair two index lists by f. -/
def zipF (f : Nat -> Nat -> Nat) : List Nat -> List Nat -> List Nat
  | i :: a, j :: b => f i j :: zipF f a b
  | [], _ => []
  | _ :: _, [] => []

theorem len_zipF (f : Nat -> Nat -> Nat) : forall (a b : List Nat), a.length = b.length -> (zipF f a b).length = a.length
  | [], _, _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: a, _ :: b, h => congrArg Nat.succ (len_zipF f a b (Nat.succ.inj h))

section
variable {R : Type} (K : CRing R)

/-- x^a g_e in the big coordinates, indices paired by f. -/
def segF (w : Nat) (f : Nat -> Nat -> Nat) (e : Nat) (g : Pol R) (a : Mon) : Pol R :=
  (filtD e g).map (fun t => (t.1, zvec w (zipF f (idxL 0 a) (idxL 0 t.2))))

theorem allD_segF (w : Nat) (f : Nat -> Nat -> Nat) (e : Nat) (g : Pol R) (a : Mon) (ha : tdeg a = e) :
    AllD e (segF w f e g a) := by
  apply allD_of_mem
  intro t ht
  have ⟨s, hs, est⟩ := mem_map' _ t (filtD e g) ht
  rw [<- est]
  show tdeg (zvec w (zipF f (idxL 0 a) (idxL 0 s.2))) = e
  have h1 : (idxL 0 a).length = e := (len_idxL 0 a).trans ha
  have h2 : (idxL 0 s.2).length = e := (len_idxL 0 s.2).trans (filtD_deg e g s hs)
  rw [tdeg_zvec, len_zipF f _ _ (h1.trans h2.symm), h1]

/-- The lifted generators: every degree part times every monomial of that degree in n0 variables. -/
def liftGens (w n0 : Nat) (f : Nat -> Nat -> Nat) (gs : List (Pol R)) : List (Pol R) :=
  gs.flatMap (fun g => (degs g).flatMap (fun e => (monsDeg n0 e).map (fun a => segF w f e g a)))

theorem homog_lift (w n0 : Nat) (f : Nat -> Nat -> Nat) (gs : List (Pol R)) :
    forall g, g ∈ liftGens w n0 f gs -> Exists fun d => Homog K d g := by
  intro g hg
  have ⟨h, _, h3⟩ := mem_flatMap' _ g _ hg
  have ⟨e, _, h4⟩ := mem_flatMap' _ g _ h3
  have ⟨a, ha, ea⟩ := mem_map' _ g _ h4
  rw [<- ea]
  exact Exists.intro e (homog_of_terms K e _ (allD_segF w f e h a (mons_deg _ e a ha)))

/-- The pullback of a closed subvariety S (of some U) to V along the pairing f. -/
def pullF (V : PVar K) (n0 : Nat) (f : Nat -> Nat -> Nat) {U : PVar K} (S : Sub K U) : Sub K V where
  gens := V.gens ++ liftGens (V.n + 1) n0 f S.gens
  homog := homog_app K _ _ V.homog (homog_lift K (V.n + 1) n0 f S.gens)
  contains := fun h hh => inId_mem K h _ (mem_app_l h _ _ hh)

theorem pullF_sub (V : PVar K) (n0 : Nat) (f : Nat -> Nat -> Nat) {U : PVar K} (S : Sub K U) :
    IdSub K (liftGens (V.n + 1) n0 f S.gens) (pullF K V n0 f S).gens :=
  fun g hg => inId_mem K g _ (mem_app_r g _ _ hg)

/-- The triple product (X x Y) x Z. -/
def triple (X Y Z : PVar K) : PVar K := prodV K (prodV K X Y) Z

def p12 (X Y Z : PVar K) (G : Sub K (prodV K X Y)) : Sub K (triple K X Y Z) := pull1 K (prodV K X Y) Z G

def p23 (X Y Z : PVar K) (G : Sub K (prodV K Y Z)) : Sub K (triple K X Y Z) :=
  pullF K (triple K X Y Z) (X.n + 1) (fun i q => i * ((Y.n + 1) * (Z.n + 1)) + q) G

def p13 (X Y Z : PVar K) (G : Sub K (prodV K X Z)) : Sub K (triple K X Y Z) :=
  pullF K (triple K X Y Z) (Y.n + 1)
    (fun j q => q / (Z.n + 1) * ((Y.n + 1) * (Z.n + 1)) + j * (Z.n + 1) + q % (Z.n + 1)) G

/-- p12^* G' . p23^* G . p13^* W on the triple product. -/
def tripleMeet (X Y Z : PVar K) (G' : Sub K (prodV K X Y)) (G : Sub K (prodV K Y Z)) (W : Sub K (prodV K X Z)) :
    Sub K (triple K X Y Z) :=
  meet K (meet K (p12 K X Y Z G') (p23 K X Y Z G)) (p13 K X Y Z W)

end

end Found.Mot34

#print axioms Found.Mot34.len_zipF
#print axioms Found.Mot34.allD_segF
#print axioms Found.Mot34.homog_lift
#print axioms Found.Mot34.pullF
#print axioms Found.Mot34.pullF_sub
#print axioms Found.Mot34.p12
#print axioms Found.Mot34.p23
#print axioms Found.Mot34.p13
#print axioms Found.Mot34.tripleMeet
