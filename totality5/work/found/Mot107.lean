/-
  T333 piece Mot107. found/Mot107 -- Weil cohomology data, Poincare duality and the cycle class
  axiom (definition ladder toward the statement of the standard conjectures).

  A Weil cohomology over the base field F with coefficients in the commutative ring K assigns to a
  projective variety X the dimensions b X i of H^i(X) (a K-vector space K^(b X i), lang/WeilLin),
  structure constants of the cup product H^i x H^j -> H^(i+j), a trace functional on H^(2d), and to
  a closed subvariety Z of codimension i a class cl X i Z in H^(2i) (WeilData). The pairing
  <x, y> = trace(x cup y) (pr), its matrix on the standard bases (pm), Poincare duality for X of
  dimension d (H^(2d) is a line, H^i = 0 above 2d, the pairing H^i x H^j -> K is perfect for
  i + j = 2d: PoincareAx), and compatibility of the cycle class with intersection numbers: for
  Z of dimension j and V of dimension i with i + j = d meeting in the points pts with intersection
  number n (Mot30.IntNum), <cl Z, cl V> = n (ClassAx). Homological equivalence of subvarieties
  is equality of classes (HomEq).
  In characteristic 0 the image of the naturals in K is injective (castK_inj), so homologically
  equivalent subvarieties have the same intersection numbers with every subvariety of
  complementary dimension (hom_num): homological equivalence implies numerical equivalence.
    * vecE, subV, WeilData, pr, pm, PoincareAx, ClassAx, HomEq;
    * castK_inj, homEq_refl, homEq_symm, homEq_trans, hom_num.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot30
import lang.WeilLin

namespace Found.Mot107

open DetChain (CRing)
open Found.Mot1 (Fld Pol)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot4 (Dim)
open Found.Mot30 (IntNum)
open WeilLin (castK dot bil Perfect Char0)

section
variable {R : Type} (F : Fld R) {S : Type} (K : CRing S)

/-- The a-th standard basis vector of K^n. -/
def vecE (n a : Nat) : List S := (List.range n).map (fun k => if k == a then K.one else K.zero)

/-- A closed subvariety of X as a projective variety in the same projective space. -/
def subV (X : PVar F.toCRing) (Z : Sub F.toCRing X) : PVar F.toCRing where
  n := X.n
  gens := Z.gens
  homog := Z.homog

/-- The data of a Weil cohomology: dimensions, cup product structure constants, trace, cycle class. -/
structure WeilData (S : Type) where
  b : PVar F.toCRing -> Nat -> Nat
  cup : PVar F.toCRing -> Nat -> Nat -> List (List (List S))
  trace : PVar F.toCRing -> List S
  cl : (X : PVar F.toCRing) -> Nat -> Sub F.toCRing X -> List S

variable {F}

/-- The pairing <x, y> = trace(x cup y) of x in H^i and y in H^j. -/
def pr (W : WeilData F S) (X : PVar F.toCRing) (i j : Nat) (x y : List S) : S :=
  dot K (W.trace X) (bil K (W.cup X i j) x y (W.b X (i + j)))

/-- The matrix of the pairing H^i x H^j -> K on the standard bases. -/
def pm (W : WeilData F S) (X : PVar F.toCRing) (i j : Nat) : List (List S) :=
  (List.range (W.b X i)).map (fun a =>
    (List.range (W.b X j)).map (fun c => pr K W X i j (vecE K (W.b X i) a) (vecE K (W.b X j) c)))

/-- Poincare duality: for X of dimension d, H^(2d) is a line, H^i = 0 for i > 2d, and the
    pairing H^i x H^j -> K is perfect when i + j = 2d. -/
def PoincareAx (W : WeilData F S) : Prop :=
  forall (X : PVar F.toCRing) (d : Nat), Dim F X d ->
    W.b X (2 * d) = 1 /\ (forall i, 2 * d < i -> W.b X i = 0) /\
    (forall i j, i + j = 2 * d -> Perfect K (W.b X i) (W.b X j) (pm K W X i j))

/-- The cycle class computes intersection numbers: Z of codimension i (dimension j), V of
    codimension j (dimension i), i + j = d = dim X, meeting with intersection number n through the
    points pts: <cl Z, cl V> = n. -/
def ClassAx (W : WeilData F S) : Prop :=
  forall (X : PVar F.toCRing) (d i j : Nat) (Z V : Sub F.toCRing X) (pts : List (List R)) (n : Nat),
    Dim F X d -> i + j = d -> Dim F (subV F X Z) j -> Dim F (subV F X V) i ->
    IntNum F Z.gens V.gens (X.n + 1) pts n ->
    pr K W X (2 * i) (2 * j) (W.cl X i Z) (W.cl X j V) = castK K n

/-- Homological equivalence of two subvarieties of codimension i: equal classes. -/
def HomEq (W : WeilData F S) (X : PVar F.toCRing) (i : Nat) (Z Z' : Sub F.toCRing X) : Prop :=
  W.cl X i Z = W.cl X i Z'

theorem homEq_refl (W : WeilData F S) (X : PVar F.toCRing) (i : Nat) (Z : Sub F.toCRing X) :
    HomEq W X i Z Z := rfl

theorem homEq_symm (W : WeilData F S) (X : PVar F.toCRing) (i : Nat) (Z Z' : Sub F.toCRing X)
    (h : HomEq W X i Z Z') : HomEq W X i Z' Z := h.symm

theorem homEq_trans (W : WeilData F S) (X : PVar F.toCRing) (i : Nat) (Z Z' Z'' : Sub F.toCRing X)
    (h : HomEq W X i Z Z') (h' : HomEq W X i Z' Z'') : HomEq W X i Z Z'' := h.trans h'

end

section
variable {S : Type} (K : CRing S)

/-- In characteristic 0 the map n |-> n * 1 from the naturals to K is injective. -/
theorem castK_inj (h0 : Char0 K) : forall a b : Nat, castK K a = castK K b -> a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => False.elim (h0 b h.symm)
  | a + 1, 0, h => False.elim (h0 a h)
  | a + 1, b + 1, h => by
    have e : K.add K.one (castK K a) = K.add K.one (castK K b) :=
      (K.add_comm K.one (castK K a)).trans (h.trans (K.add_comm (castK K b) K.one))
    exact congrArg Nat.succ (castK_inj h0 a b (DetChain.add_cancel_left K K.one _ _ e))

end

section
variable {R : Type} {F : Fld R} {S : Type} {K : CRing S}

/-- Homological equivalence implies numerical equivalence (characteristic 0): two homologically
    equivalent subvarieties of dimension j have the same intersection number with every
    subvariety V of complementary dimension. -/
theorem hom_num (W : WeilData F S) (hC : ClassAx K W) (h0 : Char0 K)
    (X : PVar F.toCRing) (d i j : Nat) (Z Z' V : Sub F.toCRing X) (pts pts' : List (List R)) (n n' : Nat)
    (hX : Dim F X d) (hij : i + j = d) (hZ : Dim F (subV F X Z) j) (hZ' : Dim F (subV F X Z') j)
    (hV : Dim F (subV F X V) i) (hom : HomEq W X i Z Z')
    (hn : IntNum F Z.gens V.gens (X.n + 1) pts n) (hn' : IntNum F Z'.gens V.gens (X.n + 1) pts' n') :
    n = n' :=
  castK_inj K h0 n n'
    ((hC X d i j Z V pts n hX hij hZ hV hn).symm.trans
      ((congrArg (fun x => pr K W X (2 * i) (2 * j) x (W.cl X j V)) hom).trans
        (hC X d i j Z' V pts' n' hX hij hZ' hV hn')))

end

end Found.Mot107

#print axioms Found.Mot107.vecE
#print axioms Found.Mot107.subV
#print axioms Found.Mot107.pr
#print axioms Found.Mot107.pm
#print axioms Found.Mot107.PoincareAx
#print axioms Found.Mot107.ClassAx
#print axioms Found.Mot107.HomEq
#print axioms Found.Mot107.castK_inj
#print axioms Found.Mot107.homEq_refl
#print axioms Found.Mot107.homEq_symm
#print axioms Found.Mot107.homEq_trans
#print axioms Found.Mot107.hom_num
