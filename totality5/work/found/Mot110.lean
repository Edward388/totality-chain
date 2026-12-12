/-
  T333 piece Mot110. found/Mot110 -- the Lefschetz operator and the hard Lefschetz axiom
  (definition ladder toward the statement of the standard conjectures).

  For a closed subvariety H of X of codimension 1 (a hyperplane section), its class
  eta = cl X 1 H lies in H^2(X); cup product with eta is the Lefschetz operator
  L : H^i -> H^(i+2) (lef, through the cup structure constants of Mot107.WeilData), and its k-th
  power L^k : H^i -> H^(i+2k) is written by structural recursion on k (lefPow). The matrix of L^k
  has as rows the images of the standard basis vectors of H^i (lmat). The hard Lefschetz axiom
  HardLefAx says: for X of dimension d and a hyperplane section H of dimension e with e + 1 = d,
  L^k : H^i -> H^(i+2k) is bijective whenever i + k = d (square and invertible matrix,
  WeilLin.Perfect). Proved: the composition rule L^(k+m) = L^m o L^k with the degree shift
  (lefPow_add), the symmetry of Betti numbers b_i = b_(i+2k) for i + k = d (hl_betti), and with
  Poincare duality b_0 = 1 (hl_b0). Primitive classes of degree i are those killed by L^(k+1)
  (Prim).
    * add_assoc', two_mul_add, lef, lefPow, lmat, HardLefAx, Prim;
    * lefPow_zero, lefPow_succ, lefPow_add, hl_betti, hl_b0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot109

namespace Found.Mot110

open DetChain (CRing)
open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot4 (Dim)
open Found.Mot107 (WeilData PoincareAx vecE subV)
open WeilLin (bil Perfect)

theorem add_assoc' (a b : Nat) : forall c : Nat, a + b + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (add_assoc' a b c)

theorem two_mul_add (k : Nat) : forall m : Nat, 2 * (k + m) = 2 * k + 2 * m
  | 0 => rfl
  | m + 1 => by
    show 2 * (k + m) + 2 = 2 * k + (2 * m + 2)
    rw [two_mul_add k m]
    exact add_assoc' (2 * k) (2 * m) 2

section
variable {R : Type} {F : Fld R} {S : Type} (K : CRing S)

/-- The Lefschetz operator L : H^i -> H^(i+2), cup product with the class of H. -/
def lef (W : WeilData F S) (X : PVar F.toCRing) (H : Sub F.toCRing X) (i : Nat) (x : List S) :
    List S :=
  bil K (W.cup X 2 i) (W.cl X 1 H) x (W.b X (2 + i))

/-- L^k : H^i -> H^(i+2k). -/
def lefPow (W : WeilData F S) (X : PVar F.toCRing) (H : Sub F.toCRing X) (i : Nat) :
    Nat -> List S -> List S
  | 0, x => x
  | k + 1, x => lef K W X H (i + 2 * k) (lefPow W X H i k x)

/-- The matrix of L^k on H^i: the images of the standard basis vectors. -/
def lmat (W : WeilData F S) (X : PVar F.toCRing) (H : Sub F.toCRing X) (i k : Nat) :
    List (List S) :=
  (List.range (W.b X i)).map (fun a => lefPow K W X H i k (vecE K (W.b X i) a))

/-- Hard Lefschetz: for X of dimension d and a hyperplane section H of dimension e, e + 1 = d,
    L^k : H^i -> H^(i+2k) is bijective when i + k = d. -/
def HardLefAx (W : WeilData F S) : Prop :=
  forall (X : PVar F.toCRing) (d e : Nat) (H : Sub F.toCRing X),
    Dim F X d -> Dim F (subV F X H) e -> e + 1 = d ->
    forall i k, i + k = d -> Perfect K (W.b X i) (W.b X (i + 2 * k)) (lmat K W X H i k)

/-- Primitive classes of degree i (i + k = d): those killed by L^(k+1). -/
def Prim (W : WeilData F S) (X : PVar F.toCRing) (H : Sub F.toCRing X) (i k : Nat)
    (x : List S) : Prop :=
  lefPow K W X H i (k + 1) x = (List.range (W.b X (i + 2 * (k + 1)))).map (fun _ => K.zero)

theorem lefPow_zero (W : WeilData F S) (X : PVar F.toCRing) (H : Sub F.toCRing X) (i : Nat)
    (x : List S) : lefPow K W X H i 0 x = x := rfl

theorem lefPow_succ (W : WeilData F S) (X : PVar F.toCRing) (H : Sub F.toCRing X) (i k : Nat)
    (x : List S) : lefPow K W X H i (k + 1) x = lef K W X H (i + 2 * k) (lefPow K W X H i k x) :=
  rfl

/-- L^(k+m) on H^i is L^m on H^(i+2k) after L^k. -/
theorem lefPow_add (W : WeilData F S) (X : PVar F.toCRing) (H : Sub F.toCRing X) (i k : Nat)
    (x : List S) : forall m : Nat,
    lefPow K W X H i (k + m) x = lefPow K W X H (i + 2 * k) m (lefPow K W X H i k x)
  | 0 => rfl
  | m + 1 => by
    show lef K W X H (i + 2 * (k + m)) (lefPow K W X H i (k + m) x) =
      lef K W X H (i + 2 * k + 2 * m) (lefPow K W X H (i + 2 * k) m (lefPow K W X H i k x))
    rw [lefPow_add W X H i k x m, two_mul_add k m, add_assoc' i (2 * k) (2 * m)]

/-- Under hard Lefschetz, b_i = b_(i+2k) when i + k = d. -/
theorem hl_betti (W : WeilData F S) (hL : HardLefAx K W) (X : PVar F.toCRing) (d e : Nat)
    (H : Sub F.toCRing X) (hX : Dim F X d) (hH : Dim F (subV F X H) e) (he : e + 1 = d)
    (i k : Nat) (hik : i + k = d) : W.b X i = W.b X (i + 2 * k) :=
  (hL X d e H hX hH he i k hik).1

/-- Under hard Lefschetz and Poincare duality, H^0 is a line. -/
theorem hl_b0 (W : WeilData F S) (hP : PoincareAx K W) (hL : HardLefAx K W)
    (X : PVar F.toCRing) (d e : Nat) (H : Sub F.toCRing X) (hX : Dim F X d)
    (hH : Dim F (subV F X H) e) (he : e + 1 = d) : W.b X 0 = 1 := by
  have h1 := hl_betti K W hL X d e H hX hH he 0 d (Found.Mot109.zero_add' d)
  rw [Found.Mot109.zero_add' (2 * d)] at h1
  rw [h1]
  exact (hP X d hX).1

end

end Found.Mot110

#print axioms Found.Mot110.add_assoc'
#print axioms Found.Mot110.two_mul_add
#print axioms Found.Mot110.lef
#print axioms Found.Mot110.lefPow
#print axioms Found.Mot110.lmat
#print axioms Found.Mot110.HardLefAx
#print axioms Found.Mot110.Prim
#print axioms Found.Mot110.lefPow_zero
#print axioms Found.Mot110.lefPow_succ
#print axioms Found.Mot110.lefPow_add
#print axioms Found.Mot110.hl_betti
#print axioms Found.Mot110.hl_b0
