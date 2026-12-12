/-
  hodge/Reach49Defs.lean — T41 cycle 192: the m = 49 reach check of FermatInductive3m49, split by the first two
  entries so that every piece is a small rfl (the whole file ran out of 96 GB on Kamiak, a2_lean6, a2_lean9).

  Lean 4 core plus hodge/Fermat32Open (hodgeB, multis, std, sameMS). Definitions as in FermatInductive3m49, and
    all_split   allReachFrom m U (L + 1) a = ∀ i < m − a, allReachFrom2 m U L a (a + i)
    all_split1  allReach m U (L + 1) = ∀ i < m − 1, allReachFrom m U L (1 + i)
    arf_split   the same split at any depth (prefix pre, fuel F fixed): used for pieces of ≤ 20000 lists
  (multis (L + 1) a lists its members by second entry a + i), proved by hand on lists.
-/
import hodge.Fermat32Open

namespace Reach49
open FermatGens Fermat25Std Fermat32Open

def subs : List Nat → List (List Nat)
  | [] => [[]]
  | x :: l => (subs l).map (x :: ·) ++ subs l

def lsumN : List Nat → Nat
  | [] => 0
  | x :: l => x + lsumN l

def compl (c s : List Nat) : List Nat := (sub c s).getD []

/-- one split step, given the closure at smaller fuel -/
def splitOK (m : Nat) (U : List Nat) (rec : List Nat → Bool) (c A : List Nat) : Bool :=
  let B := compl c A
  let s := lsumN A % m
  if Nat.beq s 0 then
    !A.isEmpty && !B.isEmpty && hodgeB m U A && hodgeB m U B && rec A && rec B
  else
    let A2 := (m - s) :: A
    let B2 := s :: B
    Nat.blt A2.length c.length && Nat.blt B2.length c.length &&
      hodgeB m U A2 && hodgeB m U B2 && rec A2 && rec B2

def anySplit (m : Nat) (U : List Nat) (rec : List Nat → Bool) (c : List Nat) : List (List Nat) → Bool
  | [] => false
  | A :: As => splitOK m U rec c A || anySplit m U rec c As

def isStd (m : Nat) (c : List Nat) : Bool :=
  (List.range (m + 1)).any (fun d => Nat.blt 1 d && Nat.beq (m % d) 0 &&
    (List.range m).any (fun a => sameMS c (std m d a)))

def reach (m : Nat) (U : List Nat) : Nat → List Nat → Bool
  | 0, c => Nat.blt c.length 5 || isStd m c
  | f + 1, c => Nat.blt c.length 5 || isStd m c || anySplit m U (reach m U f) c (subs c)

def allReach (m : Nat) (U : List Nat) (L : Nat) : Bool :=
  (multis m L 1).all (fun c => !(hodgeB m U c) || reach m U L c)


def allReachFrom (m : Nat) (U : List Nat) (L a : Nat) : Bool :=
  (multis m L a).all (fun c => !(hodgeB m U (a :: c)) || reach m U (L + 1) (a :: c))

def U49 : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48]

def allReachFrom2 (m : Nat) (U : List Nat) (L a b : Nat) : Bool :=
  (multis m L b).all (fun c => !(hodgeB m U (a :: b :: c)) || reach m U (L + 2) (a :: b :: c))

theorem and_assoc' : ∀ x y z : Bool, ((x && y) && z) = (x && (y && z))
  | true, _, _ => rfl
  | false, _, _ => rfl

theorem all_append {α : Type} (p : α → Bool) : ∀ l1 l2 : List α, (l1 ++ l2).all p = (l1.all p && l2.all p)
  | [], _ => rfl
  | x :: l1, l2 => by
    show (p x && (l1 ++ l2).all p) = ((p x && l1.all p) && l2.all p)
    rw [all_append p l1 l2, and_assoc']

theorem all_map {α β : Type} (g : α → β) (p : β → Bool) : ∀ l : List α, (l.map g).all p = l.all (fun x => p (g x))
  | [] => rfl
  | x :: l => by
    show (p (g x) && (l.map g).all p) = (p (g x) && l.all (fun x => p (g x)))
    rw [all_map g p l]

theorem all_flatMap {α β : Type} (f : α → List β) (p : β → Bool) : ∀ l : List α,
    (l.flatMap f).all p = l.all (fun x => (f x).all p)
  | [] => rfl
  | x :: l => by
    have e : (x :: l).flatMap f = f x ++ l.flatMap f := rfl
    rw [e, all_append, all_flatMap f p l]; rfl

theorem all_congr {α : Type} (p q : α → Bool) (h : ∀ x, p x = q x) : ∀ l : List α, l.all p = l.all q
  | [] => rfl
  | x :: l => by
    show (p x && l.all p) = (q x && l.all q)
    rw [h x, all_congr p q h l]

/-- **Split by the second entry.** -/
theorem all_split (m : Nat) (U : List Nat) (L a : Nat) :
    allReachFrom m U (L + 1) a = (List.range (m - a)).all (fun i => allReachFrom2 m U L a (a + i)) := by
  unfold allReachFrom
  show ((List.range (m - a)).flatMap (fun i => (multis m L (a + i)).map ((a + i) :: ·))).all _ = _
  rw [all_flatMap]
  apply all_congr
  intro i
  rw [all_map]
  rfl

theorem all_cons_true {α : Type} (f : α → Bool) (x : α) (l : List α) (h1 : f x = true) (h2 : l.all f = true) :
    (x :: l).all f = true := by
  show (f x && l.all f) = true
  rw [h1, h2]; rfl

/-- **Split by the first entry.** -/
theorem all_split1 (m : Nat) (U : List Nat) (L : Nat) :
    allReach m U (L + 1) = (List.range (m - 1)).all (fun i => allReachFrom m U L (1 + i)) := by
  unfold allReach
  show ((List.range (m - 1)).flatMap (fun i => (multis m L (1 + i)).map ((1 + i) :: ·))).all _ = _
  rw [all_flatMap]
  apply all_congr
  intro i
  rw [all_map]
  rfl

/-! ## Splitting at any depth -/

/-- all members (pre ++ c), c a sorted list of length L with entries ≥ lo, are reached with fuel F -/
def arf (m : Nat) (U : List Nat) (F : Nat) (pre : List Nat) (L lo : Nat) : Bool :=
  (multis m L lo).all (fun c => !(hodgeB m U (pre ++ c)) || reach m U F (pre ++ c))

theorem append_cons_assoc (x : Nat) (c : List Nat) : ∀ pre : List Nat, pre ++ x :: c = (pre ++ [x]) ++ c
  | [] => rfl
  | y :: pre => by
    show y :: (pre ++ x :: c) = y :: ((pre ++ [x]) ++ c)
    rw [append_cons_assoc x c pre]

/-- **Split by the next entry.** -/
theorem arf_split (m : Nat) (U : List Nat) (F : Nat) (pre : List Nat) (L lo : Nat) :
    arf m U F pre (L + 1) lo = (List.range (m - lo)).all (fun i => arf m U F (pre ++ [lo + i]) L (lo + i)) := by
  unfold arf
  show ((List.range (m - lo)).flatMap (fun i => (multis m L (lo + i)).map ((lo + i) :: ·))).all _ = _
  rw [all_flatMap]
  apply all_congr
  intro i
  rw [all_map]
  apply all_congr
  intro c
  show (!(hodgeB m U (pre ++ (lo + i) :: c)) || reach m U F (pre ++ (lo + i) :: c)) = _
  rw [append_cons_assoc]

theorem top : allReach 49 U49 6 = arf 49 U49 6 [] 6 1 := rfl

end Reach49

#print axioms Reach49.and_assoc'
#print axioms Reach49.all_append
#print axioms Reach49.all_map
#print axioms Reach49.all_flatMap
#print axioms Reach49.all_congr
#print axioms Reach49.all_split
#print axioms Reach49.all_cons_true
#print axioms Reach49.all_split1
#print axioms Reach49.append_cons_assoc
#print axioms Reach49.arf_split
#print axioms Reach49.top
