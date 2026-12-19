/-
  lang/DetPTab — the Laplace determinant GalRep.detP on matrices given by tables (LGL P2d-0, K7c, MG9d-3c-3h: the
  characteristic polynomial of θ on its own layer, towards charPoly (mulMatZ h θ) = G). The matrix X I − A of
  GalRep.xMinus is built with List.range; here List.range n is the list 0, …, n − 1 of the recursive table lst
  (range_map: (List.range n).map g = lst g n, through up and List.range.loop), so
      xMinus n A = lst (fun i => lst (fun j => xe A i j) n) n                                     (xMinus_tab)
  Deleting the entry j ≤ t of a table of length t + 1 gives the table of g ∘ skip j (drop_lst), and the first-row
  expansion of a square table is a lapSum whose minors are again square tables (detP_tab):
      detP (k+1) T(P) = lapSum (j ↦ detP k T(P (· + 1) (skip j ·))) (row 0 of P) 0.
    lst, lst_ext, up, app_nil, app_assoc, up_snoc, loop_up, up_lst, range_map, xe, xMinus_tab, skip, drop_lst,
    map_lst, Agree, lapSum_agree, agree_lst, tab, detP_tab
  Lean 4 core plus lang/GalRep, lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lang.GalRep
import lib.Semi

namespace DetPTab

open NumField GalRep

/-- the list f 0, …, f (t − 1). -/
def lst {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | t + 1 => f 0 :: lst (fun k => f (k + 1)) t

theorem lst_ext {α : Type} : ∀ (t : Nat) (f g : Nat → α), (∀ k, f k = g k) → lst f t = lst g t
  | 0, _, _, _ => rfl
  | t + 1, f, g, h => by
    show f 0 :: lst (fun k => f (k + 1)) t = g 0 :: lst (fun k => g (k + 1)) t
    rw [h 0, lst_ext t (fun k => f (k + 1)) (fun k => g (k + 1)) (fun k => h (k + 1))]

/-- a, a + 1, …, a + t − 1. -/
def up (a : Nat) : Nat → List Nat
  | 0 => []
  | t + 1 => a :: up (a + 1) t

theorem app_nil {α : Type} : ∀ l : List α, l ++ [] = l
  | [] => rfl
  | x :: l => congrArg (x :: ·) (app_nil l)

theorem app_assoc {α : Type} : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (app_assoc a b c)

theorem up_snoc : ∀ (k a : Nat), up a (k + 1) = up a k ++ [a + k]
  | 0, _ => rfl
  | k + 1, a => by
    show a :: up (a + 1) (k + 1) = a :: (up (a + 1) k ++ [a + (k + 1)])
    rw [up_snoc k (a + 1), (by lib_nat : a + 1 + k = a + (k + 1))]

theorem loop_up : ∀ (k : Nat) (acc : List Nat), List.range.loop k acc = up 0 k ++ acc
  | 0, _ => rfl
  | k + 1, acc => by
    show List.range.loop k (k :: acc) = up 0 (k + 1) ++ acc
    rw [loop_up k (k :: acc), up_snoc k 0, app_assoc, (by lib_nat : 0 + k = k)]
    try rfl

theorem up_lst {α : Type} (g : Nat → α) : ∀ (t a : Nat), (up a t).map g = lst (fun k => g (a + k)) t
  | 0, _ => rfl
  | t + 1, a => by
    show g a :: (up (a + 1) t).map g = g (a + 0) :: lst (fun k => g (a + (k + 1))) t
    rw [up_lst g t (a + 1)]
    exact congrArg (g a :: ·) (lst_ext t _ _ (fun k => congrArg g (by lib_nat)))

/-- **List.range as a table.** -/
theorem range_map {α : Type} (g : Nat → α) (n : Nat) : (List.range n).map g = lst g n := by
  show (List.range.loop n []).map g = lst g n
  rw [loop_up, app_nil, up_lst g n 0]
  exact lst_ext n _ _ (fun k => congrArg g (by lib_nat))

/-- the entry (i, j) of X I − A. -/
def xe (A : Mat) (i j : Nat) : ZP := if i == j then [-(entry A i j), 1] else [-(entry A i j)]

/-- **X I − A as a table.** -/
theorem xMinus_tab (n : Nat) (A : Mat) : xMinus n A = lst (fun i => lst (fun j => xe A i j) n) n := by
  show (List.range n).map (fun i => (List.range n).map (fun j => xe A i j)) = _
  rw [range_map]
  exact lst_ext n _ _ (fun i => range_map (fun j => xe A i j) n)

/-- the k-th index left after deleting j. -/
def skip : Nat → Nat → Nat
  | 0, k => k + 1
  | _ + 1, 0 => 0
  | j + 1, k + 1 => skip j k + 1

/-- **deleting the entry j ≤ t of a table of length t + 1.** -/
theorem drop_lst {α : Type} : ∀ (j t : Nat) (g : Nat → α), j ≤ t → dropAt (lst g (t + 1)) j = lst (fun k => g (skip j k)) t
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, t + 1, g, h => by
    show g 0 :: dropAt (lst (fun k => g (k + 1)) (t + 1)) j = g 0 :: lst (fun k => g (skip j k + 1)) t
    rw [drop_lst j t (fun k => g (k + 1)) (Nat.le_of_succ_le_succ h)]

theorem map_lst {α β : Type} (h : α → β) : ∀ (t : Nat) (R : Nat → α), (lst R t).map h = lst (fun i => h (R i)) t
  | 0, _ => rfl
  | t + 1, R => congrArg (h (R 0) :: ·) (map_lst h t (fun i => R (i + 1)))

/-- the minors mi, mi' agree at the column indices j, j + 1, … met along the row r. -/
def Agree (mi mi' : Nat → ZP) : List ZP → Nat → Prop
  | [], _ => True
  | _ :: r, j => mi j = mi' j ∧ Agree mi mi' r (j + 1)

theorem lapSum_agree (mi mi' : Nat → ZP) : ∀ (r : List ZP) (j : Nat), Agree mi mi' r j → lapSum mi r j = lapSum mi' r j
  | [], _, _ => rfl
  | c :: r, j, h => by
    show addZ (scZ (if j % 2 == 0 then 1 else -1) (mulZ c (mi j))) (lapSum mi r (j + 1))
      = addZ (scZ (if j % 2 == 0 then 1 else -1) (mulZ c (mi' j))) (lapSum mi' r (j + 1))
    rw [h.1, lapSum_agree mi mi' r (j + 1) h.2]

theorem agree_off (mi mi' : Nat → ZP) (b : Nat) (hb : ∀ j, j < b → mi j = mi' j) :
    ∀ (t j0 : Nat) (f : Nat → ZP), j0 + t ≤ b → Agree mi mi' (lst f t) j0
  | 0, _, _, _ => True.intro
  | t + 1, j0, f, h =>
    ⟨hb j0 (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right j0 t)) h),
      agree_off mi mi' b hb t (j0 + 1) (fun k => f (k + 1))
        (Nat.le_trans (Nat.le_of_eq (by lib_nat : j0 + 1 + t = j0 + (t + 1))) h)⟩

theorem agree_lst (mi mi' : Nat → ZP) (t : Nat) (f : Nat → ZP) (hb : ∀ j, j < t → mi j = mi' j) :
    Agree mi mi' (lst f t) 0 :=
  agree_off mi mi' t hb t 0 f (Nat.le_of_eq (by lib_nat))

/-- the square table of P with n rows and columns. -/
def tab (P : Nat → Nat → ZP) (n : Nat) : PMat := lst (fun i => lst (P i) n) n

/-- **first-row expansion of a square table**: the minors are square tables again. -/
theorem detP_tab (k : Nat) (P : Nat → Nat → ZP) :
    detP (k + 1) (tab P (k + 1))
      = lapSum (fun j => detP k (tab (fun i c => P (i + 1) (skip j c)) k)) (lst (P 0) (k + 1)) 0 := by
  show lapSum (fun j => detP k ((lst (fun i => lst (P (i + 1)) (k + 1)) k).map (fun row => dropAt row j)))
      (lst (P 0) (k + 1)) 0 = _
  apply lapSum_agree
  apply agree_lst
  intro j hj
  show detP k ((lst (fun i => lst (P (i + 1)) (k + 1)) k).map (fun row => dropAt row j))
    = detP k (lst (fun i => lst (fun c => P (i + 1) (skip j c)) k) k)
  rw [map_lst]
  exact congrArg (detP k) (lst_ext k _ _ (fun i => drop_lst j k (P (i + 1)) (Nat.le_of_lt_succ hj)))

end DetPTab

#print axioms DetPTab.lst
#print axioms DetPTab.lst_ext
#print axioms DetPTab.up
#print axioms DetPTab.app_nil
#print axioms DetPTab.app_assoc
#print axioms DetPTab.up_snoc
#print axioms DetPTab.loop_up
#print axioms DetPTab.up_lst
#print axioms DetPTab.range_map
#print axioms DetPTab.xe
#print axioms DetPTab.xMinus_tab
#print axioms DetPTab.skip
#print axioms DetPTab.drop_lst
#print axioms DetPTab.map_lst
#print axioms DetPTab.Agree
#print axioms DetPTab.lapSum_agree
#print axioms DetPTab.agree_off
#print axioms DetPTab.agree_lst
#print axioms DetPTab.tab
#print axioms DetPTab.detP_tab
