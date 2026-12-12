/-
  lang/KronSDivs — signed divisor lists and their Cartesian product (Kronecker's factorisation over ℤ, TowerExists
  step T4, number-field route, step K5b: if g h = f then g(x) is a signed divisor of f(x) ≠ 0, so the value tuples of a
  factor at the nodes lie in a finite product list).
    absI, absI_mul          own absolute value on Int (not Int.natAbs); |a b| = |a| |b|
    pmL, sdivs              ±d for d in a list; the signed divisors of n
    mem_sdivs               a b = n, n ≠ 0 ⇒ a ∈ sdivs n                     (completeness)
    consAll, prodAux, prodL the Cartesian product of a list of lists
    AllIn, mem_prodL        v_i ∈ L_i for all i ⇒ (v_0, …, v_k) ∈ prodL [L_0, …, L_k]
  Lean 4 core plus FTAChain and lang/KronDivs; proofs by hand, no axioms.
-/
import lang.KronDivs

namespace KronSDivs

open FTAChain KronDivs

/-- own absolute value. -/
def absI : Int → Nat
  | .ofNat a => a
  | .negSucc a => a + 1

theorem absI_negOfNat : ∀ k, absI (Int.negOfNat k) = k
  | 0 => rfl
  | _ + 1 => rfl

/-- |a b| = |a| |b|. -/
theorem absI_mul (a b : Int) : absI (a * b) = absI a * absI b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n => exact absI_negOfNat (m * (n + 1))
  | negSucc m =>
    cases b with
    | ofNat n => exact absI_negOfNat ((m + 1) * n)
    | negSucc n => rfl

/-- d and −d for every d of the list. -/
def pmL : List Nat → List Int
  | [] => []
  | d :: l => Int.ofNat d :: Int.negOfNat d :: pmL l

/-- the signed divisors of n. -/
def sdivs (n : Int) : List Int := pmL (divsTo (absI n) (absI n))

theorem mem_pmL (d : Nat) : ∀ l : List Nat, List.Mem d l →
    List.Mem (Int.ofNat d) (pmL l) ∧ List.Mem (Int.negOfNat d) (pmL l)
  | [], h => nomatch h
  | e :: l, h => by
    cases h with
    | head => exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ h' =>
      have ih := mem_pmL d l h'
      exact ⟨List.Mem.tail _ (List.Mem.tail _ ih.1), List.Mem.tail _ (List.Mem.tail _ ih.2)⟩

/-- an integer is ±|a|. -/
theorem pm_of_abs (a : Int) (k : Nat) (h : absI a = k) : a = Int.ofNat k ∨ a = Int.negOfNat k := by
  cases a with
  | ofNat m => exact Or.inl (congrArg Int.ofNat h)
  | negSucc m =>
    apply Or.inr
    rw [← h]
    rfl

/-- **completeness**: a b = n with n ≠ 0 (|n| = j + 1) ⇒ a is a listed signed divisor of n. -/
theorem mem_sdivs (a b n : Int) (h : a * b = n) (j : Nat) (hj : absI n = j + 1) : List.Mem a (sdivs n) := by
  have hm : absI n = absI a * absI b := (congrArg absI h).symm.trans (absI_mul a b)
  have hd : Dv (absI a) (j + 1) := ⟨absI b, hj.symm.trans (hm.trans (Nat.mul_comm _ _))⟩
  have hs : sdivs n = pmL (divsTo (j + 1) (j + 1)) := by
    show pmL (divsTo (absI n) (absI n)) = _
    rw [hj]
  rw [hs]
  cases ha : absI a with
  | zero =>
    have h0 : j + 1 = 0 := hj.symm.trans (hm.trans (by rw [ha]; exact Nat.zero_mul _))
    exact Nat.noConfusion h0
  | succ k =>
    rw [ha] at hd
    match dv_le (k + 1) j hd with
    | ⟨t, ht⟩ =>
      have hmem : List.Mem (k + 1) (divsTo (j + 1) (k + 1 + t)) := mem_divs k (j + 1) hd t
      rw [ht] at hmem
      have both := mem_pmL (k + 1) _ hmem
      cases pm_of_abs a (k + 1) ha with
      | inl e => rw [e]; exact both.1
      | inr e => rw [e]; exact both.2

/-- x :: t for every t of the list. -/
def consAll (x : Int) : List (List Int) → List (List Int)
  | [] => []
  | t :: ts => (x :: t) :: consAll x ts

/-- the tuples x :: t, x from the list, t from ts. -/
def prodAux (ts : List (List Int)) : List Int → List (List Int)
  | [] => []
  | x :: xs => consAll x ts ++ prodAux ts xs

/-- the Cartesian product. -/
def prodL : List (List Int) → List (List Int)
  | [] => [[]]
  | L :: Ls => prodAux (prodL Ls) L

/-- v_i ∈ L_i for every i (same length). -/
def AllIn : List (List Int) → List Int → Prop
  | [], vs => vs = []
  | L :: Ls, vs =>
    match vs with
    | [] => False
    | v :: vs' => List.Mem v L ∧ AllIn Ls vs'

theorem mem_app_l {α : Type} (y : α) : ∀ (l m : List α), List.Mem y l → List.Mem y (l ++ m)
  | [], _, h => nomatch h
  | a :: l, m, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l y l m h')

theorem mem_app_r {α : Type} (y : α) : ∀ (l m : List α), List.Mem y m → List.Mem y (l ++ m)
  | [], _, h => h
  | _ :: l, m, h => List.Mem.tail _ (mem_app_r y l m h)

theorem mem_consAll (x : Int) (t : List Int) : ∀ ts : List (List Int), List.Mem t ts → List.Mem (x :: t) (consAll x ts)
  | [], h => nomatch h
  | s :: ts, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_consAll x t ts h')

theorem mem_prodAux (x : Int) (t : List Int) (ts : List (List Int)) (ht : List.Mem t ts) :
    ∀ xs : List Int, List.Mem x xs → List.Mem (x :: t) (prodAux ts xs)
  | [], h => nomatch h
  | y :: xs, h => by
    cases h with
    | head => exact mem_app_l _ _ _ (mem_consAll x t ts ht)
    | tail _ h' => exact mem_app_r _ _ _ (mem_prodAux x t ts ht xs h')

/-- **completeness of the product**: a tuple with v_i ∈ L_i is listed. -/
theorem mem_prodL : ∀ (Ls : List (List Int)) (vs : List Int), AllIn Ls vs → List.Mem vs (prodL Ls)
  | [], vs, h => by
    have e : vs = [] := h
    rw [e]
    exact List.Mem.head _
  | L :: Ls, vs, h => by
    cases vs with
    | nil => exact False.elim h
    | cons v vs' =>
      have h' : List.Mem v L ∧ AllIn Ls vs' := h
      exact mem_prodAux v vs' (prodL Ls) (mem_prodL Ls vs' h'.2) L h'.1

end KronSDivs

#print axioms KronSDivs.absI_negOfNat
#print axioms KronSDivs.absI_mul
#print axioms KronSDivs.mem_pmL
#print axioms KronSDivs.pm_of_abs
#print axioms KronSDivs.mem_sdivs
#print axioms KronSDivs.mem_app_l
#print axioms KronSDivs.mem_app_r
#print axioms KronSDivs.mem_consAll
#print axioms KronSDivs.mem_prodAux
#print axioms KronSDivs.mem_prodL
