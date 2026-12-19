/-
  lib/PolWDiv.lean — T46 shared library: exact division and the recursion list of window 1's lang/WittPoly
  (fourth step of the open step L-WITTPOLY; lib/PolWEval, lib/PolWMul, lib/PolWGhost).
    divW, nthW, wittList                        as in lang/WittPoly (verbatim)
    divOK m f                                   every coefficient of f is divisible by m (a Bool test)
    eval_divW                                   divOK m f → evalW (divW m f) · m = evalW f
    len_wittList, nthW_wittList_lt, nthW_wittList_top
                                                the list has n + 1 entries; earlier entries are kept; the new entry
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWGhost

namespace LibPolWDiv
open DetChain LibRing LibCastZ LibPolWEval LibPolWMul LibPolWGhost

/-- coefficientwise division by m (as in lang/WittPoly). -/
def divW (m : Int) (p : PolW) : PolW := p.map (fun t => (t.1, t.2 / m))

/-- the entry i of a list of polynomials (as in lang/WittPoly). -/
def nthW : List PolW → Nat → PolW
  | [], _ => []
  | x :: _, 0 => x
  | _ :: l, i + 1 => nthW l i

/-- [Q_0, …, Q_N], Q_n = (num n − Σ_(i<n) p^i Q_i^(p^(n−i))) / p^n (as in lang/WittPoly). -/
def wittList (p : Nat) (num : Nat → PolW) : Nat → List PolW
  | 0 => [num 0]
  | n + 1 =>
    let S := wittList p num n
    S ++ [divW (Int.ofNat (p ^ (n + 1)))
      ((List.range (n + 1)).foldl (fun acc i =>
        addW acc (scW (-(Int.ofNat (p ^ i))) (powW (nthW S i) (p ^ (n + 1 - i))))) (num (n + 1)))]

/-- every coefficient is divisible by m. -/
def divOK (m : Int) : PolW → Bool
  | [] => true
  | t :: l => decide (t.2 / m * m = t.2) && divOK m l

theorem divOK_head {m : Int} {t : MonW × Int} {l : PolW} (h : divOK m (t :: l) = true) : t.2 / m * m = t.2 := by
  cases hd : decide (t.2 / m * m = t.2) with
  | true => exact of_decide_eq_true hd
  | false =>
    have : divOK m (t :: l) = false := by show (decide (t.2 / m * m = t.2) && divOK m l) = false; rw [hd]; rfl
    rw [this] at h; exact Bool.noConfusion h

theorem divOK_tail {m : Int} {t : MonW × Int} {l : PolW} (h : divOK m (t :: l) = true) : divOK m l = true := by
  have e : decide (t.2 / m * m = t.2) = true := by
    cases hd : decide (t.2 / m * m = t.2) with
    | true => rfl
    | false =>
      have : divOK m (t :: l) = false := by show (decide (t.2 / m * m = t.2) && divOK m l) = false; rw [hd]; rfl
      rw [this] at h; exact Bool.noConfusion h
  have : divOK m (t :: l) = divOK m l := by show (decide (t.2 / m * m = t.2) && divOK m l) = _; rw [e]; rfl
  rw [← this]; exact h

section
variable {R : Type} (K : CRing R)

/-- **Exact division: evalW (divW m f) · m = evalW f.** -/
theorem eval_divW (x : Nat → R) (m : Int) : ∀ f : PolW, divOK m f = true →
    K.mul (evalW K x (divW m f)) (intK K m) = evalW K x f
  | [], _ => by show K.mul K.zero _ = K.zero; generalize intK K m = u; lib_ring
  | t :: l, h => by
    show K.mul (K.add (K.mul (intK K (t.2 / m)) (monK K x t.1 0)) (evalW K x (divW m l))) (intK K m) =
      K.add (K.mul (intK K t.2) (monK K x t.1 0)) (evalW K x l)
    rw [← eval_divW x m l (divOK_tail h)]
    have e : K.mul (intK K (t.2 / m)) (intK K m) = intK K t.2 := by rw [← intK_mul, divOK_head h]
    rw [← e]
    generalize intK K (t.2 / m) = a; generalize intK K m = b; generalize monK K x t.1 0 = u
    generalize evalW K x (divW m l) = w; lib_ring

end

/-! ## The recursion list -/

theorem len_app_one {A : Type} (a : A) : ∀ l : List A, (l ++ [a]).length = l.length + 1
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_app_one a l)

theorem len_wittList (p : Nat) (num : Nat → PolW) : ∀ n, (wittList p num n).length = n + 1
  | 0 => rfl
  | n + 1 => by
    show (wittList p num n ++ [_]).length = n + 1 + 1
    rw [len_app_one, len_wittList p num n]

theorem nthW_app_lt (a : PolW) : ∀ (l : List PolW) (i : Nat), i < l.length → nthW (l ++ [a]) i = nthW l i
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nthW_app_lt a l i (Nat.lt_of_succ_lt_succ h)

theorem nthW_app_len (a : PolW) : ∀ l : List PolW, nthW (l ++ [a]) l.length = a
  | [] => rfl
  | _ :: l => nthW_app_len a l

/-- **Earlier entries are kept.** -/
theorem nthW_wittList_lt (p : Nat) (num : Nat → PolW) (n i : Nat) (h : i < n + 1) :
    nthW (wittList p num (n + 1)) i = nthW (wittList p num n) i := by
  show nthW (wittList p num n ++ [_]) i = _
  rw [nthW_app_lt _ _ i (by rw [len_wittList]; exact h)]

/-- **The new entry.** -/
theorem nthW_wittList_top (p : Nat) (num : Nat → PolW) (n : Nat) :
    nthW (wittList p num (n + 1)) (n + 1) = divW (Int.ofNat (p ^ (n + 1)))
      ((List.range (n + 1)).foldl (fun acc i =>
        addW acc (scW (-(Int.ofNat (p ^ i))) (powW (nthW (wittList p num n) i) (p ^ (n + 1 - i))))) (num (n + 1))) := by
  show nthW (wittList p num n ++ [_]) (n + 1) = _
  have e := nthW_app_len (divW (Int.ofNat (p ^ (n + 1)))
      ((List.range (n + 1)).foldl (fun acc i =>
        addW acc (scW (-(Int.ofNat (p ^ i))) (powW (nthW (wittList p num n) i) (p ^ (n + 1 - i))))) (num (n + 1))))
      (wittList p num n)
  rw [len_wittList] at e
  exact e

theorem nthW_wittList_zero (p : Nat) (num : Nat → PolW) : nthW (wittList p num 0) 0 = num 0 := rfl

end LibPolWDiv

#print axioms LibPolWDiv.divW
#print axioms LibPolWDiv.nthW
#print axioms LibPolWDiv.wittList
#print axioms LibPolWDiv.divOK
#print axioms LibPolWDiv.divOK_head
#print axioms LibPolWDiv.divOK_tail
#print axioms LibPolWDiv.eval_divW
#print axioms LibPolWDiv.len_app_one
#print axioms LibPolWDiv.len_wittList
#print axioms LibPolWDiv.nthW_app_lt
#print axioms LibPolWDiv.nthW_app_len
#print axioms LibPolWDiv.nthW_wittList_lt
#print axioms LibPolWDiv.nthW_wittList_top
#print axioms LibPolWDiv.nthW_wittList_zero
