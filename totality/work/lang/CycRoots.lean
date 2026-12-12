/-
  lang/CycRoots — roots of X^p = D^p in an integral domain (tool F6 of NFDom, generic part).
  Over a domain K with w^(n+1) = 1 and w^k ≠ 1 for 1 ≤ k ≤ n, and D ≠ 0, the n + 1 elements D w^j (j ≤ n) are
  distinct roots of T^(n+1) − D^(n+1); a further root X would give n + 2 distinct roots of a polynomial of length
  n + 2 with top coefficient 1, against LibPoly.allZ_of_roots. Hence X^(n+1) = D^(n+1) ⇒ X = D w^j.
    zs, ev_zs, len_zs, allZ_zs      the polynomial T^n
    lst, len_lst, mem_lst           the list D w^(k−1), …, D w^0
    pw_mul, pw_one, pw_ne_zero      (x y)^m = x^m y^m, 1^m = 1, w^k ≠ 0
    dist_ne, dist_lst, roots_lst    the D w^j are distinct roots
    search, roots_all               X^(n+1) = D^(n+1) ⇒ X = D w^j, j ≤ n
    hgs, hgeo                       Σ_(k<n) X^k D^(n−1−k) and (X − D) Σ = X^n − D^n
  Lean 4 core plus lib/Poly, lib/Semi, lang/Frobenius; proofs by hand (lib_ring), no axioms.
-/
import lib.Poly
import lib.Semi
import lang.Frobenius

namespace CycRoots

open DetChain LibPoly

section
variable {R : Type} (K : CRing R)

theorem eq_of_sub (a b : R) (h : K.add a (K.neg b) = K.zero) : a = b :=
  calc a = K.add (K.add a (K.neg b)) b := by lib_ring
    _ = K.add K.zero b := by rw [h]
    _ = b := by lib_ring

/-- the polynomial T^n as a coefficient list. -/
def zs : Nat → List R
  | 0 => [K.one]
  | n + 1 => K.zero :: zs n

theorem ev_zs (x : R) : ∀ n, ev K (zs K n) x = Frobenius.pw K x n
  | 0 => show K.add K.one (K.mul x K.zero) = K.one by lib_ring
  | n + 1 => by
    show K.add K.zero (K.mul x (ev K (zs K n) x)) = K.mul (Frobenius.pw K x n) x
    rw [ev_zs x n]
    lib_ring

theorem len_zs : ∀ n, (zs K n).length = n + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_zs n)

theorem allZ_zs (h10 : K.one ≠ K.zero) : ∀ n, ¬ AllZ K (zs K n)
  | 0 => fun h => h10 h.1
  | n + 1 => fun h => allZ_zs h10 n h.2

/-- D w^(k−1), …, D w^0. -/
def lst (D w : R) : Nat → List R
  | 0 => []
  | k + 1 => K.mul D (Frobenius.pw K w k) :: lst D w k

theorem len_lst (D w : R) : ∀ k, (lst K D w k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_lst D w k)

theorem mem_lst (D w b : R) : ∀ k, b ∈ lst K D w k →
    Exists fun j : Nat => j < k ∧ b = K.mul D (Frobenius.pw K w j)
  | 0, h => nomatch h
  | k + 1, h => by
    cases h with
    | head => exact ⟨k, Nat.lt_succ_self k, rfl⟩
    | tail _ h' =>
      match mem_lst D w b k h' with
      | ⟨j, hj, e⟩ => exact ⟨j, Nat.lt_succ_of_lt hj, e⟩

theorem pw_mul (x y : R) : ∀ m, Frobenius.pw K (K.mul x y) m = K.mul (Frobenius.pw K x m) (Frobenius.pw K y m)
  | 0 => show K.one = K.mul K.one K.one by lib_ring
  | m + 1 => by
    show K.mul (Frobenius.pw K (K.mul x y) m) (K.mul x y)
      = K.mul (K.mul (Frobenius.pw K x m) x) (K.mul (Frobenius.pw K y m) y)
    rw [pw_mul x y m]
    lib_ring

theorem pw_one : ∀ m, Frobenius.pw K K.one m = K.one
  | 0 => rfl
  | m + 1 => by
    show K.mul (Frobenius.pw K K.one m) K.one = K.one
    rw [pw_one m]
    lib_ring

theorem pw_add (x : R) (a : Nat) : ∀ b, Frobenius.pw K x (a + b) = K.mul (Frobenius.pw K x a) (Frobenius.pw K x b)
  | 0 => show Frobenius.pw K x a = K.mul (Frobenius.pw K x a) K.one by lib_ring
  | b + 1 => by
    show K.mul (Frobenius.pw K x (a + b)) x = K.mul (Frobenius.pw K x a) (K.mul (Frobenius.pw K x b) x)
    rw [pw_add x a b]
    lib_ring

theorem pw_pw (x : R) (a : Nat) : ∀ b, Frobenius.pw K (Frobenius.pw K x a) b = Frobenius.pw K x (a * b)
  | 0 => rfl
  | b + 1 => by
    show K.mul (Frobenius.pw K (Frobenius.pw K x a) b) (Frobenius.pw K x a) = Frobenius.pw K x (a * b + a)
    rw [pw_pw x a b, pw_add]

/-- Σ_(k<n) X^k D^(n−1−k). -/
def hgs (X D : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (Frobenius.pw K D n) (K.mul X (hgs X D n))

/-- (X − D) Σ_(k<n) X^k D^(n−1−k) = X^n − D^n. -/
theorem hgeo (X D : R) : ∀ n, K.mul (K.add X (K.neg D)) (hgs K X D n)
    = K.add (Frobenius.pw K X n) (K.neg (Frobenius.pw K D n))
  | 0 => show K.mul (K.add X (K.neg D)) K.zero = K.add K.one (K.neg K.one) by lib_ring
  | n + 1 => by
    show K.mul (K.add X (K.neg D)) (K.add (Frobenius.pw K D n) (K.mul X (hgs K X D n)))
      = K.add (K.mul (Frobenius.pw K X n) X) (K.neg (K.mul (Frobenius.pw K D n) D))
    rw [(show K.mul (K.add X (K.neg D)) (K.add (Frobenius.pw K D n) (K.mul X (hgs K X D n)))
        = K.add (K.mul (K.add X (K.neg D)) (Frobenius.pw K D n)) (K.mul X (K.mul (K.add X (K.neg D)) (hgs K X D n)))
        by lib_ring), hgeo X D n]
    lib_ring

section dom
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (w : R) (n : Nat) (hw : Frobenius.pw K w (n + 1) = K.one)
  (ho : ∀ k, 1 ≤ k → k ≤ n → Frobenius.pw K w k ≠ K.one) (D : R) (hD : D ≠ K.zero)

include h10 hw in
theorem w_ne_zero : w ≠ K.zero := fun h => by
  have hz : Frobenius.pw K K.zero (n + 1) = K.zero := by
    show K.mul (Frobenius.pw K K.zero n) K.zero = K.zero
    lib_ring
  rw [h, hz] at hw
  exact h10 hw.symm

include hK h10 hw in
theorem pw_ne_zero : ∀ k, Frobenius.pw K w k ≠ K.zero
  | 0 => h10
  | k + 1 => fun h => match hK _ _ h with
    | Or.inl h1 => pw_ne_zero k h1
    | Or.inr h2 => w_ne_zero K h10 w n hw h2

include hK h10 hw ho hD in
/-- D w^k ≠ D w^j for j < k ≤ n. -/
theorem dist_ne (j k : Nat) (hjk : j < k) (hk : k ≤ n) :
    K.mul D (Frobenius.pw K w k) ≠ K.mul D (Frobenius.pw K w j) := fun e =>
  match Nat.le.dest hjk with
  | ⟨t, ht⟩ =>
    have hkt : k = j + (t + 1) := ht.symm.trans (by lib_nat)
    have e2 : K.mul D (K.mul (Frobenius.pw K w j) (K.add (Frobenius.pw K w (t + 1)) (K.neg K.one))) = K.zero := by
      have e' := e
      rw [hkt, pw_add] at e'
      rw [(show K.mul D (K.mul (Frobenius.pw K w j) (K.add (Frobenius.pw K w (t + 1)) (K.neg K.one)))
          = K.add (K.mul D (K.mul (Frobenius.pw K w j) (Frobenius.pw K w (t + 1))))
              (K.neg (K.mul D (Frobenius.pw K w j))) by lib_ring), e']
      lib_ring
    match hK _ _ e2 with
    | Or.inl h0 => hD h0
    | Or.inr h1 => match hK _ _ h1 with
      | Or.inl h2 => pw_ne_zero K hK h10 w n hw j h2
      | Or.inr h3 =>
        have htk : t + 1 ≤ k := Nat.le.intro (show t + 1 + j = k by rw [hkt]; lib_nat)
        ho (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) (Nat.le_trans htk hk) (eq_of_sub K _ _ h3)

include hK h10 hw ho hD in
theorem dist_lst : ∀ k, k ≤ n + 1 → Dist (lst K D w k)
  | 0, _ => trivial
  | k + 1, hk => ⟨fun b hb e => match mem_lst K D w b k hb with
      | ⟨j, hj, eb⟩ => dist_ne K hK h10 w n hw ho D hD j k hj (Nat.le_of_succ_le_succ hk) (e.symm.trans eb),
    dist_lst k (Nat.le_trans (Nat.le_succ k) hk)⟩

include hw in
theorem roots_lst (k : Nat) (x : R) (hx : x ∈ lst K D w k) :
    Frobenius.pw K x (n + 1) = Frobenius.pw K D (n + 1) :=
  match mem_lst K D w x k hx with
  | ⟨j, _, e⟩ => by
    rw [e, pw_mul, pw_pw, (by lib_nat : j * (n + 1) = (n + 1) * j), ← pw_pw, hw, pw_one]
    lib_ring

theorem search [DecidableEq R] (X : R) : ∀ N, (Exists fun j : Nat => j < N ∧ X = K.mul D (Frobenius.pw K w j)) ∨
    (∀ j, j < N → X ≠ K.mul D (Frobenius.pw K w j))
  | 0 => Or.inr (fun j hj => absurd hj (Nat.not_succ_le_zero j))
  | N + 1 => match search X N with
    | Or.inl ⟨j, hj, e⟩ => Or.inl ⟨j, Nat.lt_succ_of_lt hj, e⟩
    | Or.inr h => match decEq X (K.mul D (Frobenius.pw K w N)) with
      | isTrue e => Or.inl ⟨N, Nat.lt_succ_self N, e⟩
      | isFalse e => Or.inr (fun j hj => match Nat.lt_or_ge j N with
        | Or.inl hl => h j hl
        | Or.inr hg => by
          have hjN : j = N := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
          rw [hjN]
          exact e)

include hK h10 hw ho hD in
/-- **X^(n+1) = D^(n+1) ⇒ X = D w^j for some j ≤ n.** -/
theorem roots_all [DecidableEq R] (X : R) (hX : Frobenius.pw K X (n + 1) = Frobenius.pw K D (n + 1)) :
    Exists fun j : Nat => j < n + 1 ∧ X = K.mul D (Frobenius.pw K w j) :=
  match search K w D X (n + 1) with
  | Or.inl h => h
  | Or.inr h =>
    have hd : Dist (X :: lst K D w (n + 1)) := ⟨fun b hb e => match mem_lst K D w b (n + 1) hb with
      | ⟨j, hj, eb⟩ => h j hj (e.symm.trans eb), dist_lst K hK h10 w n hw ho D hD (n + 1) (Nat.le_refl _)⟩
    have hr : ∀ x, x ∈ X :: lst K D w (n + 1) →
        ev K (K.neg (Frobenius.pw K D (n + 1)) :: zs K n) x = K.zero := fun x hx => by
      have hx' : Frobenius.pw K x (n + 1) = Frobenius.pw K D (n + 1) := by
        cases hx with
        | head => exact hX
        | tail _ h' => exact roots_lst K w n hw D (n + 1) x h'
      show K.add (K.neg (Frobenius.pw K D (n + 1))) (K.mul x (ev K (zs K n) x)) = K.zero
      rw [ev_zs, ← hx']
      show K.add (K.neg (K.mul (Frobenius.pw K x n) x)) (K.mul x (Frobenius.pw K x n)) = K.zero
      lib_ring
    have hl : (K.neg (Frobenius.pw K D (n + 1)) :: zs K n).length ≤ (X :: lst K D w (n + 1)).length := by
      show (zs K n).length + 1 ≤ (lst K D w (n + 1)).length + 1
      (rw [len_zs, len_lst]) <;> exact Nat.le_refl _
    absurd (allZ_of_roots K hK _ _ hd hl hr).2 (allZ_zs K h10 n)

end dom

end

end CycRoots

#print axioms CycRoots.eq_of_sub
#print axioms CycRoots.zs
#print axioms CycRoots.ev_zs
#print axioms CycRoots.len_zs
#print axioms CycRoots.allZ_zs
#print axioms CycRoots.lst
#print axioms CycRoots.len_lst
#print axioms CycRoots.mem_lst
#print axioms CycRoots.pw_mul
#print axioms CycRoots.pw_one
#print axioms CycRoots.pw_add
#print axioms CycRoots.pw_pw
#print axioms CycRoots.hgs
#print axioms CycRoots.hgeo
#print axioms CycRoots.w_ne_zero
#print axioms CycRoots.pw_ne_zero
#print axioms CycRoots.dist_ne
#print axioms CycRoots.dist_lst
#print axioms CycRoots.roots_lst
#print axioms CycRoots.search
#print axioms CycRoots.roots_all
