/-
  ns/AbelCount.lean — T37 cycle 947 (goal G624c, piece 5): Abel summation against counting functions, over any
  commutative ring. For a list of naturals n_p ≤ M and any f : ℕ → R, with g_j = f_j − f_{j+1} and
  cnt(l, j) = #{p : n_p ≤ j}:
    abel_list   Σ_p f(n_p) = Σ_{j<M} cnt(l, j)·g_j + |l|·f(M).
  With n_p = |k_p|_∞, f(n) = n^{−4}, the cube count cnt(l, j) ≤ (2j+1)³ (CubeCount) and
  (2j+1)³((j+1)⁴ − j⁴) ≤ 51 j³(j+1)³ this bounds Σ_p |k_p|_∞^{−4} uniformly in the truncation.

  Lean 4 core plus NSChain (sumN, sumN_add, sumN_zero), lib/RingTac.
-/
import ns.DyadicLarge
import lib.RingTac

namespace AbelCount
open DetChain NSChain LibRing

/-- the number of entries ≤ j -/
def cnt : List Nat → Nat → Nat
  | [], _ => 0
  | n :: l, j => cond (Nat.ble n j) (cnt l j + 1) (cnt l j)

section Gen
variable {R : Type} (K : CRing R)

/-- indicator of n ≤ j -/
def ind (n j : Nat) : R := cond (Nat.ble n j) K.one K.zero

def gd (f : Nat → R) (j : Nat) : R := K.add (f j) (K.neg (f (j + 1)))

def lsumN (h : Nat → R) : List Nat → R
  | [] => K.zero
  | n :: l => K.add (h n) (lsumN h l)

theorem ble_false {n j : Nat} (h : j < n) : Nat.ble n j = false := by
  cases hb : Nat.ble n j with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true hb)) (Nat.lt_irrefl j)

theorem zero_below (f : Nat → R) (n : Nat) :
    ∀ J, J ≤ n → sumN K (fun j => K.mul (ind K n j) (gd K f j)) J = K.zero
  | 0, _ => rfl
  | J + 1, h => by
    show K.add (sumN K (fun j => K.mul (ind K n j) (gd K f j)) J) (K.mul (ind K n J) (gd K f J)) = K.zero
    rw [zero_below f n J (Nat.le_of_lt h)]
    have hi : ind K n J = K.zero := by
      show cond (Nat.ble n J) K.one K.zero = K.zero
      rw [ble_false h]; rfl
    rw [hi]; lib_ring

theorem tele_one (f : Nat → R) (n : Nat) :
    ∀ M, n ≤ M → K.add (sumN K (fun j => K.mul (ind K n j) (gd K f j)) M) (f M) = f n
  | 0, h => by
    have e : n = 0 := Nat.eq_zero_of_le_zero h
    rw [e]; show K.add K.zero (f 0) = f 0; lib_ring
  | M + 1, h => by
    cases Nat.eq_or_lt_of_le h with
    | inl e =>
      rw [zero_below K f n (M + 1) (Nat.le_of_eq e.symm), e]; lib_ring
    | inr l =>
      have hM : n ≤ M := Nat.le_of_lt_succ l
      have ih := tele_one f n M hM
      have hi : ind K n M = K.one := by
        show cond (Nat.ble n M) K.one K.zero = K.one
        rw [Nat.ble_eq_true_of_le hM]; rfl
      show K.add (K.add (sumN K (fun j => K.mul (ind K n j) (gd K f j)) M) (K.mul (ind K n M) (gd K f M)))
        (f (M + 1)) = f n
      rw [hi, ← ih]
      show _ = K.add (sumN K (fun j => K.mul (ind K n j) (gd K f j)) M) (f M)
      generalize sumN K (fun j => K.mul (ind K n j) (gd K f j)) M = S
      show K.add (K.add S (K.mul K.one (K.add (f M) (K.neg (f (M + 1)))))) (f (M + 1)) = K.add S (f M)
      lib_ring

theorem sumN_congr (f g : Nat → R) (h : ∀ j, f j = g j) : ∀ N, sumN K f N = sumN K g N
  | 0 => rfl
  | N + 1 => by
    show K.add (sumN K f N) (f N) = K.add (sumN K g N) (g N)
    rw [sumN_congr f g h N, h N]

theorem cnt_step (n : Nat) (l : List Nat) (g : Nat → R) (j : Nat) :
    K.mul (castN K (cnt (n :: l) j)) (g j) = K.add (K.mul (ind K n j) (g j)) (K.mul (castN K (cnt l j)) (g j)) := by
  show K.mul (castN K (cond (Nat.ble n j) (cnt l j + 1) (cnt l j))) (g j)
    = K.add (K.mul (cond (Nat.ble n j) K.one K.zero) (g j)) (K.mul (castN K (cnt l j)) (g j))
  generalize Nat.ble n j = b
  cases b with
  | true =>
    show K.mul (K.add K.one (castN K (cnt l j))) (g j) = K.add (K.mul K.one (g j)) (K.mul (castN K (cnt l j)) (g j))
    lib_ring
  | false =>
    show K.mul (castN K (cnt l j)) (g j) = K.add (K.mul K.zero (g j)) (K.mul (castN K (cnt l j)) (g j))
    lib_ring

theorem abel_list (f : Nat → R) (M : Nat) :
    ∀ (l : List Nat), (∀ n, n ∈ l → n ≤ M) →
      lsumN K f l = K.add (sumN K (fun j => K.mul (castN K (cnt l j)) (gd K f j)) M) (K.mul (castN K l.length) (f M))
  | [], _ => by
    show K.zero = K.add (sumN K (fun j => K.mul K.zero (gd K f j)) M) (K.mul K.zero (f M))
    have hz : sumN K (fun j => K.mul K.zero (gd K f j)) M = sumN K (fun _ => K.zero) M := by
      exact sumN_congr K _ _ (fun j => by show K.mul K.zero (gd K f j) = K.zero; lib_ring) M
    rw [hz, sumN_zero]; lib_ring
  | n :: l, h => by
    have ih := abel_list f M l (fun x hx => h x (List.Mem.tail _ hx))
    have t := tele_one K f n M (h n (List.Mem.head _))
    have hs : sumN K (fun j => K.mul (castN K (cnt (n :: l) j)) (gd K f j)) M
        = K.add (sumN K (fun j => K.mul (ind K n j) (gd K f j)) M) (sumN K (fun j => K.mul (castN K (cnt l j)) (gd K f j)) M) := by
      rw [← sumN_add]; exact sumN_congr K _ _ (fun j => cnt_step K n l (gd K f) j) M
    show K.add (f n) (lsumN K f l) = K.add (sumN K (fun j => K.mul (castN K (cnt (n :: l) j)) (gd K f j)) M)
      (K.mul (K.add K.one (castN K l.length)) (f M))
    rw [hs, ih, ← t]
    generalize sumN K (fun j => K.mul (ind K n j) (gd K f j)) M = A
    generalize sumN K (fun j => K.mul (castN K (cnt l j)) (gd K f j)) M = B
    lib_ring

end Gen

end AbelCount

#print axioms AbelCount.zero_below
#print axioms AbelCount.tele_one
#print axioms AbelCount.abel_list
