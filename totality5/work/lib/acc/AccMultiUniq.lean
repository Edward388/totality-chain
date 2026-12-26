/-
  lib/acc/AccMultiUniq.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 136 (U2/U3 of round 135):
  uniqueness of multilinear polynomials on the Boolean cube modulo any q. MP k is a multilinear polynomial in the
  first k variables, stored as p = (p0, p1) meaning p0 + x_{k−1}·p1. If its value is divisible by q at every Boolean
  input, every coefficient is divisible by q (uniq_dv; q = 0 gives the integer statement). Corollary: a polynomial
  congruent to AND_k mod q on the cube has top coefficient ≡ 1 (top_and), i.e. the full monomial x_0⋯x_{k−1} is
  present. Proof by splitting on the last variable (x = 0 kills p1, x = 1 then gives p1).
    MP, ev, AllDv, top, sub, zero, andP, ind_and, ev_congr, ev_sub, ev_zero, ev_andP, uniq_dv, top_dv, top_sub,
    top_andP, top_and
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModAccept

namespace LibAccMultiUniq
open LibAccModFlip LibAccModOr LibAccModOrQ

def MP : Nat → Type
  | 0 => Int
  | k + 1 => MP k × MP k

def ev : (k : Nat) → MP k → (Nat → Bool) → Int
  | 0, c, _ => c
  | k + 1, p, x => ev k p.1 x + ind (x k) * ev k p.2 x

def AllDv (q : Int) : (k : Nat) → MP k → Prop
  | 0, c => Dv q c
  | k + 1, p => AllDv q k p.1 ∧ AllDv q k p.2

def top : (k : Nat) → MP k → Int
  | 0, c => c
  | k + 1, p => top k p.2

def sub : (k : Nat) → MP k → MP k → MP k
  | 0, a, b => Int.sub a b
  | k + 1, a, b => (sub k a.1 b.1, sub k a.2 b.2)

def zero : (k : Nat) → MP k
  | 0 => (0 : Int)
  | k + 1 => (zero k, zero k)

def andP : (k : Nat) → MP k
  | 0 => (1 : Int)
  | k + 1 => (zero k, andP k)

theorem ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by
  cases a <;> cases b <;> rfl

theorem ev_congr (x y : Nat → Bool) : ∀ k (p : MP k), (∀ i, i < k → x i = y i) → ev k p x = ev k p y
  | 0, _, _ => rfl
  | k + 1, p, h => by
    show ev k p.1 x + ind (x k) * ev k p.2 x = ev k p.1 y + ind (y k) * ev k p.2 y
    rw [h k (Nat.lt_succ_self k), ev_congr x y k p.1 (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      ev_congr x y k p.2 (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem ev_sub (x : Nat → Bool) : ∀ k (a b : MP k), ev k (sub k a b) x = ev k a x - ev k b x
  | 0, _, _ => rfl
  | k + 1, a, b => by
    show ev k (sub k a.1 b.1) x + ind (x k) * ev k (sub k a.2 b.2) x =
      (ev k a.1 x + ind (x k) * ev k a.2 x) - (ev k b.1 x + ind (x k) * ev k b.2 x)
    rw [ev_sub x k a.1 b.1, ev_sub x k a.2 b.2]
    generalize ev k a.1 x = p
    generalize ev k a.2 x = r
    generalize ev k b.1 x = s
    generalize ev k b.2 x = u
    generalize ind (x k) = v
    lib_int

theorem ev_zero (x : Nat → Bool) : ∀ k, ev k (zero k) x = 0
  | 0 => rfl
  | k + 1 => by
    show ev k (zero k) x + ind (x k) * ev k (zero k) x = 0
    rw [ev_zero x k]
    generalize ind (x k) = v
    lib_int

theorem ev_andP (x : Nat → Bool) : ∀ k, ev k (andP k) x = ind (andN x k)
  | 0 => rfl
  | k + 1 => by
    show ev k (zero k) x + ind (x k) * ev k (andP k) x = ind (x k && andN x k)
    rw [ev_zero x k, ev_andP x k, ind_and]
    generalize ind (x k) = v
    generalize ind (andN x k) = w
    lib_int

/-- **Uniqueness modulo q.** -/
theorem uniq_dv (q : Int) : ∀ k (p : MP k), (∀ x, Dv q (ev k p x)) → AllDv q k p
  | 0, _, h => h (fun _ => false)
  | k + 1, p, h => by
    have h0 : ∀ x, Dv q (ev k p.1 x) := fun x => by
      have e := h (st x k false)
      have e1 : ev (k + 1) p (st x k false) = ev k p.1 x := by
        show ev k p.1 (st x k false) + ind (st x k false k) * ev k p.2 (st x k false) = ev k p.1 x
        rw [st_self, ev_congr (st x k false) x k p.1 (fun i hi => st_lt x k false i hi)]
        show ev k p.1 x + 0 * ev k p.2 (st x k false) = ev k p.1 x
        generalize ev k p.1 x = a
        generalize ev k p.2 (st x k false) = b
        lib_int
      rw [e1] at e
      exact e
    have h1 : ∀ x, Dv q (ev k p.2 x) := fun x => by
      have e := h (st x k true)
      have e1 : ev (k + 1) p (st x k true) - ev k p.1 x = ev k p.2 x := by
        show ev k p.1 (st x k true) + ind (st x k true k) * ev k p.2 (st x k true) - ev k p.1 x = ev k p.2 x
        rw [st_self, ev_congr (st x k true) x k p.1 (fun i hi => st_lt x k true i hi),
          ev_congr (st x k true) x k p.2 (fun i hi => st_lt x k true i hi)]
        show ev k p.1 x + 1 * ev k p.2 x - ev k p.1 x = ev k p.2 x
        generalize ev k p.1 x = a
        generalize ev k p.2 x = b
        lib_int
      rw [← e1]
      exact (dv_sub q _ _ e).mp (h0 x)
    exact ⟨uniq_dv q k p.1 h0, uniq_dv q k p.2 h1⟩

theorem top_dv (q : Int) : ∀ k (p : MP k), AllDv q k p → Dv q (top k p)
  | 0, _, h => h
  | k + 1, p, h => top_dv q k p.2 h.2

theorem top_sub : ∀ k (a b : MP k), top k (sub k a b) = top k a - top k b
  | 0, _, _ => rfl
  | k + 1, a, b => top_sub k a.2 b.2

theorem top_andP : ∀ k, top k (andP k) = 1
  | 0 => rfl
  | k + 1 => top_andP k

/-- **AND needs the full monomial.** -/
theorem top_and (q : Int) (k : Nat) (p : MP k) (h : ∀ x, Dv q (ev k p x - ind (andN x k))) : Dv q (top k p - 1) := by
  have hz := top_dv q k (sub k p (andP k)) (uniq_dv q k _ (fun x => by
    rw [ev_sub, ev_andP]
    exact h x))
  rw [top_sub, top_andP] at hz
  exact hz

end LibAccMultiUniq

#print axioms LibAccMultiUniq.ind_and
#print axioms LibAccMultiUniq.ev_congr
#print axioms LibAccMultiUniq.ev_sub
#print axioms LibAccMultiUniq.ev_zero
#print axioms LibAccMultiUniq.ev_andP
#print axioms LibAccMultiUniq.uniq_dv
#print axioms LibAccMultiUniq.top_dv
#print axioms LibAccMultiUniq.top_sub
#print axioms LibAccMultiUniq.top_andP
#print axioms LibAccMultiUniq.top_and
