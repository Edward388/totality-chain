/-
  ym/AnimalDeg — T27, cycle 45 (area law, lattice-animal count, step 6): plaquettes touching a support, counted by link degree.
    nzv, nz       the 0/1 support indicator and its size
    dot, degV     link-wise products; degV P = number of plaquettes of P on each link
    touch_ov      a touching plaquette shares at least one link with S
    dot_zadd, sum_ov   Σ_q (shared links of q and S) = Σ_{links of S} deg
    dot_le        entries ≤ D ⇒ dot a v ≤ D · Σ a
    examined_le   (exT P e S, every link in ≤ D plaquettes) #e ≤ D · |supp S|
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AnimalTouch

namespace AnimalDeg

open YMChain GKS S2cComp AnimalTouch

def nzv : List Nat → List Nat
  | [] => []
  | a :: s => (if a = 0 then 0 else 1) :: nzv s

def sumN : List Nat → Nat
  | [] => 0
  | a :: s => a + sumN s

def nz (s : List Nat) : Nat := sumN (nzv s)

def dot : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def degV : List (List Nat) → List Nat
  | [] => []
  | q :: P => zadd (nzv q) (degV P)

def allLe : List Nat → Nat → Prop
  | [], _ => True
  | x :: v, D => x ≤ D ∧ allLe v D

theorem one_of (a : Nat) (h : (a != 0) = true) : (if a = 0 then 0 else 1) = 1 :=
  FiniteRecChain.ite_neg' _ _ (bne_ne a h)

theorem touch_ov : ∀ (q S : List Nat), touch q S = true → 1 ≤ dot (nzv S) (nzv q)
  | [], _, h => absurd h (fun e => Bool.noConfusion e)
  | _ :: _, [], h => absurd h (fun e => Bool.noConfusion e)
  | a :: q, b :: S, h => by
    show 1 ≤ (if b = 0 then 0 else 1) * (if a = 0 then 0 else 1) + dot (nzv S) (nzv q)
    rcases or_cases _ _ h with h' | h'
    · rw [one_of b (and_r _ _ h'), one_of a (and_l _ _ h')]
      exact Nat.le_add_right 1 _
    · exact Nat.le_trans (touch_ov q S h') (Nat.le_add_left _ _)

def sumOv : List (List Nat) → List Nat → Nat
  | [], _ => 0
  | q :: P, S => dot (nzv S) (nzv q) + sumOv P S

theorem cnt_le_ov : ∀ (P : List (List Nat)) (e : List Bool) (S : List Nat), P.length = e.length → exT P e S → cnt e ≤ sumOv P S
  | [], [], _, _, _ => Nat.le_refl 0
  | q :: P, y :: e, S, h, hE => by
    show (if y = true then 1 else 0) + cnt e ≤ dot (nzv S) (nzv q) + sumOv P S
    apply Nat.add_le_add _ (cnt_le_ov P e S (Nat.succ.inj h) hE.2)
    by_cases hy : y = true
    · rw [FiniteRecChain.ite_pos' _ _ hy]; exact touch_ov q S (hE.1 hy)
    · rw [FiniteRecChain.ite_neg' _ _ hy]; exact Nat.zero_le _

theorem dot_nil : ∀ a : List Nat, dot a [] = 0
  | [] => rfl
  | _ :: _ => rfl

theorem dot_zadd : ∀ (a b c : List Nat), dot a (zadd b c) = dot a b + dot a c
  | [], _, _ => rfl
  | _ :: _, [], c => (Nat.zero_add _).symm
  | _ :: _, _ :: _, [] => rfl
  | x :: a, y :: b, z :: c => by
    show x * (y + z) + dot a (zadd b c) = (x * y + dot a b) + (x * z + dot a c)
    rw [dot_zadd a b c]
    generalize dot a b = u
    generalize dot a c = v
    lib_nat

theorem sum_ov : ∀ (P : List (List Nat)) (S : List Nat), sumOv P S = dot (nzv S) (degV P)
  | [], S => (dot_nil _).symm
  | q :: P, S => by
    show dot (nzv S) (nzv q) + sumOv P S = dot (nzv S) (zadd (nzv q) (degV P))
    rw [dot_zadd, sum_ov P S]

theorem dot_le (D : Nat) : ∀ (a v : List Nat), allLe v D → dot a v ≤ D * sumN a
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], _ => Nat.zero_le _
  | x :: a, y :: v, h => by
    show x * y + dot a v ≤ D * (x + sumN a)
    rw [Nat.left_distrib]
    apply Nat.add_le_add _ (dot_le D a v h.2)
    rw [Nat.mul_comm D x]
    exact Nat.mul_le_mul_left x h.1

/-- **Examined plaquettes are at most D · |supp S|.** -/
theorem examined_le (P : List (List Nat)) (e : List Bool) (S : List Nat) (D : Nat)
    (hl : P.length = e.length) (hE : exT P e S) (hD : allLe (degV P) D) : cnt e ≤ D * nz S := by
  have := cnt_le_ov P e S hl hE
  rw [sum_ov] at this
  exact Nat.le_trans this (dot_le D _ _ hD)

end AnimalDeg

#print axioms AnimalDeg.nzv
#print axioms AnimalDeg.sumN
#print axioms AnimalDeg.nz
#print axioms AnimalDeg.dot
#print axioms AnimalDeg.degV
#print axioms AnimalDeg.allLe
#print axioms AnimalDeg.one_of
#print axioms AnimalDeg.touch_ov
#print axioms AnimalDeg.sumOv
#print axioms AnimalDeg.cnt_le_ov
#print axioms AnimalDeg.dot_nil
#print axioms AnimalDeg.dot_zadd
#print axioms AnimalDeg.sum_ov
#print axioms AnimalDeg.dot_le
#print axioms AnimalDeg.examined_le
