/-
  lib/DegSubsets.lean — T46 shared library, cycle 702 (G569a): D_k as a sum over mixed matrices with k rows from B (first part of the G466 split 4).

    cons b g      first bit b, rest g
    SG n k F      Σ_{f : [0,n) → Bool, k of them true} F f   (recursion splitting off the first row)
    SG_add, SG_mul, SG_sum   linearity
    D_mix         D_k(A, B, 0) (size n) = SG n k (f ↦ det(mixF f A B))
  Lean 4 core only, no axioms.
-/
import lib.PrincMinor
import lib.DetPoly

namespace LibDegSubsets
open DetChain LibRing LibSum LibDet LibRowSubsets

variable {R : Type} (K : CRing R)

def cons (b : Bool) (g : Nat → Bool) : Nat → Bool
  | 0 => b
  | i + 1 => g i

def SG : Nat → Nat → ((Nat → Bool) → R) → R
  | 0, 0, F => F (fun _ => false)
  | 0, _ + 1, _ => K.zero
  | n + 1, 0, F => SG n 0 (fun g => F (cons false g))
  | n + 1, k + 1, F => K.add (SG n (k + 1) (fun g => F (cons false g))) (SG n k (fun g => F (cons true g)))

theorem SG_add : ∀ (n k : Nat) (F G : (Nat → Bool) → R), SG K n k (fun f => K.add (F f) (G f)) = K.add (SG K n k F) (SG K n k G)
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1, 0, F, G => SG_add n 0 _ _
  | n + 1, k + 1, F, G => by
    show K.add (SG K n (k + 1) _) (SG K n k _) = K.add (K.add (SG K n (k + 1) _) (SG K n k _)) (K.add (SG K n (k + 1) _) (SG K n k _))
    rw [SG_add n (k + 1), SG_add n k]
    generalize SG K n (k + 1) (fun g => F (cons false g)) = a; generalize SG K n (k + 1) (fun g => G (cons false g)) = b
    generalize SG K n k (fun g => F (cons true g)) = c; generalize SG K n k (fun g => G (cons true g)) = d; lib_ring

theorem SG_mul (c : R) : ∀ (n k : Nat) (F : (Nat → Bool) → R), SG K n k (fun f => K.mul c (F f)) = K.mul c (SG K n k F)
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => by show K.zero = K.mul c K.zero; lib_ring
  | n + 1, 0, F => SG_mul c n 0 _
  | n + 1, k + 1, F => by
    show K.add (SG K n (k + 1) _) (SG K n k _) = K.mul c (K.add (SG K n (k + 1) _) (SG K n k _))
    rw [SG_mul c n (k + 1), SG_mul c n k]
    generalize SG K n (k + 1) (fun g => F (cons false g)) = a; generalize SG K n k (fun g => F (cons true g)) = b; lib_ring

theorem SG_zero : ∀ (n k : Nat), SG K n k (fun _ => K.zero) = K.zero
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => SG_zero n 0
  | n + 1, k + 1 => by show K.add (SG K n (k + 1) _) (SG K n k _) = K.zero; rw [SG_zero n (k + 1), SG_zero n k]; lib_ring

theorem SG_sum (n k : Nat) (F : Nat → (Nat → Bool) → R) : ∀ l : List Nat,
    SG K n k (fun f => sum (toSemi K) (fun j => F j f) l) = sum (toSemi K) (fun j => SG K n k (F j)) l
  | [] => SG_zero K n k
  | j :: l => by
    show SG K n k (fun f => K.add (F j f) (sum (toSemi K) (fun j => F j f) l)) = K.add (SG K n k (F j)) _
    rw [SG_add, SG_sum n k F l]

theorem SG_congr : ∀ (n k : Nat) (F G : (Nat → Bool) → R), (∀ f, F f = G f) → SG K n k F = SG K n k G
  | 0, 0, _, _, h => h _
  | 0, _ + 1, _, _, _ => rfl
  | n + 1, 0, F, G, h => SG_congr n 0 _ _ (fun g => h _)
  | n + 1, k + 1, F, G, h => by
    show K.add (SG K n (k + 1) _) (SG K n k _) = K.add (SG K n (k + 1) _) (SG K n k _)
    rw [SG_congr n (k + 1) _ _ (fun g => h (cons false g)), SG_congr n k _ _ (fun g => h (cons true g))]

theorem SG_zero_deg : ∀ (n : Nat) (F : (Nat → Bool) → R), (∀ f g, (∀ i, f i = g i) → F f = F g) → SG K n 0 F = F (fun _ => false)
  | 0, _, _ => rfl
  | n + 1, F, hF => by
    show SG K n 0 (fun g => F (cons false g)) = _
    rw [SG_zero_deg n _ (fun f g h => hF _ _ (fun i => by cases i with | zero => rfl | succ i => exact h i))]
    exact hF _ _ (fun i => by cases i <;> rfl)

/-- **D_k = sum of det over mixed matrices with k rows from B.** -/
theorem D_mix : ∀ (n k : Nat) (A B : Nat → Nat → R),
    LibDetPoly.Dn K n A B K.zero k = SG K n k (fun f => det K n (mixF f A B))
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, _ => rfl
  | n + 1, 0, A, B => by
    show det K (n + 1) (LibDetPert.pl K A B K.zero) = _
    rw [SG_zero_deg K n.succ _ (fun f g h => det_ext K _ _ _ (fun i j _ _ => by show cond (f i) _ _ = cond (g i) _ _; rw [h i]))]
    apply det_ext; intro i j _ _
    show K.add (A i j) (K.mul K.zero (B i j)) = cond false _ _
    show _ = A i j; lib_ring
  | n + 1, k + 1, A, B => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
      (K.add (K.mul (B 0 j) (LibDetPoly.Dn K n (minor A j) (minor B j) K.zero k)) (K.mul (A 0 j) (LibDetPoly.Dn K n (minor A j) (minor B j) K.zero (k + 1))))) (rng (n + 1))
      = K.add (SG K n (k + 1) (fun g => det K (n + 1) (mixF (cons false g) A B))) (SG K n k (fun g => det K (n + 1) (mixF (cons true g) A B)))
    have expand : ∀ (b : Bool) (g : Nat → Bool), det K (n + 1) (mixF (cons b g) A B)
        = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (cond b (B 0 j) (A 0 j))) (det K n (mixF g (minor A j) (minor B j)))) (rng (n + 1)) := by
      intro b g; rfl
    rw [SG_congr K n (k + 1) _ _ (expand false), SG_congr K n k _ _ (expand true), SG_sum, SG_sum]
    refine Eq.trans ?_ (LibSum.sum_add (toSemi K) _ _ _)
    apply sum_ext (toSemi K); intro j
    show _ = K.add (SG K n (k + 1) (fun g => K.mul (K.mul (sg K j) (A 0 j)) (det K n (mixF g (minor A j) (minor B j)))))
      (SG K n k (fun g => K.mul (K.mul (sg K j) (B 0 j)) (det K n (mixF g (minor A j) (minor B j)))))
    rw [SG_mul, SG_mul, D_mix n k (minor A j) (minor B j), D_mix n (k + 1) (minor A j) (minor B j)]
    generalize SG K n k (fun f => det K n (mixF f (minor A j) (minor B j))) = x
    generalize SG K n (k + 1) (fun f => det K n (mixF f (minor A j) (minor B j))) = y
    generalize sg K j = s; generalize A 0 j = a; generalize B 0 j = b; lib_ring

end LibDegSubsets

#print axioms LibDegSubsets.SG_sum
#print axioms LibDegSubsets.D_mix

#print axioms LibDegSubsets.SG_add
#print axioms LibDegSubsets.SG_mul
#print axioms LibDegSubsets.SG_zero
#print axioms LibDegSubsets.SG_congr
#print axioms LibDegSubsets.SG_zero_deg
