/-
  lib/acc/AccDepSize.lean — T46 shared library (P vs NP cell 5' round 1733, route (c1), support size).
  If every gate reads at most f inputs of the layer below (fanOK), the dependency support of an output of a
  D-layer circuit (LibAccDepSup.depB) has at most f^D inputs below the bound N (dep_size). Feeding these supports to
  LibAccSmallLayer.small_layer bounds the free inputs left by the greedy set in terms of f^D.
    bI_or, bI_and, bI_and_mul, orN_le, fanOK, sm_mul, sm_cmul, sm_mono, mrc, dep_size
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepSup
import lib.acc.AccPrune

namespace LibAccDepSize
set_option autoImplicit false
open LibAccW5Reach (orN)
open LibAccPrune (sm bI sm_le sm_leB sm_swap sm_add sm_zero)
open LibAccDepSup (depB)

theorem bI_or (a b : Bool) : bI (a || b) ≤ bI a + bI b := by
  cases a with
  | false => cases b with
    | false => exact Nat.le_refl 0
    | true => exact Nat.le_refl 1
  | true => cases b with
    | false => exact Nat.le_refl 1
    | true => exact Nat.le_succ 1

theorem bI_and (a b : Bool) : bI (a && b) ≤ bI a := by
  cases a with
  | false => exact Nat.le_refl 0
  | true => cases b with
    | false => exact Nat.zero_le 1
    | true => exact Nat.le_refl 1

theorem bI_and_mul (a b : Bool) : bI (a && b) = bI a * bI b := by
  cases a <;> cases b <;> rfl

theorem orN_le (g : Nat → Bool) : ∀ G, bI (orN g G) ≤ sm (fun j => bI (g j)) G
  | 0 => Nat.le_refl 0
  | G + 1 => Nat.le_trans (bI_or _ _) (Nat.add_le_add_right (orN_le g G) _)

/-- every gate of every layer reads at most f inputs below N. -/
def fanOK (N f : Nat) : List LibAccDepGen.Lay → Prop
  | [] => True
  | (_, w, _) :: L => (∀ j, sm (fun t => bI (!(Nat.beq (w j t) 0))) N ≤ f) ∧ fanOK N f L

theorem sm_mul (c : Nat) (g : Nat → Nat) : ∀ n, sm (fun j => g j * c) n = sm g n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show sm (fun j => g j * c) n + g n * c = (sm g n + g n) * c
    rw [sm_mul c g n, Nat.mul_comm (sm g n + g n) c, Nat.left_distrib, Nat.mul_comm c (sm g n), Nat.mul_comm c (g n)]

theorem sm_cmul (c : Nat) (g : Nat → Nat) : ∀ n, sm (fun j => c * g j) n = c * sm g n
  | 0 => (Nat.mul_zero c).symm
  | n + 1 => by
    show sm (fun j => c * g j) n + c * g n = c * (sm g n + g n)
    rw [sm_cmul c g n, Nat.left_distrib]

theorem sm_mono (g : Nat → Nat) (a : Nat) : ∀ b, a ≤ b → sm g a ≤ sm g b
  | 0, h => by
    have e : a = 0 := Nat.le_antisymm h (Nat.zero_le a)
    rw [e]; exact Nat.le_refl _
  | b + 1, h => by
    cases Nat.lt_or_ge a (b + 1) with
    | inl hl => exact Nat.le_trans (sm_mono g a b (Nat.le_of_lt_succ hl)) (Nat.le_add_right _ _)
    | inr hg =>
      have e : a = b + 1 := Nat.le_antisymm h hg
      rw [e]; exact Nat.le_refl _

theorem mrc (a c : Nat) : ∀ b, a * b * c = a * c * b
  | 0 => by rw [Nat.mul_zero, Nat.zero_mul, Nat.mul_zero]
  | b + 1 => by
    rw [Nat.mul_succ, Nat.mul_comm (a * b + a) c, Nat.left_distrib, Nat.mul_comm c (a * b), Nat.mul_comm c a, mrc a c b,
      Nat.mul_succ]

theorem sm_mul_le (g : Nat → Nat) (a b : Nat → Nat) (hb : ∀ j, a j ≤ b j) : ∀ n,
    sm (fun j => g j * a j) n ≤ sm (fun j => g j * b j) n :=
  sm_le _ _ (fun j => Nat.mul_le_mul_left _ (hb j))

/-- **dep_size**: the support of an output of a D-layer circuit with fan-in at most f has at most f^D inputs
    (counted below N, gate indices below G <= N). -/
theorem dep_size (G N f : Nat) (hGN : G ≤ N) : ∀ (L : List LibAccDepGen.Lay) (i : Nat), fanOK N f L →
    sm (fun t => bI (depB G L i t)) N ≤ f ^ L.length * sm (fun t => bI (Nat.beq i t)) N
  | [], i, _ => by
    show sm (fun t => bI (Nat.beq i t)) N ≤ 1 * sm (fun t => bI (Nat.beq i t)) N
    rw [Nat.one_mul]; exact Nat.le_refl _
  | (R, w, h) :: L, i, hf => by
    -- pointwise: [t in support] <= sum_j [j in support of L] * [w j t != 0]
    have pt : ∀ t, bI (depB G ((R, w, h) :: L) i t) ≤
        sm (fun j => bI (depB G L i j) * bI (!(Nat.beq (w j t) 0))) G := fun t => by
      show bI (orN (fun j => depB G L i j && !(Nat.beq (w j t) 0)) G && Nat.blt t R) ≤ _
      exact Nat.le_trans (bI_and _ _) (Nat.le_trans (orN_le _ G)
        (sm_le _ _ (fun j => Nat.le_of_eq (bI_and_mul _ _)) G))
    have s1 := sm_le _ _ pt N
    rw [sm_swap (fun j t => bI (depB G L i j) * bI (!(Nat.beq (w j t) 0))) G N] at s1
    have s2 : sm (fun j => sm (fun t => bI (depB G L i j) * bI (!(Nat.beq (w j t) 0))) N) G ≤
        sm (fun j => bI (depB G L i j) * f) G :=
      sm_le _ _ (fun j => by
        rw [sm_cmul (bI (depB G L i j)) (fun t => bI (!(Nat.beq (w j t) 0))) N]
        exact Nat.mul_le_mul_left _ (hf.1 j)) G
    have s3 : sm (fun j => bI (depB G L i j) * f) G ≤ sm (fun j => bI (depB G L i j)) N * f := by
      rw [sm_mul f (fun j => bI (depB G L i j)) G]
      exact Nat.mul_le_mul_right f (sm_mono (fun j => bI (depB G L i j)) G N hGN)
    have ih := dep_size G N f hGN L i hf.2
    refine Nat.le_trans s1 (Nat.le_trans s2 (Nat.le_trans s3 ?_))
    show sm (fun j => bI (depB G L i j)) N * f ≤ f ^ (L.length + 1) * sm (fun t => bI (Nat.beq i t)) N
    rw [Nat.pow_succ, mrc (f ^ L.length) (sm (fun t => bI (Nat.beq i t)) N) f]
    exact Nat.mul_le_mul_right f ih

end LibAccDepSize

#print axioms LibAccDepSize.bI_or
#print axioms LibAccDepSize.bI_and
#print axioms LibAccDepSize.bI_and_mul
#print axioms LibAccDepSize.orN_le
#print axioms LibAccDepSize.sm_mul
#print axioms LibAccDepSize.sm_cmul
#print axioms LibAccDepSize.sm_mono
#print axioms LibAccDepSize.mrc
#print axioms LibAccDepSize.sm_mul_le
#print axioms LibAccDepSize.dep_size
