/-
  lib/Dobrushin.lean — T46 shared library: the Dobrushin contraction for coupled sites, with a rate that does not depend on
  the number of sites (lib/DobProd).  All weights are natural numbers.
    In one step every site i of a state s of L sites is renewed independently with the weight p s i, of total W; the
    weight at i may depend on the whole state s.  C j i bounds the change of p s i when s changes at the site j.
    Pf           one step acting on functions of states
    osc_step     the oscillation of Pf f at j is at most W^(L-1) Σ_i C j i d_i
    tot_step     if Σ_(j < L) C j i ≤ a for every i then W (total oscillation of Pf f) ≤ a W^L (total oscillation of f)
    tot_it       W^n (total oscillation after n steps) ≤ (a W^L)^n (total oscillation of f)
    dobrushin    W^n (Pf)^n f (s) ≤ W^n (Pf)^n f (s') + (a W^L)^n Σ_j d_j
                 one step has total weight W^L, so the relative rate is a / W for every L: a gap when a < W
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobProd

namespace LibDobrushin
open LibSum LibSemi LibKernelMix LibDobProd

/-! ## Finite sums from the front -/

theorem sg_add (f g : Nat → Nat) : ∀ L, sg (fun i => f i + g i) L = sg f L + sg g L
  | 0 => rfl
  | L + 1 => by
    show f 0 + g 0 + sg (fun i => f (i + 1) + g (i + 1)) L = f 0 + sg (fun i => f (i + 1)) L + (g 0 + sg (fun i => g (i + 1)) L)
    rw [sg_add (fun i => f (i + 1)) (fun i => g (i + 1)) L]
    generalize sg (fun i => f (i + 1)) L = a; generalize sg (fun i => g (i + 1)) L = b; lib_nat

theorem sg_mul (c : Nat) (f : Nat → Nat) : ∀ L, sg (fun i => c * f i) L = c * sg f L
  | 0 => rfl
  | L + 1 => by
    show c * f 0 + sg (fun i => c * f (i + 1)) L = c * (f 0 + sg (fun i => f (i + 1)) L)
    rw [sg_mul c (fun i => f (i + 1)) L, Nat.left_distrib]

theorem sg_le (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) : ∀ L, sg f L ≤ sg g L
  | 0 => Nat.le_refl _
  | L + 1 => Nat.add_le_add (h 0) (sg_le (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i => h (i + 1)) L)

theorem sg_ext (f g : Nat → Nat) (h : ∀ i, f i = g i) : ∀ L, sg f L = sg g L
  | 0 => rfl
  | L + 1 => by show f 0 + _ = g 0 + _; rw [h 0, sg_ext (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i => h (i + 1)) L]

theorem sg_zero : ∀ L, sg (fun _ => 0) L = 0
  | 0 => rfl
  | L + 1 => by show 0 + sg (fun _ => 0) L = 0; rw [sg_zero L]

theorem sg_swap (F : Nat → Nat → Nat) (L : Nat) : ∀ M, sg (fun j => sg (fun i => F j i) L) M = sg (fun i => sg (fun j => F j i) M) L
  | 0 => (sg_zero L).symm
  | M + 1 => by
    show sg (fun i => F 0 i) L + sg (fun j => sg (fun i => F (j + 1) i) L) M = _
    rw [sg_swap (fun j i => F (j + 1) i) L M, ← sg_add]; rfl

section Step
variable {X : Type} (l : List X) (p : List X → Nat → X → Nat) (L W : Nat)

/-- One step. -/
def Pf (f : List X → Nat) (s : List X) : Nat := Ex l (p s) L f

def Pn (f : List X → Nat) : Nat → List X → Nat
  | 0 => f
  | n + 1 => Pf l p L (Pn f n)

variable (C : Nat → Nat → Nat) (hW : ∀ s i, sum natS (p s i) l = W)
  (hC : ∀ j s s', Df j s s' → ∀ i, TV l (p s i) (p s' i) (C j i))

include hW hC in
/-- **Oscillation after one step.** -/
theorem osc_step (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (j : Nat) (s s' : List X) (h : Df j s s') :
    Pf l p L f s ≤ Pf l p L f s' + bB W (C j) d L :=
  compare l W L (p s) (p s') (C j) d (hW s) (hW s') (hC j s s' h) f hf

/-- The oscillations after n steps. -/
def dn (d : Nat → Nat) : Nat → Nat → Nat
  | 0 => d
  | n + 1 => fun j => bB W (C j) (dn d n) L

include hW hC in
theorem osc_it (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) :
    ∀ n j s s', Df j s s' → Pn l p L f n s ≤ Pn l p L f n s' + dn L W C d n j
  | 0 => hf
  | n + 1 => fun j s s' h => osc_step l p L W C hW hC (Pn l p L f n) (dn L W C d n) (osc_it f d hf n) j s s' h

variable (a : Nat) (ha : ∀ i, sg (fun j => C j i) L ≤ a)

include ha in
/-- **Total oscillation after one step.** -/
theorem tot_step (d : Nat → Nat) : W * sg (fun j => bB W (C j) d L) L ≤ a * W ^ L * sg d L := by
  rw [← sg_mul, sg_ext _ (fun j => W ^ L * sg (fun i => C j i * d i) L) (fun j => bB_val W L (C j) d) L, sg_mul, sg_swap (fun j i => C j i * d i) L L]
  have e : ∀ i, sg (fun j => C j i * d i) L ≤ a * d i := fun i =>
    Nat.le_trans (Nat.le_of_eq ((sg_ext _ (fun j => d i * C j i) (fun j => by lib_nat) L).trans (sg_mul (d i) (fun j => C j i) L)))
      (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (d i)) (ha i)) (Nat.le_of_eq (by lib_nat)))
  refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (W ^ L)) (sg_le _ _ e L)) (Nat.le_of_eq ?_)
  rw [sg_mul]; generalize sg d L = x; generalize W ^ L = y; lib_nat

include ha in
/-- **Total oscillation after n steps.** -/
theorem tot_it (d : Nat → Nat) : ∀ n, W ^ n * sg (dn L W C d n) L ≤ (a * W ^ L) ^ n * sg d L
  | 0 => Nat.le_refl _
  | n + 1 => by
    show W ^ n * W * sg (fun j => bB W (C j) (dn L W C d n) L) L ≤ (a * W ^ L) ^ n * (a * W ^ L) * sg d L
    have s := Nat.mul_le_mul (Nat.le_refl (W ^ n)) (tot_step L W C a ha (dn L W C d n))
    have t := Nat.mul_le_mul (Nat.le_refl (a * W ^ L)) (tot_it d n)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans s (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_of_eq ?_))))
    · generalize sg (fun j => bB W (C j) (dn L W C d n) L) L = x; generalize W ^ n = y; lib_nat
    · generalize sg (dn L W C d n) L = x; generalize W ^ n = y; generalize a * W ^ L = z; lib_nat
    · generalize sg d L = x; generalize (a * W ^ L) ^ n = y; generalize a * W ^ L = z; lib_nat

include hW hC ha in
/-- **Dobrushin contraction: loss of memory at the rate a / W, for every number of sites.** -/
theorem dobrushin (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (n : Nat) (s s' : List X)
    (h1 : s.length = L) (h2 : s'.length = L) : W ^ n * Pn l p L f n s ≤ W ^ n * Pn l p L f n s' + (a * W ^ L) ^ n * sg d L := by
  have t := tele s s' (Pn l p L f n) (dn L W C d n) (h1.trans h2.symm) (osc_it l p L W C hW hC f d hf n)
  rw [h1] at t
  refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (W ^ n)) t) (Nat.le_trans (Nat.le_of_eq (Nat.left_distrib _ _ _)) ?_)
  exact Nat.add_le_add (Nat.le_refl _) (tot_it L W C a ha d n)

end Step

end LibDobrushin

#print axioms LibDobrushin.sg_add
#print axioms LibDobrushin.sg_mul
#print axioms LibDobrushin.sg_le
#print axioms LibDobrushin.sg_ext
#print axioms LibDobrushin.sg_zero
#print axioms LibDobrushin.sg_swap
#print axioms LibDobrushin.osc_step
#print axioms LibDobrushin.osc_it
#print axioms LibDobrushin.tot_step
#print axioms LibDobrushin.tot_it
#print axioms LibDobrushin.dobrushin
