/-
  lib/GridSym.lean — T46 shared library (G1374k piece): grid sums Σ_(i ≤ M) Σ_(j ≤ M') c(i,j) F_i G_j and their reflection symmetries.

    gs                 the grid sum
    gs_refl_left       F_(M−i) = F_i  ⇒  gs c = gs (c ∘ (i ↦ M−i))
    gs_refl_right      G_(M'−j) = G_j ⇒  gs c = gs (c ∘ (j ↦ M'−j))
    gs_swap            square grid, F = G: gs c = gs (c transposed)
    gs_add, gs_zero    linearity; a pointwise zero coefficient gives 0
    gs_sym4_zero       F, G reflection symmetric and c + c∘ri + c∘rj + c∘ri∘rj = 0 pointwise ⇒ 4 · gs c = 0
  (Used to prove sum identities over symmetric pair arrays without dividing.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MacMahon

namespace LibGridSym
open DetChain LibRing LibSum LibSemi

variable {R : Type} (K : CRing R)

def gs (c : Nat → Nat → R) (F G : Nat → R) (M M' : Nat) : R :=
  sum (toSemi K) (fun i => sum (toSemi K) (fun j => K.mul (c i j) (K.mul (F i) (G j))) (rng (M' + 1))) (rng (M + 1))

theorem gs_refl_left (c : Nat → Nat → R) (F G : Nat → R) (M M' : Nat) (hF : ∀ i, i ≤ M → F (M - i) = F i) :
    gs K c F G M M' = gs K (fun i j => c (M - i) j) F G M M' := by
  unfold gs
  rw [LibMacMahon.sum_rev K _ M]
  apply sum_ext_mem (toSemi K) _ _ (rng (M + 1)) (fun i hi => ?_)
  apply sum_ext_mem (toSemi K) _ _ (rng (M' + 1)) (fun j _ => ?_)
  show K.mul (c (M - i) j) (K.mul (F (M - i)) (G j)) = K.mul (c (M - i) j) (K.mul (F i) (G j))
  rw [hF i (Nat.le_of_lt_succ (LibBinom.mem_rng hi))]

theorem gs_refl_right (c : Nat → Nat → R) (F G : Nat → R) (M M' : Nat) (hG : ∀ j, j ≤ M' → G (M' - j) = G j) :
    gs K c F G M M' = gs K (fun i j => c i (M' - j)) F G M M' := by
  unfold gs
  apply sum_ext_mem (toSemi K) _ _ (rng (M + 1)) (fun i _ => ?_)
  rw [LibMacMahon.sum_rev K _ M']
  apply sum_ext_mem (toSemi K) _ _ (rng (M' + 1)) (fun j hj => ?_)
  show K.mul (c i (M' - j)) (K.mul (F i) (G (M' - j))) = K.mul (c i (M' - j)) (K.mul (F i) (G j))
  rw [hG j (Nat.le_of_lt_succ (LibBinom.mem_rng hj))]

theorem gs_swap (c : Nat → Nat → R) (F : Nat → R) (M : Nat) :
    gs K c F F M M = gs K (fun i j => c j i) F F M M := by
  unfold gs
  rw [sum_swap (toSemi K)]
  apply sum_ext_mem (toSemi K) _ _ (rng (M + 1)) (fun i _ => ?_)
  apply sum_ext_mem (toSemi K) _ _ (rng (M + 1)) (fun j _ => ?_)
  show K.mul (c j i) (K.mul (F j) (F i)) = K.mul (c j i) (K.mul (F i) (F j))
  rw [K.mul_comm (F j) (F i)]

theorem gs_add (c d : Nat → Nat → R) (F G : Nat → R) (M M' : Nat) :
    gs K (fun i j => K.add (c i j) (d i j)) F G M M' = K.add (gs K c F G M M') (gs K d F G M M') := by
  unfold gs
  refine Eq.trans (sum_ext_mem (toSemi K) _ (fun i => K.add (sum (toSemi K) (fun j => K.mul (c i j) (K.mul (F i) (G j))) (rng (M' + 1)))
      (sum (toSemi K) (fun j => K.mul (d i j) (K.mul (F i) (G j))) (rng (M' + 1)))) _ (fun i _ => ?_)) (sum_add (toSemi K) _ _ _)
  refine Eq.trans (sum_ext_mem (toSemi K) _ (fun j => K.add (K.mul (c i j) (K.mul (F i) (G j))) (K.mul (d i j) (K.mul (F i) (G j)))) _
    (fun j _ => ?_)) (sum_add (toSemi K) _ _ _)
  show K.mul (K.add (c i j) (d i j)) _ = K.add _ _
  lib_ring

theorem gs_zero (c : Nat → Nat → R) (F G : Nat → R) (M M' : Nat) (h : ∀ i j, i ≤ M → j ≤ M' → c i j = K.zero) :
    gs K c F G M M' = K.zero := by
  unfold gs
  refine Eq.trans (sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng (M + 1)) (fun i hi => ?_)) (sum_zero (toSemi K) _)
  refine Eq.trans (sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng (M' + 1)) (fun j hj => ?_)) (sum_zero (toSemi K) _)
  show K.mul (c i j) _ = K.zero
  rw [h i j (Nat.le_of_lt_succ (LibBinom.mem_rng hi)) (Nat.le_of_lt_succ (LibBinom.mem_rng hj))]
  lib_ring

/-- Symmetrized coefficient zero ⇒ 4 · grid sum = 0 (no division). -/
theorem gs_sym4_zero (c : Nat → Nat → R) (F G : Nat → R) (M M' : Nat)
    (hF : ∀ i, i ≤ M → F (M - i) = F i) (hG : ∀ j, j ≤ M' → G (M' - j) = G j)
    (h : ∀ i j, i ≤ M → j ≤ M' → K.add (K.add (c i j) (c (M - i) j)) (K.add (c i (M' - j)) (c (M - i) (M' - j))) = K.zero) :
    K.mul (castN K 4) (gs K c F G M M') = K.zero := by
  have e1 := gs_refl_left K c F G M M' hF
  have e2 := gs_refl_right K c F G M M' hG
  have e3 := gs_refl_right K (fun i j => c (M - i) j) F G M M' hG
  have z := gs_zero K _ F G M M' h
  rw [gs_add, gs_add, gs_add] at z
  rw [← e1, ← e2, ← e3, ← e1] at z
  rw [show castN K 4 = K.add (K.add K.one K.one) (K.add K.one K.one) by lib_ring]
  rw [← z]; lib_ring

end LibGridSym

#print axioms LibGridSym.gs_refl_left
#print axioms LibGridSym.gs_refl_right
#print axioms LibGridSym.gs_swap
#print axioms LibGridSym.gs_add
#print axioms LibGridSym.gs_zero
#print axioms LibGridSym.gs_sym4_zero
