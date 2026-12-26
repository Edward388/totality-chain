/-
  lib/acc/AccDomCancel.lean — T46 shared library, P vs NP cell 5' (round 746). **Coefficient cancellation and partners
  on a domain.** A circuit (XOR of count gates) computes the second count bit on a domain A if for every input y
  vanishing outside A its output is b2 of the number of ones of y in A (DomC). The arguments of AccDegCancel and
  AccDegPartner only evaluate the circuit at inputs supported on a list L, so for L inside A: higher-degree coefficients
  cancel (deg_cancelA), a nonzero one needs a partner gate (partnerA), and every pair inside A lies in a common gate
  with nonzero pair coefficient (pair_twoA). This is what survives restricting some inputs to 0 (peeling, 5' round 745).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWiresCube
namespace LibAccDomCancel
set_option autoImplicit false
open LibAccSubXor (sub cntB sub_congr')
open LibAccSubXorTop (xsF b2f sub_b2)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd subXL subXL_congr subXL_xs)
open LibAccDegCancel (allB allB_mem gate_eval coefX xs_coef)
open LibAccDegPartner (xorF_true other coefX_eq)

/-- The circuit computes the second count bit on the domain A. -/
def DomC (n r : Nat) (A : Nat → Bool) (S F : Nat → Nat → Bool) : Prop :=
  ∀ y : Nat → Bool, (∀ j, A j = false → y j = false) →
    xsF (fun g y => F g (cntS (S g) y n)) r y = b2f (cntS A y n)

theorem out_of (L : List Nat) (A : Nat → Bool) (h : allB L A = true) (j : Nat) (hj : A j = false) :
    memB L j = false := by
  cases e : memB L j
  · rfl
  · rw [allB_mem A L h j e] at hj; exact Bool.noConfusion hj

theorem coef_dom (n r : Nat) (A : Nat → Bool) (S F : Nat → Nat → Bool) (hC : DomC n r A S F)
    (L : List Nat) (hnd : nd L = true) (hm : ∀ j, memB L j = true → j < n) (hA : allB L A = true) :
    coefX L S F r = sub L.length b2f := by
  have Lq : subXL L (xsF (fun g y => F g (cntS (S g) y n)) r) (fun _ => false)
      = subXL L (fun y => b2f (cntS A y n)) (fun _ => false) :=
    subXL_congr L _ _ _ (fun y hy => hC y (fun j hj => hy j (out_of L A hA j hj)))
  rw [subXL_xs, xs_coef n L S F hnd hm r, gate_eval n A b2f L hnd hm, hA, Bool.true_and] at Lq
  exact Lq

/-- **Higher-degree coefficients cancel on a domain.** -/
theorem deg_cancelA (n r k : Nat) (A : Nat → Bool) (S F : Nat → Nat → Bool) (hC : DomC n r A S F)
    (L : List Nat) (hnd : nd L = true) (hm : ∀ j, memB L j = true → j < n) (hA : allB L A = true)
    (hl : L.length = k + 3) : coefX L S F r = false := by
  rw [coef_dom n r A S F hC L hnd hm hA, hl]
  exact Eq.trans (sub_congr' (k + 3) b2f (fun w => b2f (0 + w)) (fun w => by rw [Nat.zero_add])) (sub_b2 0 k)

/-- **Partner gates on a domain.** -/
theorem partnerA (n r k : Nat) (A : Nat → Bool) (S F : Nat → Nat → Bool) (hC : DomC n r A S F)
    (L : List Nat) (hnd : nd L = true) (hm : ∀ j, memB L j = true → j < n) (hA : allB L A = true)
    (hl : L.length = k + 3)
    (g0 : Nat) (hg0 : g0 < r) (hin : allB L (S g0) = true) (hco : sub (k + 3) (F g0) = true) :
    ∃ g, g < r ∧ g ≠ g0 ∧ allB L (S g) = true ∧ sub (k + 3) (F g) = true := by
  have z := deg_cancelA n r k A S F hC L hnd hm hA hl
  rw [coefX_eq] at z
  have h0 : (allB L (S g0) && sub L.length (F g0)) = true := by rw [hin, hl, hco]; rfl
  obtain ⟨g, hg, hne, cg⟩ := other _ r g0 hg0 h0 z
  refine ⟨g, hg, hne, ?_, ?_⟩
  · cases a : allB L (S g)
    · rw [a] at cg; exact Bool.noConfusion cg
    · rfl
  · cases a : sub (k + 3) (F g)
    · rw [hl, a, Bool.and_false] at cg; exact Bool.noConfusion cg
    · rfl

/-- **Pairs inside the domain lie in a gate with nonzero pair coefficient.** -/
theorem pair_twoA (n r : Nat) (A : Nat → Bool) (S F : Nat → Nat → Bool) (hC : DomC n r A S F)
    (i j : Nat) (hi : i < n) (hj : j < n) (ai : A i = true) (aj : A j = true) (hij : i ≠ j) :
    ∃ g, g < r ∧ S g i = true ∧ S g j = true ∧ sub 2 (F g) = true := by
  let L : List Nat := [i, j]
  have hnd : nd L = true := by
    show (!(Nat.beq i j || false) && (!false && true)) = true
    rw [LibAccSubXor.bne i j hij]; rfl
  have hm : ∀ m, memB L m = true → m < n := by
    intro m hm
    have hm' : (Nat.beq m i || (Nat.beq m j || false)) = true := hm
    cases a : Nat.beq m i
    · rw [a, Bool.false_or, Bool.or_false] at hm'; rw [LibAccFacetList.beqT m j hm']; exact hj
    · rw [LibAccFacetList.beqT m i a]; exact hi
  have hA : allB L A = true := by
    show (A i && (A j && true)) = true
    rw [ai, aj]; rfl
  have t : coefX L S F r = true := by rw [coef_dom n r A S F hC L hnd hm hA]; rfl
  rw [coefX_eq] at t
  obtain ⟨g, hg, cg⟩ := xorF_true _ r t
  have cg' : (allB L (S g) && sub 2 (F g)) = true := cg
  cases a : allB L (S g)
  · rw [a] at cg'; exact Bool.noConfusion cg'
  · rw [a, Bool.true_and] at cg'
    refine ⟨g, hg, allB_mem (S g) L a i ?_, allB_mem (S g) L a j ?_, cg'⟩
    · show (Nat.beq i i || _) = true; rw [LibMod.beq_self]; rfl
    · show (Nat.beq j i || (Nat.beq j j || false)) = true; rw [LibMod.beq_self, Bool.true_or, Bool.or_true]

end LibAccDomCancel

#print axioms LibAccDomCancel.DomC
#print axioms LibAccDomCancel.out_of
#print axioms LibAccDomCancel.coef_dom
#print axioms LibAccDomCancel.deg_cancelA
#print axioms LibAccDomCancel.partnerA
#print axioms LibAccDomCancel.pair_twoA
