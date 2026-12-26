/-
  lib/acc/AccCoefSystem.lean — T46 shared library, P vs NP cell 5' (round 556). The coefficient system of an
  XOR-of-MOD_3 circuit (0/1 weights) computing the second count bit b2: for every set L of distinct inputs and every
  input x, the XOR over the gates containing L of the |L|-th coefficient of the gate (its table shifted by the count
  outside L) equals the |L|-fold subset XOR of b2 (coef_gen). For pairs the right side is always true (coef_pair: the
  degree-2 part of b2 is the full graph), for single inputs at the zero input it is false (coef_one).
    coef_gen, coef_pair, coef_one
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod3GatesAny
namespace LibAccCoefSystem
set_option autoImplicit false
open LibAccDelta3 (T3 it dl)
open LibAccSubXor (ev cntB sub sub_ev sub_congr' bself bne)
open LibAccSubXor2 (rotN ev_shift)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS cntS_all xsF_congr)
open LibAccFacetList (memB nd allL allL_t allL_f Pm cntL subXL subXL_congr subXL_cnt subXL_xs subXL_zero cnt_split cntS_off ign_cnt beqT)
open LibAccOneFacet (cnt0)

/-- **Coefficient system.** -/
theorem coef_gen (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (L : List Nat)
    (hnd : nd L = true) (hlt : ∀ j, memB L j = true → j < n)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (x : Nat → Bool) :
    xsF (fun g _ => cond (allL (S g) L) (it L.length (rotN (cntS (Pm L (S g)) x n) (t g))).a false) r x
      = sub L.length (fun w => b2f (cntS (Pm L (fun _ => true)) x n + w)) := by
  have Lq : subXL L (xsF (fun g y => ev (t g) (cntS (S g) y n)) r) x = subXL L (fun y => b2f (cntB y n)) x :=
    subXL_congr L _ _ x (fun y _ => hC y)
  rw [subXL_xs] at Lq
  have R : subXL L (fun y => b2f (cntB y n)) x = sub L.length (fun w => b2f (cntS (Pm L (fun _ => true)) x n + w)) := by
    have split : ∀ y : Nat → Bool, cntB y n = cntS (Pm L (fun _ => true)) y n + cntL L y := fun y => by
      rw [← cntS_all (fun _ => true) y n (fun _ _ => rfl)]
      exact cnt_split y n L (fun _ => true) hnd (fun j hj => ⟨rfl, hlt j hj⟩)
    refine Eq.trans (subXL_congr L _ (fun y => b2f (cntS (Pm L (fun _ => true)) y n + cntL L y)) x
      (fun y _ => by rw [split y])) ?_
    exact subXL_cnt b2f L _ x hnd (fun y y' h => cntS_off _ L y y' h n)
  rw [R] at Lq
  refine Eq.trans (xsF_congr _ _ x r (fun g _ => ?_)) Lq
  cases a : allL (S g) L
  · obtain ⟨i, hi, hp⟩ := allL_f (S g) L a
    exact (subXL_zero _ i (fun y y' h => by rw [ign_cnt (S g) i hp y y' h n]) L hi x).symm
  · have hall := allL_t (S g) L a
    show (it L.length (rotN (cntS (Pm L (S g)) x n) (t g))).a = _
    rw [← sub_ev]
    refine Eq.symm (Eq.trans (subXL_congr L _ (fun y => ev (t g) (cntS (Pm L (S g)) y n + cntL L y)) x
      (fun y _ => by rw [cnt_split y n L (S g) hnd (fun j hj => ⟨hall j hj, hlt j hj⟩)])) ?_)
    rw [subXL_cnt (ev (t g)) L _ x hnd (fun y y' h => cntS_off _ L y y' h n)]
    exact sub_congr' _ _ _ (fun w => ev_shift _ (t g) w)

/-- **Pairs: the second coefficients of the gates containing i and j XOR to true, at every input.** -/
theorem coef_pair (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) (x : Nat → Bool) :
    xsF (fun g _ => cond (allL (S g) [i, j]) (it 2 (rotN (cntS (Pm [i, j] (S g)) x n) (t g))).a false) r x = true := by
  have hnd : nd [i, j] = true := by
    show (!(Nat.beq i j || false) && (!false && true)) = true
    rw [bne i j hij]; rfl
  have memL : ∀ m, memB [i, j] m = true → m < n := by
    intro m hm
    have hm' : (Nat.beq m i || (Nat.beq m j || false)) = true := hm
    cases a : Nat.beq m i
    · rw [a, Bool.false_or, Bool.or_false] at hm'; rw [beqT m j hm']; exact hj
    · rw [beqT m i a]; exact hi
  exact Eq.trans (coef_gen n r S t [i, j] hnd memL hC x) (LibAccPairCover3.sub2_b2 _)

/-- **Single inputs at the zero input: the first coefficients of the gates containing i XOR to false.** -/
theorem coef_one (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (i : Nat) (hi : i < n) :
    xsF (fun g _ => cond (allL (S g) [i]) (dl (t g)).a false) r (fun _ => false) = false := by
  have hnd : nd [i] = true := rfl
  have memL : ∀ m, memB [i] m = true → m < n := by
    intro m hm
    have hm' : (Nat.beq m i || false) = true := hm
    rw [Bool.or_false] at hm'
    rw [beqT m i hm']; exact hi
  have q := coef_gen n r S t [i] hnd memL hC (fun _ => false)
  rw [cnt0] at q
  refine Eq.trans (xsF_congr _ _ _ r (fun g _ => ?_)) q
  show cond (allL (S g) [i]) (dl (t g)).a false = cond (allL (S g) [i]) (it 1 (rotN (cntS (Pm [i] (S g)) (fun _ => false) n) (t g))).a false
  rw [cnt0]; rfl

end LibAccCoefSystem

#print axioms LibAccCoefSystem.coef_gen
#print axioms LibAccCoefSystem.coef_pair
#print axioms LibAccCoefSystem.coef_one
