/-
  lib/acc/AccDegCancel.lean — T46 shared library, P vs NP cell 5' (round 734). **Higher-degree terms of a MOD_2-top
  count-gate circuit for the second count bit cancel.** For an XOR of gates y -> F g (|y and S_g|) (any gate functions,
  so any MOD_m gates) that computes the second count bit on n inputs, and any list L of k + 3 distinct inputs:
  the xor, over the gates g whose set contains all of L, of the degree-(k+3) coefficient sub (k+3) (F g) is false
  (deg_cancel). So every degree-d coefficient (d >= 3) that a gate leaves on a d-set T must be cancelled by other gates
  containing T: with AccMobSym.gate_pair_high, a gate covering its pairs with fan-in >= 6 forces other gates through
  some 3..6-subsets of its set (wall W64''', 5' rounds 721, 723, 729). The per-gate value is gate_eval.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairCount2
namespace LibAccDegCancel
set_option autoImplicit false
open LibAccSubXor (sub cntB sub_congr')
open LibAccSubXorTop (xsF b2f sub_b2)
open LibAccFacetCount (cntS cntS_all)
open LibAccFacetList (memB nd subXL subXL_congr subXL_cnt subXL_xs subXL_zero cnt_split cntS_off ign_cnt Pm cntL)

/-- All elements of L satisfy P. -/
def allB (L : List Nat) (P : Nat → Bool) : Bool :=
  match L with
  | [] => true
  | i :: R => P i && allB R P

theorem allB_mem (P : Nat → Bool) : ∀ L : List Nat, allB L P = true → ∀ j, memB L j = true → P j = true
  | [], _, _, h => Bool.noConfusion h
  | i :: R, h, j, hj => by
    have h' : (P i && allB R P) = true := h
    have hj' : (Nat.beq j i || memB R j) = true := hj
    cases a : Nat.beq j i
    · rw [a, Bool.false_or] at hj'
      cases b : P i
      · rw [b] at h'; exact Bool.noConfusion h'
      · rw [b, Bool.true_and] at h'; exact allB_mem P R h' j hj'
    · rw [LibAccFacetList.beqT j i a]
      cases b : P i
      · rw [b] at h'; exact Bool.noConfusion h'
      · rfl

theorem allB_ex (P : Nat → Bool) : ∀ L : List Nat, allB L P = false → ∃ j, memB L j = true ∧ P j = false
  | [], h => Bool.noConfusion h
  | i :: R, h => by
    have h' : (P i && allB R P) = false := h
    cases b : P i
    · exact ⟨i, by show (Nat.beq i i || memB R i) = true; rw [LibMod.beq_self]; rfl, b⟩
    · rw [b, Bool.true_and] at h'
      obtain ⟨j, hj, pj⟩ := allB_ex P R h'
      exact ⟨j, by show (Nat.beq j i || memB R j) = true; rw [hj, Bool.or_true], pj⟩

theorem cntS_zero (P : Nat → Bool) : ∀ n, cntS P (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by
    show cntS P (fun _ => false) n + cond (P n && false) 1 0 = 0
    rw [cntS_zero P n, Bool.and_false]; rfl

/-- **The subset XOR of one gate over L.** -/
theorem gate_eval (n : Nat) (S F : Nat → Bool) (L : List Nat) (hnd : nd L = true)
    (hm : ∀ j, memB L j = true → j < n) :
    subXL L (fun y => F (cntS S y n)) (fun _ => false) = (allB L S && sub L.length F) := by
  cases e : allB L S
  · obtain ⟨j, hj, sj⟩ := allB_ex S L e
    exact subXL_zero _ j (fun y y' h => by rw [ign_cnt S j sj y y' h n]) L hj _
  · have split : ∀ y : Nat → Bool, cntS S y n = cntS (Pm L S) y n + cntL L y := fun y =>
      cnt_split y n L S hnd (fun j hj => ⟨allB_mem S L e j hj, hm j hj⟩)
    refine Eq.trans (subXL_congr L _ (fun y => F (cntS (Pm L S) y n + cntL L y)) _ (fun y _ => by rw [split y])) ?_
    rw [subXL_cnt F L (fun y => cntS (Pm L S) y n) _ hnd (fun y y' h => cntS_off S L y y' h n)]
    show sub L.length (fun w => F (cntS (Pm L S) (fun _ => false) n + w)) = (true && sub L.length F)
    rw [cntS_zero, Bool.true_and]
    exact sub_congr' _ _ _ (fun w => by rw [Nat.zero_add])

/-- xor over gates g < r of (L inside S_g and the degree-|L| coefficient of F g). -/
def coefX (L : List Nat) (S F : Nat → Nat → Bool) : Nat → Bool
  | 0 => false
  | g + 1 => xor (coefX L S F g) (allB L (S g) && sub L.length (F g))

theorem xs_coef (n : Nat) (L : List Nat) (S F : Nat → Nat → Bool) (hnd : nd L = true)
    (hm : ∀ j, memB L j = true → j < n) : ∀ r,
    xsF (fun g _ => subXL L (fun y => F g (cntS (S g) y n)) (fun _ => false)) r (fun _ => false) = coefX L S F r
  | 0 => rfl
  | r + 1 => by
    show xor (xsF _ r _) (subXL L (fun y => F r (cntS (S r) y n)) (fun _ => false)) = xor (coefX L S F r) _
    rw [xs_coef n L S F hnd hm r, gate_eval n (S r) (F r) L hnd hm]

/-- **Degree >= 3 coefficients cancel.** -/
theorem deg_cancel (n r k : Nat) (S F : Nat → Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => F g (cntS (S g) y n)) r y = b2f (cntB y n))
    (L : List Nat) (hnd : nd L = true) (hm : ∀ j, memB L j = true → j < n) (hl : L.length = k + 3) :
    coefX L S F r = false := by
  have Lq : subXL L (xsF (fun g y => F g (cntS (S g) y n)) r) (fun _ => false)
      = subXL L (fun y => b2f (cntB y n)) (fun _ => false) :=
    subXL_congr L _ _ _ (fun y _ => hC y)
  rw [subXL_xs, xs_coef n L S F hnd hm r] at Lq
  rw [Lq]
  have e1 : subXL L (fun y => b2f (cntB y n)) (fun _ => false)
      = subXL L (fun y => b2f (cntS (fun _ => true) y n)) (fun _ => false) :=
    subXL_congr L _ _ _ (fun y _ => by rw [cntS_all (fun _ => true) y n (fun _ _ => rfl)])
  have z : sub (k + 3) b2f = false :=
    Eq.trans (sub_congr' (k + 3) b2f (fun w => b2f (0 + w)) (fun w => by rw [Nat.zero_add])) (sub_b2 0 k)
  rw [e1, gate_eval n (fun _ => true) b2f L hnd hm, hl, z, Bool.and_false]

end LibAccDegCancel

#print axioms LibAccDegCancel.allB
#print axioms LibAccDegCancel.allB_mem
#print axioms LibAccDegCancel.allB_ex
#print axioms LibAccDegCancel.cntS_zero
#print axioms LibAccDegCancel.gate_eval
#print axioms LibAccDegCancel.coefX
#print axioms LibAccDegCancel.xs_coef
#print axioms LibAccDegCancel.deg_cancel
