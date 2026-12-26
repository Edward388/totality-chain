/-
  lib/acc/AccAffPair.lean — T46 shared library, P vs NP cell 5' (round 741). **Affine gates are invisible above degree 1;
  pairs are covered by gates with a nonzero pair coefficient; the element list of a set.** (1) For the four affine
  MOD_6 gate functions (codes 0, 21, 42, 63: constant or parity) Fm m (w + 2) = Fm m w, so every coefficient of degree
  >= 2 vanishes (aff_high). (2) In an XOR of count gates computing the second count bit, every two inputs lie in a
  common gate whose degree-2 coefficient is nonzero (pair_two). (3) elems P n lists {j < n : P j} without duplicates,
  with length |P| (elems_nd, elems_mem, elems_all, elems_len).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTopPartners
namespace LibAccAffPair
set_option autoImplicit false
open LibAccSubXor (sub cntB sub_congr')
open LibAccSubXorTop (xsF b2f sub_false)
open LibAccFacetCount (cntS cntS_all)
open LibAccFacetList (memB nd subXL subXL_congr subXL_xs)
open LibAccMod3Gates (sz)
open LibAccDegCancel (allB allB_mem gate_eval coefX xs_coef)
open LibAccDegPartner (xorF xorF_true coefX_eq)
open LibAccSubPeriod (Fm Fm_per affine sub_add2 D2)

theorem per2_21 : ∀ w, Fm 21 (w + 2) = Fm 21 w
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | w + 6 => by
    rw [show w + 6 + 2 = w + 2 + 6 from rfl, Fm_per, Fm_per]; exact per2_21 w

theorem per2_42 : ∀ w, Fm 42 (w + 2) = Fm 42 w
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | w + 6 => by
    rw [show w + 6 + 2 = w + 2 + 6 from rfl, Fm_per, Fm_per]; exact per2_42 w

theorem per2_0 : ∀ w, Fm 0 (w + 2) = Fm 0 w
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | w + 6 => by
    rw [show w + 6 + 2 = w + 2 + 6 from rfl, Fm_per, Fm_per]; exact per2_0 w

theorem per2_63 : ∀ w, Fm 63 (w + 2) = Fm 63 w
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | w + 6 => by
    rw [show w + 6 + 2 = w + 2 + 6 from rfl, Fm_per, Fm_per]; exact per2_63 w

theorem per2 (m : Nat) (ha : affine m = true) : ∀ w, Fm m (w + 2) = Fm m w := by
  have ha' : (Nat.beq m 0 || Nat.beq m 21 || Nat.beq m 42 || Nat.beq m 63) = true := ha
  cases a : Nat.beq m 0
  · cases b : Nat.beq m 21
    · cases c : Nat.beq m 42
      · cases d : Nat.beq m 63
        · rw [a, b, c, d] at ha'; exact Bool.noConfusion ha'
        · rw [LibMod.beq_true d]; exact per2_63
      · rw [LibMod.beq_true c]; exact per2_42
    · rw [LibMod.beq_true b]; exact per2_21
  · rw [LibMod.beq_true a]; exact per2_0

/-- **Affine gates have no coefficient of degree >= 2.** -/
theorem aff_high (m : Nat) (ha : affine m = true) (k : Nat) : sub (k + 2) (Fm m) = false := by
  rw [sub_add2]
  refine Eq.trans (sub_congr' k _ (fun _ => false) (fun w => ?_)) (sub_false k)
  show xor (Fm m w) (Fm m (w + 2)) = false
  rw [per2 m ha w]; cases Fm m w <;> rfl

theorem sub2_b2 : sub 2 b2f = true := rfl

/-- **Every pair lies in a gate with a nonzero pair coefficient.** -/
theorem pair_two (n r : Nat) (S F : Nat → Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => F g (cntS (S g) y n)) r y = b2f (cntB y n))
    (i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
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
  have Lq : subXL L (xsF (fun g y => F g (cntS (S g) y n)) r) (fun _ => false)
      = subXL L (fun y => b2f (cntB y n)) (fun _ => false) :=
    subXL_congr L _ _ _ (fun y _ => hC y)
  rw [subXL_xs, xs_coef n L S F hnd hm r] at Lq
  have e1 : subXL L (fun y => b2f (cntB y n)) (fun _ => false)
      = subXL L (fun y => b2f (cntS (fun _ => true) y n)) (fun _ => false) :=
    subXL_congr L _ _ _ (fun y _ => by rw [cntS_all (fun _ => true) y n (fun _ _ => rfl)])
  rw [e1, gate_eval n (fun _ => true) b2f L hnd hm] at Lq
  have t : coefX L S F r = true := by rw [Lq]; rfl
  rw [coefX_eq] at t
  obtain ⟨g, hg, cg⟩ := xorF_true _ r t
  have cg' : (allB L (S g) && sub 2 (F g)) = true := cg
  cases a : allB L (S g)
  · rw [a] at cg'; exact Bool.noConfusion cg'
  · rw [a, Bool.true_and] at cg'
    refine ⟨g, hg, allB_mem (S g) L a i ?_, allB_mem (S g) L a j ?_, cg'⟩
    · show (Nat.beq i i || _) = true; rw [LibMod.beq_self]; rfl
    · show (Nat.beq j i || (Nat.beq j j || false)) = true; rw [LibMod.beq_self, Bool.true_or, Bool.or_true]

/-- The list of j < n with P j (largest first). -/
def elems (P : Nat → Bool) : Nat → List Nat
  | 0 => []
  | n + 1 => cond (P n) (n :: elems P n) (elems P n)

theorem elems_lt (P : Nat → Bool) : ∀ n j, memB (elems P n) j = true → j < n
  | 0, _, h => Bool.noConfusion h
  | n + 1, j, h => by
    show j < n + 1
    have h' : memB (cond (P n) (n :: elems P n) (elems P n)) j = true := h
    cases a : P n
    · rw [a] at h'; exact Nat.lt_succ_of_lt (elems_lt P n j h')
    · rw [a] at h'
      have h'' : (Nat.beq j n || memB (elems P n) j) = true := h'
      cases b : Nat.beq j n
      · rw [b, Bool.false_or] at h''; exact Nat.lt_succ_of_lt (elems_lt P n j h'')
      · rw [LibMod.beq_true b]; exact Nat.lt_succ_self n

theorem elems_nd (P : Nat → Bool) : ∀ n, nd (elems P n) = true
  | 0 => rfl
  | n + 1 => by
    show nd (cond (P n) (n :: elems P n) (elems P n)) = true
    cases a : P n
    · exact elems_nd P n
    · show (!memB (elems P n) n && nd (elems P n)) = true
      cases b : memB (elems P n) n
      · rw [elems_nd P n]; rfl
      · exact absurd (elems_lt P n n b) (Nat.lt_irrefl n)

theorem elems_in (P : Nat → Bool) : ∀ n j, memB (elems P n) j = true → P j = true
  | 0, _, h => Bool.noConfusion h
  | n + 1, j, h => by
    have h' : memB (cond (P n) (n :: elems P n) (elems P n)) j = true := h
    cases a : P n
    · rw [a] at h'; exact elems_in P n j h'
    · rw [a] at h'
      have h'' : (Nat.beq j n || memB (elems P n) j) = true := h'
      cases b : Nat.beq j n
      · rw [b, Bool.false_or] at h''; exact elems_in P n j h''
      · rw [LibMod.beq_true b]; exact a

theorem elems_all (P : Nat → Bool) : ∀ n j, j < n → P j = true → memB (elems P n) j = true
  | 0, j, hj, _ => absurd hj (Nat.not_lt_zero j)
  | n + 1, j, hj, hp => by
    show memB (cond (P n) (n :: elems P n) (elems P n)) j = true
    cases Nat.lt_or_ge j n with
    | inl hl =>
      have ih := elems_all P n j hl hp
      cases P n
      · exact ih
      · show (Nat.beq j n || memB (elems P n) j) = true; rw [ih, Bool.or_true]
    | inr hg =>
      have e : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [← e, hp]
      show (Nat.beq j j || memB (elems P j) j) = true
      rw [LibMod.beq_self]; rfl

theorem elems_len (P : Nat → Bool) : ∀ n, (elems P n).length = sz P n
  | 0 => rfl
  | n + 1 => by
    show (cond (P n) (n :: elems P n) (elems P n)).length = cntS P (fun _ => true) n + cond (P n && true) 1 0
    cases a : P n
    · exact elems_len P n
    · show (elems P n).length + 1 = sz P n + 1
      rw [elems_len P n]

end LibAccAffPair

#print axioms LibAccAffPair.per2_21
#print axioms LibAccAffPair.per2_42
#print axioms LibAccAffPair.per2_0
#print axioms LibAccAffPair.per2_63
#print axioms LibAccAffPair.per2
#print axioms LibAccAffPair.aff_high
#print axioms LibAccAffPair.sub2_b2
#print axioms LibAccAffPair.pair_two
#print axioms LibAccAffPair.elems
#print axioms LibAccAffPair.elems_lt
#print axioms LibAccAffPair.elems_nd
#print axioms LibAccAffPair.elems_in
#print axioms LibAccAffPair.elems_all
#print axioms LibAccAffPair.elems_len
