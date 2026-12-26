/-
  lib/acc/AccPairCover3.lean — T46 shared library, P vs NP cell 5' (round 545). In an XOR of 0/1-weight MOD_3
  gates computing the second count bit on n inputs, every two inputs lie in a common gate support (pair_cover):
  the subset XOR of b2 over two inputs is true (sub2_b2), while gates missing one of them contribute false.
    sub2_b2, pair_cover
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFacetLemma
namespace LibAccPairCover3
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB sub bself bne)
open LibAccSubXorTop (xsF b2f b2_step2)
open LibAccFacetCount (cntS cntS_all xsF_congr)
open LibAccFacetList (memB nd subXL subXL_congr subXL_cnt subXL_xs subXL_zero cnt_split cntS_off ign_cnt Pm beqT)
open LibAccOneFacet (exB exB_t exB_f xsF_zero)

theorem sub2_b2 (c : Nat) : sub 2 (fun w => b2f (c + w)) = true := by
  show xor (xor (b2f (c + 0)) (b2f (c + 1))) (xor (b2f (c + 1)) (b2f (c + 2))) = true
  have h := b2_step2 c
  rw [Nat.add_zero]
  revert h
  cases b2f c <;> cases b2f (c + 1) <;> cases b2f (c + 2) <;> intro h <;> first | rfl | exact Bool.noConfusion h

/-- **Every two inputs share a gate support.** -/
theorem pair_cover (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    ∃ g, g < r ∧ S g i = true ∧ S g j = true := by
  let x0 : Nat → Bool := fun _ => false
  let L : List Nat := [i, j]
  have hnd : nd L = true := by
    show (!(Nat.beq i j || false) && (!false && true)) = true
    rw [bne i j hij]; rfl
  have memL : ∀ m, memB L m = true → m < n := by
    intro m hm
    have hm' : (Nat.beq m i || (Nat.beq m j || false)) = true := hm
    cases a : Nat.beq m i
    · rw [a, Bool.false_or, Bool.or_false] at hm'; rw [beqT m j hm']; exact hj
    · rw [beqT m i a]; exact hi
  have Lq : subXL L (xsF (fun g y => ev (t g) (cntS (S g) y n)) r) x0 = subXL L (fun y => b2f (cntB y n)) x0 :=
    subXL_congr L _ _ x0 (fun y _ => hC y)
  rw [subXL_xs] at Lq
  have R : subXL L (fun y => b2f (cntB y n)) x0 = true := by
    have split : ∀ y : Nat → Bool, cntB y n = cntS (Pm L (fun _ => true)) y n + LibAccFacetList.cntL L y := fun y => by
      rw [← cntS_all (fun _ => true) y n (fun _ _ => rfl)]
      exact cnt_split y n L (fun _ => true) hnd (fun m hm => ⟨rfl, memL m hm⟩)
    refine Eq.trans (subXL_congr L _ (fun y => b2f (cntS (Pm L (fun _ => true)) y n + LibAccFacetList.cntL L y)) x0
      (fun y _ => by rw [split y])) ?_
    rw [subXL_cnt b2f L _ x0 hnd (fun y y' h => cntS_off _ L y y' h n)]
    exact sub2_b2 _
  rw [R] at Lq
  cases e : exB (fun g => S g i && S g j) r
  · exfalso
    have z := exB_f _ r e
    rw [xsF_zero _ x0 r (fun g hg => by
      have zg : (S g i && S g j) = false := z g hg
      show subXL L (fun y => ev (t g) (cntS (S g) y n)) x0 = false
      cases a : S g i
      · exact subXL_zero _ i (fun y y' h => by rw [ign_cnt (S g) i a y y' h n]) L
          (show (Nat.beq i i || _) = true by rw [bself]; rfl) x0
      · rw [a, Bool.true_and] at zg
        exact subXL_zero _ j (fun y y' h => by rw [ign_cnt (S g) j zg y y' h n]) L
          (show (Nat.beq j i || (Nat.beq j j || false)) = true by rw [bself, Bool.true_or, Bool.or_true]) x0)] at Lq
    exact Bool.noConfusion Lq
  · obtain ⟨g, hg, hp⟩ := exB_t _ r e
    refine ⟨g, hg, ?_, ?_⟩
    · cases a : S g i
      · rw [a] at hp; exact Bool.noConfusion hp
      · rfl
    · cases a : S g j
      · rw [a, Bool.and_false] at hp; exact Bool.noConfusion hp
      · rfl

end LibAccPairCover3

#print axioms LibAccPairCover3.sub2_b2
#print axioms LibAccPairCover3.pair_cover
