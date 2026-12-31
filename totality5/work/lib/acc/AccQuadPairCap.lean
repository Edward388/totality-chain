/-
  lib/acc/AccQuadPairCap.lean — T46 shared library, P vs NP cell 5' (round 854). **Pair cap for any target of F2-degree
  at most 2.** AccB2PairCap.b2_pair_cap with the second count bit replaced by any target F whose F2 coefficients vanish
  on every set of at least 3 positions below n (hbig) and are nonzero on the pair {i, j} (hpair): for a MOD_2-of-MOD_6
  circuit with weights in {0, 1, 2, 4, 5} computing F, the equal-column triple split of any repetition-free list of
  positions with nonzero weight in every gate containing the pair has at most one block (quad_pair_cap). Applies, for
  example, to the AND of the parities of two disjoint halves (cross pairs). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccManyGates
namespace LibAccQuadPairCap
set_option autoImplicit false
open LibMod (md dv md_unique beq_self)
open LibAccMod2Affine (sw)
open LibAccFacetList (memB nd subXL subXL_congr subXL_xs)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccMixDiff (Per6)
open LibAccMixWin (Nof)
open LibAccMixWindow (kap pow_false sum_le_nof)
open LibAccMixCluVanish (C4 xk kq nq)
open LibAccZsList (len lsum app)
open LibAccMixCluSplit (wt ptL)
open LibAccTripSplit (ic)
open LibAccMixDLKap (per6_md)
open LibAccMixCircCoef (circ_coef)
open LibAccB2Coef (b2_big b2_pair)
open LibAccMixPairCap3 (pair_cap3)
open LibAccNatListCnt (cnt nd_of_cnt mem_of_memB len_length allG allG_get)
open LibAccB2PairCap (cp inU valC valR vC valR_at valC_at lsum_congr xk_congr2 nz_mem lt_of_inU pair_inU nq_pair pt_eq ne0 h0 h1 h2 h3)

/-- **Pair cap for any target of F2-degree at most 2 with a nonzero coefficient on the pair.** -/
theorem quad_pair_cap (n r : Nat) (F : (Nat → Bool) → Bool)
    (hbig : ∀ L : List Nat, nd L = true → 3 ≤ L.length → (∀ j, memB L j = true → j < n) → ∀ x, subXL L F x = false) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = F y)
    (i j : Nat) (hi : i < n) (hj : j < n) (hpair : subXL [i, j] F (fun _ => false) = true)
    (col : Nat → Nat) (hcolA : ∀ e e', col e = col e' → ∀ g, a g e = a g e')
    (l : List Nat) (hlU : ∀ e, e ∈ l → inU a i j n r e = true) (hpl : ∀ q, cnt q (app [i, j] l) ≤ 1) :
    ∃ (bs : List (List Nat)) (Q : List Nat), (∀ cc, lsum (ic col cc) 0 Q ≤ 2) ∧ len l = 3 * len bs + len Q ∧
      len bs ≤ 1 := by
  let c := cp a i j
  let G : Nat → Nat → Bool := fun g => cond (c g) (fun v => h g (md 6 v)) (fun _ => false)
  have hG : ∀ g, Per6 (G g) := fun g => by
    show Per6 (cond (c g) (fun v => h g (md 6 v)) (fun _ => false))
    cases c g
    · exact fun _ => rfl
    · exact per6_md (h g)
  have hcol : ∀ e e', col e = col e' → ∀ g, wt (valC c a) e g = wt (valC c a) e' g := fun e e' hce g => by
    have pm : ∀ m, valC c a e m = valC c a e' m := fun m => by
      show vC c a e (dv 4 m) (md 4 m) = vC c a e' (dv 4 m) (md 4 m)
      unfold vC; rw [hcolA e e' hce (dv 4 m)]
    show 2 * valC c a e (4 * g) + 4 * valC c a e (4 * g + 1) + 8 * valC c a e (4 * g + 2) + 7 * valC c a e (4 * g + 3) =
      2 * valC c a e' (4 * g) + 4 * valC c a e' (4 * g + 1) + 8 * valC c a e' (4 * g + 2) + 7 * valC c a e' (4 * g + 3)
    rw [pm (4 * g), pm (4 * g + 1), pm (4 * g + 2), pm (4 * g + 3)]
  have hvR : ∀ g e, valR a e (4 * g) = cond (Nat.beq (a g e) 1) 1 0 ∧ valR a e (4 * g + 1) = cond (Nat.beq (a g e) 2) 1 0 ∧
      valR a e (4 * g + 2) = cond (Nat.beq (a g e) 4) 1 0 ∧ valR a e (4 * g + 3) = cond (Nat.beq (a g e) 5) 1 0 :=
    fun g e => ⟨valR_at a e g 0 h0, valR_at a e g 1 h1, valR_at a e g 2 h2, valR_at a e g 3 h3⟩
  have hcoef : ∀ M : List Nat, (∀ e, e ∈ app [i, j] M → inU a i j n r e = true) →
      (∀ q, lsum (ic (fun e => e) q) 0 (app [i, j] M) ≤ 1) →
      nd (app [i, j] M) = true ∧ (∀ x, memB (app [i, j] M) x = true → x < n) ∧
      subXL (app [i, j] M) F (fun _ => false) = xk G r (fun g => ptL (valC c a) (app [i, j] M) g) :=
    fun M hU hcnt => by
      have hnd : nd (app [i, j] M) = true := nd_of_cnt _ hcnt
      have hlt : ∀ x, memB (app [i, j] M) x = true → x < n :=
        fun x hx => lt_of_inU a i j n r x (hU x (mem_of_memB x _ hx))
      refine ⟨hnd, hlt, ?_⟩
      refine Eq.trans (subXL_congr _ _ (LibAccSubXorTop.xsF (fun g y => h g (md 6 (sw (a g) y n))) r) _
        (fun y _ => (hC y).symm)) ?_
      refine Eq.trans (subXL_xs _ _ _ r) ?_
      refine Eq.trans (circ_coef h a n _ hnd hlt c (valR a) hvR r ?_ ?_) ?_
      · intro g hg hc x hx
        have hz := nz_mem a i j n r x (hU x hx) g hg hc
        rcases hw g x with q | q | q | q | q
        · exact absurd q (fun e => ne0 hz e)
        · exact Or.inl q
        · exact Or.inr (Or.inl q)
        · exact Or.inr (Or.inr (Or.inl q))
        · exact Or.inr (Or.inr (Or.inr q))
      · intro g _ hc
        revert hc
        show (!(Nat.beq (a g i) 0) && !(Nat.beq (a g j) 0)) = false → _
        cases hbi : Nat.beq (a g i) 0
        · cases hbj : Nat.beq (a g j) 0
          · intro hc; exact Bool.noConfusion hc
          · intro _; exact ⟨j, List.Mem.tail _ (List.Mem.head _), LibMod.beq_true hbj⟩
        · intro _; exact ⟨i, List.Mem.head _, LibMod.beq_true hbi⟩
      · refine xk_congr2 G _ _ r (fun g _ => ?_)
        show kq (cond (c g) (fun v => h g (md 6 v)) (fun _ => false)) (ptL (valR a) (app [i, j] M) g) =
          kq (cond (c g) (fun v => h g (md 6 v)) (fun _ => false)) (ptL (valC c a) (app [i, j] M) g)
        cases hc : c g
        · show kap (fun _ => false) _ _ _ _ = kap (fun _ => false) _ _ _ _
          exact (pow_false (fun _ => false) (fun _ => rfl) _ _).trans (pow_false (fun _ => false) (fun _ => rfl) _ _).symm
        · have ept : ptL (valR a) (app [i, j] M) g = ptL (valC c a) (app [i, j] M) g := by
            show C4.mk (lsum (valR a) (4 * g) (app [i, j] M)) (lsum (valR a) (4 * g + 1) (app [i, j] M))
                (lsum (valR a) (4 * g + 2) (app [i, j] M)) (lsum (valR a) (4 * g + 3) (app [i, j] M)) =
              C4.mk (lsum (valC c a) (4 * g) (app [i, j] M)) (lsum (valC c a) (4 * g + 1) (app [i, j] M))
                (lsum (valC c a) (4 * g + 2) (app [i, j] M)) (lsum (valC c a) (4 * g + 3) (app [i, j] M))
            rw [lsum_congr (valR a) (valC c a) (4 * g) (4 * g) (fun e => pt_eq a c e g 0 h0 hc),
              lsum_congr (valR a) (valC c a) (4 * g + 1) (4 * g + 1) (fun e => pt_eq a c e g 1 h1 hc),
              lsum_congr (valR a) (valC c a) (4 * g + 2) (4 * g + 2) (fun e => pt_eq a c e g 2 h2 hc),
              lsum_congr (valR a) (valC c a) (4 * g + 3) (4 * g + 3) (fun e => pt_eq a c e g 3 h3 hc)]
          rw [ept]
  exact pair_cap3 G hG r (valC c a) col hcol (inU a i j n r) (fun L => subXL L F (fun _ => false))
    (fun e => e) [i, j]
    (fun M hU hcnt => (hcoef M hU hcnt).2.2)
    (fun M hU hcnt h3' => by
      obtain ⟨hnd, hlt, _⟩ := hcoef M hU hcnt
      exact hbig _ hnd (by rw [← len_length]; exact h3') hlt _)
    (fun e he => by
      cases he with
      | head => exact (pair_inU a i j n r hi hj).1
      | tail _ he' =>
        cases he' with
        | head => exact (pair_inU a i j n r hi hj).2
        | tail _ he'' => cases he'')
    hpair (fun g _ => nq_pair a i j hw g) l hlU hpl

end LibAccQuadPairCap

#print axioms LibAccQuadPairCap.quad_pair_cap
