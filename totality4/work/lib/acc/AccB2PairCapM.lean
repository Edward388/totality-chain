/-
  lib/acc/AccB2PairCapM.lean — T46 shared library, P vs NP cell 5' (round 831). **Pair cap with columns read on the
  marked gates only, and the remainder bound.** b2_pair_capM: as AccB2PairCap.b2_pair_cap, but equal columns need equal
  weights only in the gates containing the pair. q_bound: if every column of Q is below C and each column occurs at
  most twice in Q, then |Q| <= 2 C (sumC, sumC_ind, lsum_sumC). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2PairCap
namespace LibAccB2PairCapM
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
open LibAccB2PairCap (tw cp inU vC vR valC valR dm valC_at valR_at h0 h1 h2 h3 lsum_congr xk_congr2 allG_of ne0 nz_mem
  lt_of_inU pair_inU s_pos nz_pair_i nz_pair_j nq_pair pt_eq)
open LibAccMixPairPts (lsum_one)

/-- **Pair cap with columns compared on the gates containing the pair.** -/
theorem b2_pair_capM (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (i j : Nat) (hij : i ≠ j) (hi : i < n) (hj : j < n)
    (col : Nat → Nat) (hcolA : ∀ e e', col e = col e' → ∀ g, cp a i j g = true → a g e = a g e')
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
      unfold vC
      cases hc : c (dv 4 m)
      · rfl
      · show cond true _ _ = cond true _ _
        rw [hcolA e e' hce (dv 4 m) hc]
    show 2 * valC c a e (4 * g) + 4 * valC c a e (4 * g + 1) + 8 * valC c a e (4 * g + 2) + 7 * valC c a e (4 * g + 3) =
      2 * valC c a e' (4 * g) + 4 * valC c a e' (4 * g + 1) + 8 * valC c a e' (4 * g + 2) + 7 * valC c a e' (4 * g + 3)
    rw [pm (4 * g), pm (4 * g + 1), pm (4 * g + 2), pm (4 * g + 3)]
  have hvR : ∀ g e, valR a e (4 * g) = cond (Nat.beq (a g e) 1) 1 0 ∧ valR a e (4 * g + 1) = cond (Nat.beq (a g e) 2) 1 0 ∧
      valR a e (4 * g + 2) = cond (Nat.beq (a g e) 4) 1 0 ∧ valR a e (4 * g + 3) = cond (Nat.beq (a g e) 5) 1 0 :=
    fun g e => ⟨valR_at a e g 0 h0, valR_at a e g 1 h1, valR_at a e g 2 h2, valR_at a e g 3 h3⟩
  have hcoef : ∀ M : List Nat, (∀ e, e ∈ app [i, j] M → inU a i j n r e = true) →
      (∀ q, lsum (ic (fun e => e) q) 0 (app [i, j] M) ≤ 1) →
      nd (app [i, j] M) = true ∧ (∀ x, memB (app [i, j] M) x = true → x < n) ∧
      subXL (app [i, j] M) (fun y => b2f (cntB y n)) (fun _ => false) = xk G r (fun g => ptL (valC c a) (app [i, j] M) g) :=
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
  exact pair_cap3 G hG r (valC c a) col hcol (inU a i j n r) (fun L => subXL L (fun y => b2f (cntB y n)) (fun _ => false))
    (fun e => e) [i, j]
    (fun M hU hcnt => (hcoef M hU hcnt).2.2)
    (fun M hU hcnt h3' => by
      obtain ⟨hnd, hlt, _⟩ := hcoef M hU hcnt
      exact b2_big n _ hnd (by rw [← len_length]; exact h3') hlt _)
    (fun e he => by
      cases he with
      | head => exact (pair_inU a i j n r hi hj).1
      | tail _ he' =>
        cases he' with
        | head => exact (pair_inU a i j n r hi hj).2
        | tail _ he'' => cases he'')
    (b2_pair n i j hij hi hj) (fun g _ => nq_pair a i j hw g) l hlU hpl

def sumC : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | C + 1, f => sumC C f + f C

theorem sumC_zero (k : Nat) : ∀ C, C ≤ k → sumC C (fun c => cond (Nat.beq k c) 1 0) = 0
  | 0, _ => rfl
  | C + 1, h => by
    show sumC C (fun c => cond (Nat.beq k c) 1 0) + cond (Nat.beq k C) 1 0 = 0
    rw [sumC_zero k C (Nat.le_of_succ_le h)]
    cases hb : Nat.beq k C
    · rfl
    · have e := LibMod.beq_true hb
      rw [e] at h; exact absurd h (Nat.not_succ_le_self C)

theorem sumC_ind (k : Nat) : ∀ C, k < C → sumC C (fun c => cond (Nat.beq k c) 1 0) = 1
  | 0, h => absurd h (Nat.not_lt_zero k)
  | C + 1, h => by
    show sumC C (fun c => cond (Nat.beq k c) 1 0) + cond (Nat.beq k C) 1 0 = 1
    match Nat.lt_or_ge k C with
    | Or.inl hk =>
      rw [sumC_ind k C hk]
      cases hb : Nat.beq k C
      · rfl
      · rw [LibMod.beq_true hb] at hk; exact absurd hk (Nat.lt_irrefl C)
    | Or.inr hk =>
      have e : k = C := Nat.le_antisymm (Nat.le_of_lt_succ h) hk
      rw [sumC_zero k C (Nat.le_of_eq e.symm), e, beq_self]
      rfl

theorem sumC_add (f g : Nat → Nat) : ∀ C, sumC C (fun c => f c + g c) = sumC C f + sumC C g
  | 0 => rfl
  | C + 1 => by
    show sumC C (fun c => f c + g c) + (f C + g C) = sumC C f + f C + (sumC C g + g C)
    rw [sumC_add f g C]
    generalize sumC C f = a; generalize sumC C g = b; generalize f C = x; generalize g C = y
    lib_nat

theorem sumC_le (f : Nat → Nat) (b : Nat) (h : ∀ c, f c ≤ b) : ∀ C, sumC C f ≤ b * C
  | 0 => Nat.le_refl 0
  | C + 1 => by
    show sumC C f + f C ≤ b * (C + 1)
    rw [Nat.mul_succ]; exact Nat.add_le_add (sumC_le f b h C) (h C)

theorem lsum_sumC (col : Nat → Nat) (C : Nat) : ∀ Q : List Nat, (∀ e, e ∈ Q → col e < C) →
    len Q = sumC C (fun c => lsum (ic col c) 0 Q)
  | [], _ => by
    show 0 = sumC C (fun _ => 0)
    exact (Nat.eq_zero_of_le_zero (by have := sumC_le (fun _ => 0) 0 (fun _ => Nat.le_refl 0) C; rw [Nat.zero_mul] at this; exact this)).symm
  | e :: Q, h => by
    show len Q + 1 = sumC C (fun c => cond (Nat.beq (col e) c) 1 0 + lsum (ic col c) 0 Q)
    rw [sumC_add, sumC_ind (col e) C (h e (List.Mem.head Q)),
      lsum_sumC col C Q (fun x hx => h x (List.Mem.tail e hx)), Nat.add_comm]

/-- **A remainder with at most two elements per column below C has at most 2 C elements.** -/
theorem q_bound (col : Nat → Nat) (C : Nat) (Q : List Nat) (hc : ∀ e, e ∈ Q → col e < C)
    (h2 : ∀ c, lsum (ic col c) 0 Q ≤ 2) : len Q ≤ 2 * C := by
  rw [lsum_sumC col C Q hc]
  exact sumC_le _ 2 h2 C

end LibAccB2PairCapM

#print axioms LibAccB2PairCapM.b2_pair_capM
#print axioms LibAccB2PairCapM.sumC
#print axioms LibAccB2PairCapM.sumC_zero
#print axioms LibAccB2PairCapM.sumC_ind
#print axioms LibAccB2PairCapM.sumC_add
#print axioms LibAccB2PairCapM.sumC_le
#print axioms LibAccB2PairCapM.lsum_sumC
#print axioms LibAccB2PairCapM.q_bound
