/-
  lib/acc/AccQuadTrace.lean — T46 shared library, P vs NP cell 5' (round 855). **Trace bounds for any target of
  F2-degree at most 2.** The marked-gate pair cap (quad_capM, from AccB2PairCapM.b2_pair_capM), the trace bound
  (quad_trace, from AccPairTrace.pair_trace) and the many-gates bound (quad_many, from AccManyGates.many_gates) with the
  second count bit replaced by any target F whose F2 coefficients vanish on sets of at least 3 positions below n (hbig)
  and are nonzero on the pair {i, j} (hpair). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccQuadPairCap
namespace LibAccQuadTrace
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
open LibAccB2PairCapM (q_bound)
open LibAccGateList (upto upto_mem mem_upto codeL codeL_lt codeL_inj)
open LibAccSigFiber (w_lt6)
open LibAccWiresMixed (pow_mono)

/-- **Pair cap with columns compared on the gates containing the pair.** -/
theorem quad_capM (n r : Nat) (F : (Nat → Bool) → Bool)
    (hbig : ∀ L : List Nat, nd L = true → 3 ≤ L.length → (∀ j, memB L j = true → j < n) → ∀ x, subXL L F x = false) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = F y)
    (i j : Nat) (hi : i < n) (hj : j < n) (hpair : subXL [i, j] F (fun _ => false) = true)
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

def sumC : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | C + 1, f => sumC C f + f C


/-- **Trace bound for the gates containing a pair, any degree-2 target.** -/
theorem quad_trace (n r : Nat) (F : (Nat → Bool) → Bool)
    (hbig : ∀ L : List Nat, nd L = true → 3 ≤ L.length → (∀ j, memB L j = true → j < n) → ∀ x, subXL L F x = false) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (ha0 : ∀ g e, r ≤ g → a g e = 0)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = F y)
    (i j : Nat) (hi : i < n) (hj : j < n) (hpair : subXL [i, j] F (fun _ => false) = true)
    (l : List Nat) (hlU : ∀ e, e ∈ l → inU a i j n r e = true) (hpl : ∀ q, cnt q (app [i, j] l) ≤ 1) :
    len l ≤ 3 + 2 * 6 ^ len (upto (cp a i j) r) := by
  let T := upto (cp a i j) r
  let col : Nat → Nat := fun e => codeL 6 (fun g => a g e) T
  have inT : ∀ g, cp a i j g = true → g ∈ T := fun g hc => by
    match Nat.lt_or_ge g r with
    | Or.inl hg => exact mem_upto _ r g hc hg
    | Or.inr hg =>
      have hz := LibAccB2PairCap.nz_pair_i a i j g hc
      rw [ha0 g i hg] at hz; exact Bool.noConfusion hz
  have hcolA : ∀ e e', col e = col e' → ∀ g, cp a i j g = true → a g e = a g e' :=
    fun e e' he g hc => codeL_inj 6 _ _ T (fun g _ => w_lt6 a hw g e) (fun g _ => w_lt6 a hw g e') he g (inT g hc)
  obtain ⟨bs, Q, hQ, hlen, hbs⟩ := quad_capM n r F hbig h a hw hC i j hi hj hpair col hcolA l hlU hpl
  have hQb := q_bound col (6 ^ len T) Q (fun e _ => codeL_lt 6 _ T (fun g _ => w_lt6 a hw g e)) hQ
  rw [hlen]
  exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left 3 hbs) (Nat.le_refl 3)) hQb



/-- **A pair whose common nonzero support is long lies in many gates.** If more than 3 + 2 * 6^t positions (besides
    the pair) have nonzero weight in every gate containing the pair, then more than t gates contain the pair. -/
theorem quad_many (n r : Nat) (F : (Nat → Bool) → Bool)
    (hbig : ∀ L : List Nat, nd L = true → 3 ≤ L.length → (∀ j, memB L j = true → j < n) → ∀ x, subXL L F x = false) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (ha0 : ∀ g e, r ≤ g → a g e = 0)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = F y)
    (i j : Nat) (hi : i < n) (hj : j < n) (hpair : subXL [i, j] F (fun _ => false) = true)
    (l : List Nat) (hlU : ∀ e, e ∈ l → inU a i j n r e = true) (hpl : ∀ q, cnt q (app [i, j] l) ≤ 1)
    (t : Nat) (hlong : 3 + 2 * 6 ^ t < len l) : t < len (upto (cp a i j) r) := by
  have hb := quad_trace n r F hbig h a hw ha0 hC i j hi hj hpair l hlU hpl
  match Nat.lt_or_ge t (len (upto (cp a i j) r)) with
  | Or.inl ht => exact ht
  | Or.inr ht =>
    obtain ⟨k, hk⟩ := Nat.le.dest ht
    have hp : 6 ^ len (upto (cp a i j) r) ≤ 6 ^ t := by
      rw [← hk]; exact pow_mono 6 (Nat.le.intro (k := 5) rfl) _ k
    have h2 : 3 + 2 * 6 ^ len (upto (cp a i j) r) ≤ 3 + 2 * 6 ^ t :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 hp) 3
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hb h2) hlong) (Nat.lt_irrefl _)


end LibAccQuadTrace

#print axioms LibAccQuadTrace.quad_capM
#print axioms LibAccQuadTrace.quad_trace
#print axioms LibAccQuadTrace.quad_many
