/-
  lib/OrdCountFF.lean — T46 shared library, cycle 319 (G7-1): counting by order.

  Commutative ring K (decidable equality), element x, order test ordG K x c (Bool):
    ordG_iff         c > 0 ⇒ (ordG x c = true ↔ IsOrd x c)
    one_order        x^d = 1, d > 0 ⇒ Σ_{c ∣ d} [ord x = c] = 1;  x^d ≠ 1 ⇒ 0
    count_by_order   Σ_{c ∣ d} ψ(c) = #{x ∈ l : x^d = 1},  ψ(c) = #{x ∈ l : ord x = c}
  Lean 4 core only, no axioms.
-/
import lib.RootsCount
import lib.PrimRoot
import lib.RangeB
import lib.Divisors
import lib.DivisorsDist
import lib.CubicCrit

namespace LibOrdCount
open DetChain LibRing LibSum LibSemi LibDist LibPoly LibLegSum LibOrd LibRangeB LibBoolNat LibDivs

variable {R : Type} [DecidableEq R] (K : CRing R)

def ordG (x : R) (c : Nat) : Bool :=
  decide (LibRing.pw K x c = K.one) && allR (fun i => Nat.beq i 0 || !decide (LibRing.pw K x i = K.one)) c

theorem ordG_iff {x : R} {c : Nat} (hc : 0 < c) : ordG K x c = true ↔ IsOrd (toSemi K) x c := by
  constructor
  · intro h
    unfold ordG at h
    cases hd : decide (LibRing.pw K x c = K.one)
    · rw [hd] at h; exact Bool.noConfusion h
    · rw [hd] at h
      refine ⟨hc, by rw [LibPrimRoot.pw_eq]; exact of_decide_eq_true hd, fun j hj hjc e => ?_⟩
      have hA := allR_spec _ c h j hjc
      rw [ne_beq (fun e' => by rw [e'] at hj; exact Nat.lt_irrefl 0 hj)] at hA
      rw [LibPrimRoot.pw_eq] at e
      have e' : LibRing.pw K x j = K.one := e
      revert hA
      show (!decide (LibRing.pw K x j = K.one)) = true → False
      rw [decide_eq_true e']; intro h'; exact Bool.noConfusion h'
  · intro ⟨_, h1, h2⟩
    unfold ordG
    rw [LibPrimRoot.pw_eq] at h1
    have h1' : LibRing.pw K x c = K.one := h1
    rw [decide_eq_true h1']
    show allR _ c = true
    apply allR_of; intro i hi
    cases hb : Nat.beq i 0
    · have hi0 : 0 < i := Nat.pos_of_ne_zero (beq_ne hb)
      have hne := h2 i hi0 hi
      rw [LibPrimRoot.pw_eq] at hne
      have hne' : LibRing.pw K x i ≠ K.one := hne
      show (false || !decide (LibRing.pw K x i = K.one)) = true
      rw [decide_eq_false hne']; rfl
    · rfl

theorem pos_of_mem_divs {d c : Nat} (h : c ∈ divs d) : 0 < c := (mem_divs h).1

/-- x^d = 1 ⇒ the order is exactly one of the divisors of d. -/
theorem one_order (x : R) (d : Nat) (hd : 0 < d) (hx : LibRing.pw K x d = K.one) :
    sum natS (fun c => indK natS (ordG K x c)) (divs d) = 1 := by
  have hx' : LibSemi.pw (toSemi K) x d = (toSemi K).one := by rw [LibPrimRoot.pw_eq]; exact hx
  obtain ⟨k, hk⟩ := ord_exists (toSemi K) hd hx'
  have hkd : k ∣ d := (ord_dvd (toSemi K) hk d).1 hx'
  rw [sum_ext_mem natS _ (fun c => indK natS (decide (c = k))) _ (fun c hc => by
    have hc0 := pos_of_mem_divs hc
    by_cases e : c = k
    · rw [decide_eq_true e, (ordG_iff K hc0).2 (e ▸ hk)]
    · rw [decide_eq_false e]
      cases hb : ordG K x c with
      | false => rfl
      | true => exact absurd (ord_unique (toSemi K) ((ordG_iff K hc0).1 hb) hk) e)]
  exact LibCubicCrit.dist_cnt k (divs d) (LibDivsDist.divs_dist d) (divs_of hd hk.1 hkd)

theorem no_order (x : R) (d : Nat) (hx : LibRing.pw K x d ≠ K.one) :
    sum natS (fun c => indK natS (ordG K x c)) (divs d) = 0 := by
  rw [sum_ext_mem natS _ (fun _ => 0) _ (fun c hc => by
    cases hb : ordG K x c with
    | false => rfl
    | true =>
      exfalso
      have ho := (ordG_iff K (pos_of_mem_divs hc)).1 hb
      have := (ord_dvd (toSemi K) ho d).2 (mem_divs hc).2
      rw [LibPrimRoot.pw_eq] at this; exact hx this)]
  exact sum_zero natS _

/-- **Σ_{c ∣ d} ψ(c) = #{x : x^d = 1}.** -/
theorem count_by_order (l : List R) (d : Nat) (hd : 0 < d) :
    sum natS (fun c => (filt (fun x => ordG K x c) l).length) (divs d)
      = (filt (fun x => decide (LibRing.pw K x d = K.one)) l).length := by
  rw [← LibCubicCrit.sum_ind_len]
  rw [sum_ext natS _ (fun x => sum natS (fun c => indK natS (ordG K x c)) (divs d)) (fun x => by
    by_cases hx : LibRing.pw K x d = K.one
    · rw [decide_eq_true hx, one_order K x d hd hx]; rfl
    · rw [decide_eq_false hx, no_order K x d hx]; rfl)]
  rw [sum_swap natS]
  apply sum_ext natS; intro c
  exact (LibCubicCrit.sum_ind_len (fun x => ordG K x c) l).symm

end LibOrdCount

#print axioms LibOrdCount.ordG_iff
#print axioms LibOrdCount.one_order
#print axioms LibOrdCount.count_by_order

#print axioms LibOrdCount.pos_of_mem_divs
#print axioms LibOrdCount.no_order
