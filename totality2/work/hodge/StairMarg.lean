/-
  hodge/StairMarg.lean — HODGE goal HC-T1d-2c-8c2c-6b (product coordinates from the two marginals): for a point P of a
  staircase simplex of the product complex (36 vertices enc (i, r) = 6 i + r), let
      cum1 P i = sum over i' < i and r' < 6 of P (enc i' r')      (cumulative row sums: the first marginal)
      cum2 P r = sum over r' < r and i' < 6 of P (enc i' r')      (cumulative column sums: the second marginal).
  Then every coordinate is the overlap of two marginal intervals (stair_marg):
      P (enc i r) = ovl (cum1 P i) (cum1 P (i + 1)) (cum2 P r) (cum2 P (r + 1)).
  So a point of |prodK| is determined by its two marginals, and with hodge/OvlLip and hodge/CumLip close marginals
  give close points (the injective clause of the P1 x P1 triangulation).
    sumR, sumR_congr, sumR_zero, sumR_add     finite sums over r < R
    ind0, ind1, ind_lt                        sums of one indicator
    eqN, ltN                                  weights of the first n chain positions with key = i, key < i
    cpt_row, cpt_col                          row and column sums of the chain coordinate cptN
    eq_cum                                    cumulative sums of eqN are ltN
    ltN_cons, ltN_sumLt                       ltN over the whole chain is ChainCum.sumLt
    stair_v6                                  the first projection of a staircase chain has entries below 6
    enc_lt                                    enc i r < 36 for i, r < 6
    cum1_eq, cum2_eq, stair_marg              the statement
  Lean 4 core plus hodge/StairMono. Proofs by hand.
-/
import hodge.StairMono

namespace StairMarg
open Open.HodgeF LibRat Open.RQ QBle LibRing OctInj OvlLip CumLip OvlCum ChainCum ChainCoord

local notation "A" => ratR.add

/-- f 0 + f 1 + ... + f (R - 1). -/
def sumR (f : Nat → Q) : Nat → Q
  | 0 => ratR.zero
  | R + 1 => A (sumR f R) (f R)

theorem sumR_congr (f g : Nat → Q) : ∀ R, (∀ r, r < R → f r = g r) → sumR f R = sumR g R
  | 0, _ => rfl
  | R + 1, h => by
    show A (sumR f R) (f R) = A (sumR g R) (g R)
    rw [sumR_congr f g R (fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self R))), h R (Nat.lt_succ_self R)]

theorem sumR_zero : ∀ R, sumR (fun _ => ratR.zero) R = ratR.zero
  | 0 => rfl
  | R + 1 => by
    show A (sumR (fun _ => ratR.zero) R) ratR.zero = ratR.zero
    rw [sumR_zero R]
    show A ratR.zero ratR.zero = ratR.zero
    lib_ring

theorem sumR_add (f g : Nat → Q) : ∀ R, sumR (fun r => A (f r) (g r)) R = A (sumR f R) (sumR g R)
  | 0 => by
    show ratR.zero = A ratR.zero ratR.zero
    lib_ring
  | R + 1 => by
    show A (sumR (fun r => A (f r) (g r)) R) (A (f R) (g R)) = A (A (sumR f R) (f R)) (A (sumR g R) (g R))
    rw [sumR_add f g R]
    generalize sumR f R = a
    generalize sumR g R = b
    generalize f R = c
    generalize g R = d
    lib_ring

theorem ne_of_lt' {a b : Nat} (h : a < b) : b ≠ a := fun e => by
  rw [e] at h
  exact Nat.lt_irrefl a h

theorem beq_ne' (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

/-- **No r < R equals b: the indicator sum is 0.** -/
theorem ind0 (b : Nat) (x : Q) : ∀ R, R ≤ b → sumR (fun r => cond (Nat.beq b r) x ratR.zero) R = ratR.zero
  | 0, _ => rfl
  | R + 1, h => by
    show A (sumR (fun r => cond (Nat.beq b r) x ratR.zero) R) (cond (Nat.beq b R) x ratR.zero) = ratR.zero
    rw [ind0 b x R (Nat.le_of_succ_le h), beq_ne' b R (ne_of_lt' h)]
    show A ratR.zero ratR.zero = ratR.zero
    lib_ring

/-- **Exactly one r < R equals b: the indicator sum is x.** -/
theorem ind1 (b : Nat) (x : Q) : ∀ R, b < R → sumR (fun r => cond (Nat.beq b r) x ratR.zero) R = x
  | 0, h => absurd h (Nat.not_lt_zero b)
  | R + 1, h => by
    show A (sumR (fun r => cond (Nat.beq b r) x ratR.zero) R) (cond (Nat.beq b R) x ratR.zero) = x
    match Nat.lt_or_ge b R with
    | .inl l =>
      rw [ind1 b x R l, beq_ne' b R (fun e => ne_of_lt' l e.symm)]
      show A x ratR.zero = x
      lib_ring
    | .inr g =>
      have e : b = R := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [ind0 b x R g, e, ChainCoord.beq_self R]
      show A ratR.zero x = x
      lib_ring

/-- **The indicator sum over i' < i is the indicator of b < i.** -/
theorem ind_lt (b : Nat) (x : Q) (i : Nat) :
    sumR (fun i' => cond (Nat.beq b i') x ratR.zero) i = cond (Nat.blt b i) x ratR.zero := by
  match Nat.lt_or_ge b i with
  | .inl l =>
    rw [ind1 b x i l]
    have e : Nat.blt b i = true := Nat.ble_eq_true_of_le l
    rw [e]
    rfl
  | .inr g =>
    rw [ind0 b x i g, ChainCum.blt_false g]
    rfl

/-- The weights of the first n chain positions whose key is i. -/
def eqN (vs : List Nat) (u : List Q) (i : Nat) : Nat → Q
  | 0 => ratR.zero
  | n + 1 => A (eqN vs u i n) (cond (Nat.beq (nthD vs n 0) i) (nthD u n zeroQ) ratR.zero)

/-- The weights of the first n chain positions whose key is below i. -/
def ltN (vs : List Nat) (u : List Q) (i : Nat) : Nat → Q
  | 0 => ratR.zero
  | n + 1 => A (ltN vs u i n) (cond (Nat.blt (nthD vs n 0) i) (nthD u n zeroQ) ratR.zero)

/-- **Row sums of the chain coordinate.** -/
theorem cpt_row (vs ws : List Nat) (u : List Q) (i R : Nat) : ∀ n, (∀ j, j < n → nthD ws j 0 < R) →
    sumR (fun r => cptN vs ws u i r n) R = eqN vs u i n
  | 0, _ => sumR_zero R
  | n + 1, h => by
    refine (sumR_add (fun r => cptN vs ws u i r n)
      (fun r => cond (Nat.beq (nthD vs n 0) i && Nat.beq (nthD ws n 0) r) (nthD u n zeroQ) ratR.zero) R).trans ?_
    rw [cpt_row vs ws u i R n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))]
    show A (eqN vs u i n) (sumR (fun r => cond (Nat.beq (nthD vs n 0) i && Nat.beq (nthD ws n 0) r) (nthD u n zeroQ)
      ratR.zero) R) = A (eqN vs u i n) (cond (Nat.beq (nthD vs n 0) i) (nthD u n zeroQ) ratR.zero)
    cases e : Nat.beq (nthD vs n 0) i with
    | false =>
      rw [sumR_congr (fun r => cond (false && Nat.beq (nthD ws n 0) r) (nthD u n zeroQ) ratR.zero)
        (fun _ => ratR.zero) R (fun _ _ => rfl), sumR_zero R]
      rfl
    | true =>
      rw [sumR_congr (fun r => cond (true && Nat.beq (nthD ws n 0) r) (nthD u n zeroQ) ratR.zero)
        (fun r => cond (Nat.beq (nthD ws n 0) r) (nthD u n zeroQ) ratR.zero) R (fun _ _ => rfl),
        ind1 _ _ R (h n (Nat.lt_succ_self n))]
      rfl

/-- **Column sums of the chain coordinate.** -/
theorem cpt_col (vs ws : List Nat) (u : List Q) (r R : Nat) : ∀ n, (∀ j, j < n → nthD vs j 0 < R) →
    sumR (fun i => cptN vs ws u i r n) R = eqN ws u r n
  | 0, _ => sumR_zero R
  | n + 1, h => by
    refine (sumR_add (fun i => cptN vs ws u i r n)
      (fun i => cond (Nat.beq (nthD vs n 0) i && Nat.beq (nthD ws n 0) r) (nthD u n zeroQ) ratR.zero) R).trans ?_
    rw [cpt_col vs ws u r R n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))]
    show A (eqN ws u r n) (sumR (fun i => cond (Nat.beq (nthD vs n 0) i && Nat.beq (nthD ws n 0) r) (nthD u n zeroQ)
      ratR.zero) R) = A (eqN ws u r n) (cond (Nat.beq (nthD ws n 0) r) (nthD u n zeroQ) ratR.zero)
    cases e : Nat.beq (nthD ws n 0) r with
    | false =>
      rw [sumR_congr (fun i => cond (Nat.beq (nthD vs n 0) i && false) (nthD u n zeroQ) ratR.zero)
        (fun _ => ratR.zero) R (fun i _ => by
          show cond (Nat.beq (nthD vs n 0) i && false) (nthD u n zeroQ) ratR.zero = ratR.zero
          generalize Nat.beq (nthD vs n 0) i = d
          cases d <;> rfl), sumR_zero R]
      rfl
    | true =>
      rw [sumR_congr (fun i => cond (Nat.beq (nthD vs n 0) i && true) (nthD u n zeroQ) ratR.zero)
        (fun i => cond (Nat.beq (nthD vs n 0) i) (nthD u n zeroQ) ratR.zero) R (fun i _ => by
          show cond (Nat.beq (nthD vs n 0) i && true) (nthD u n zeroQ) ratR.zero
            = cond (Nat.beq (nthD vs n 0) i) (nthD u n zeroQ) ratR.zero
          generalize Nat.beq (nthD vs n 0) i = d
          cases d <;> rfl), ind1 _ _ R (h n (Nat.lt_succ_self n))]
      rfl

/-- **The cumulative sums of eqN are ltN.** -/
theorem eq_cum (vs : List Nat) (u : List Q) (i : Nat) : ∀ n, sumR (fun i' => eqN vs u i' n) i = ltN vs u i n
  | 0 => sumR_zero i
  | n + 1 => by
    refine (sumR_add (fun i' => eqN vs u i' n)
      (fun i' => cond (Nat.beq (nthD vs n 0) i') (nthD u n zeroQ) ratR.zero) i).trans ?_
    rw [eq_cum vs u i n, ind_lt]
    rfl

theorem ltN_cons (k : Nat) (ks : List Nat) (x : Q) (u : List Q) (i : Nat) : ∀ n,
    ltN (k :: ks) (x :: u) i (n + 1) = A (cond (Nat.blt k i) x ratR.zero) (ltN ks u i n)
  | 0 => by
    show A ratR.zero (cond (Nat.blt k i) x ratR.zero) = A (cond (Nat.blt k i) x ratR.zero) ratR.zero
    generalize cond (Nat.blt k i) x ratR.zero = y
    lib_ring
  | n + 1 => by
    show A (ltN (k :: ks) (x :: u) i (n + 1)) (cond (Nat.blt (nthD ks n 0) i) (nthD u n zeroQ) ratR.zero)
      = A (cond (Nat.blt k i) x ratR.zero) (A (ltN ks u i n) (cond (Nat.blt (nthD ks n 0) i) (nthD u n zeroQ) ratR.zero))
    rw [ltN_cons k ks x u i n]
    generalize cond (Nat.blt k i) x ratR.zero = a
    generalize ltN ks u i n = b
    generalize cond (Nat.blt (nthD ks n 0) i) (nthD u n zeroQ) ratR.zero = c
    lib_ring

/-- **ltN over the whole chain is ChainCum.sumLt.** -/
theorem ltN_sumLt (i : Nat) : ∀ (ks : List Nat) (u : List Q), ks.length ≤ u.length → ltN ks u i ks.length = sumLt ks u i
  | [], _, _ => rfl
  | _ :: _, [], h => absurd h (Nat.not_succ_le_zero _)
  | k :: ks, x :: u, h => by
    show ltN (k :: ks) (x :: u) i (ks.length + 1) = A (cond (Nat.blt k i) x ratR.zero) (sumLt ks u i)
    rw [ltN_cons, ltN_sumLt i ks u (Nat.le_of_succ_le_succ h)]

/-- **The first projection of a staircase chain over an octahedral simplex has entries below 6.** -/
theorem stair_v6 (s1 : Simp) (h6 : ∀ v, v ∈ s1 → v < 6) : ∀ (pat : List Bool) (i j : Nat),
    nthD (StairC.stairL s1 true pat i) j 0 < 6
  | [], i, 0 => StairEnc.nthD_lt s1 h6 i
  | [], _, _ + 1 => Nat.zero_lt_succ 5
  | _ :: _, i, 0 => StairEnc.nthD_lt s1 h6 i
  | b :: pat, i, j + 1 => stair_v6 s1 h6 pat (StairC.nxt b true i) j

theorem le36 : ∀ k, k < 6 → k * 6 + 6 ≤ 36
  | 0, _ => Nat.le_of_ble_eq_true rfl
  | 1, _ => Nat.le_of_ble_eq_true rfl
  | 2, _ => Nat.le_of_ble_eq_true rfl
  | 3, _ => Nat.le_of_ble_eq_true rfl
  | 4, _ => Nat.le_of_ble_eq_true rfl
  | 5, _ => Nat.le_of_ble_eq_true rfl
  | _ + 6, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 _))

theorem enc_lt (i r : Nat) (hi : i < 6) (hr : r < 6) : ProdOct.enc i r < 36 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (i * 6)) (le36 i hi)

/-- The cumulative row sums (first marginal) of a point of the product complex. -/
def cum1 (P : List Q) (i : Nat) : Q := sumR (fun i' => sumR (fun r => nthD P (ProdOct.enc i' r) zeroQ) 6) i

/-- The cumulative column sums (second marginal) of a point of the product complex. -/
def cum2 (P : List Q) (r : Nat) : Q := sumR (fun r' => sumR (fun i => nthD P (ProdOct.enc i r') zeroQ) 6) r

theorem oct6 (s : Simp) (h : s ∈ P1Oct.octK) : ∀ v, v ∈ s → v < 6 :=
  P1Oct.oct_vert s h

/-- **The cumulative row sums are the cumulative block sums of the first projection.** -/
theorem cum1_eq (s1 s2 : Simp) (h1 : s1 ∈ P1Oct.octK) (h2 : s2 ∈ P1Oct.octK) (pat : List Bool)
    (hp : pat ∈ StairC.pats (StairC.lenP s1) (StairC.lenP s2)) (t : List Q)
    (hl : (StairC.stairL s1 true pat 0).length ≤ (bary t).length) (i : Nat) (hi : i ≤ 6) :
    cum1 (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) i = cum (bary t) (cntLt (StairC.stairL s1 true pat 0) i) := by
  have ok := StairMono.ok_of s1 s2 h1 h2 pat hp
  have o3 := StairMono.band (StairMono.band (StairMono.band ok).1).1
  show sumR (fun i' => sumR (fun r => nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i' r) zeroQ) 6) i = _
  rw [sumR_congr (fun i' => sumR (fun r => nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i' r) zeroQ) 6)
    (fun i' => eqN (StairC.stairL s1 true pat 0) (bary t) i' (StairC.stairL s1 true pat 0).length) i
    (fun i' hi' => by
      have hi6 : i' < 6 := Nat.lt_of_lt_of_le hi' hi
      show sumR (fun r => nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i' r) zeroQ) 6
        = eqN (StairC.stairL s1 true pat 0) (bary t) i' (StairC.stairL s1 true pat 0).length
      rw [sumR_congr (fun r => nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i' r) zeroQ) (fun r => cptN (StairC.stairL s1 true pat 0) (StairC.stairL s2 false pat 0) (bary t) i' r
          (StairC.stairL s1 true pat 0).length) 6
        (fun r hr => StairEnc.kp_stair s1 s2 h1 h2 pat hp t i' r hr (enc_lt i' r hi6 hr))]
      exact cpt_row _ _ _ i' 6 _ (fun j _ => StairEnc.stair_w6 s2 (oct6 s2 h2) pat 0 j)),
    eq_cum, ltN_sumLt i _ _ hl]
  exact sum_prefix i _ (bary t) (StairMono.mono_of _ o3.1) hl

/-- **The cumulative column sums are the cumulative block sums of the second projection.** -/
theorem cum2_eq (s1 s2 : Simp) (h1 : s1 ∈ P1Oct.octK) (h2 : s2 ∈ P1Oct.octK) (pat : List Bool)
    (hp : pat ∈ StairC.pats (StairC.lenP s1) (StairC.lenP s2)) (t : List Q)
    (hl : (StairC.stairL s1 true pat 0).length ≤ (bary t).length) (r : Nat) (hr : r ≤ 6) :
    cum2 (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) r = cum (bary t) (cntLt (StairC.stairL s2 false pat 0) r) := by
  have ok := StairMono.ok_of s1 s2 h1 h2 pat hp
  have o1 := StairMono.band ok
  have o3 := StairMono.band (StairMono.band o1.1).1
  have hlw : (StairC.stairL s2 false pat 0).length = (StairC.stairL s1 true pat 0).length := Nat.eq_of_beq_eq_true o1.2
  have hl2 : (StairC.stairL s2 false pat 0).length ≤ (bary t).length := by
    rw [hlw]
    exact hl
  show sumR (fun r' => sumR (fun i => nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i r') zeroQ) 6) r = _
  rw [sumR_congr (fun r' => sumR (fun i => nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i r') zeroQ) 6)
    (fun r' => eqN (StairC.stairL s2 false pat 0) (bary t) r' (StairC.stairL s1 true pat 0).length) r
    (fun r' hr' => by
      have hr6 : r' < 6 := Nat.lt_of_lt_of_le hr' hr
      show sumR (fun i => nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i r') zeroQ) 6
        = eqN (StairC.stairL s2 false pat 0) (bary t) r' (StairC.stairL s1 true pat 0).length
      rw [sumR_congr (fun i => nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i r') zeroQ) (fun i => cptN (StairC.stairL s1 true pat 0) (StairC.stairL s2 false pat 0) (bary t) i r'
          (StairC.stairL s1 true pat 0).length) 6
        (fun i hi => StairEnc.kp_stair s1 s2 h1 h2 pat hp t i r' hr6 (enc_lt i r' hi hr6))]
      exact cpt_col _ _ _ r' 6 _ (fun j _ => stair_v6 s1 (oct6 s1 h1) pat 0 j)),
    eq_cum, ← hlw, ltN_sumLt r _ _ hl2]
  exact sum_prefix r _ (bary t) (StairMono.mono_of _ o3.2) hl2

/-- **A point of a staircase simplex is the overlap of the cumulative intervals of its two marginals.** -/
theorem stair_marg (s1 s2 : Simp) (h1 : s1 ∈ P1Oct.octK) (h2 : s2 ∈ P1Oct.octK) (pat : List Bool)
    (hp : pat ∈ StairC.pats (StairC.lenP s1) (StairC.lenP s2)) (t : List Q) (hu : NNW (bary t))
    (hl : (StairC.stairL s1 true pat 0).length ≤ (bary t).length) (i r : Nat) (hi : i < 6) (hr : r < 6) :
    nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i r) zeroQ
      = ovl (cum1 (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) i) (cum1 (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (i + 1))
          (cum2 (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) r) (cum2 (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (r + 1)) := by
  rw [StairMono.stair_coord s1 s2 h1 h2 pat hp t hu i r hr (enc_lt i r hi hr),
    cum1_eq s1 s2 h1 h2 pat hp t hl i (Nat.le_of_lt hi), cum1_eq s1 s2 h1 h2 pat hp t hl (i + 1) hi,
    cum2_eq s1 s2 h1 h2 pat hp t hl r (Nat.le_of_lt hr), cum2_eq s1 s2 h1 h2 pat hp t hl (r + 1) hr]

end StairMarg

#print axioms StairMarg.sumR
#print axioms StairMarg.sumR_congr
#print axioms StairMarg.sumR_zero
#print axioms StairMarg.sumR_add
#print axioms StairMarg.ne_of_lt'
#print axioms StairMarg.beq_ne'
#print axioms StairMarg.ind0
#print axioms StairMarg.ind1
#print axioms StairMarg.ind_lt
#print axioms StairMarg.eqN
#print axioms StairMarg.ltN
#print axioms StairMarg.cpt_row
#print axioms StairMarg.cpt_col
#print axioms StairMarg.eq_cum
#print axioms StairMarg.ltN_cons
#print axioms StairMarg.ltN_sumLt
#print axioms StairMarg.stair_v6
#print axioms StairMarg.le36
#print axioms StairMarg.enc_lt
#print axioms StairMarg.cum1
#print axioms StairMarg.cum2
#print axioms StairMarg.oct6
#print axioms StairMarg.cum1_eq
#print axioms StairMarg.cum2_eq
#print axioms StairMarg.stair_marg
