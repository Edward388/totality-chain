/-
  bsd/SqCount.lean — T39 cycle 65: the number of square roots, #{y < p : y² ≡ d} = legV(d) = 1 + (d|p).

  Lean 4 core plus ESChain (legV, eqI, sum_eqI, cntY tools) and QRChain (roots_le, legB_iff), adapting
  ESChain.cnt_sq (which counts y² + y ≡ c) to the pure square. p = h + h + 1 an odd prime.
    sq_zero      y < p, y² ≡ 0 ⇒ y = 0
    poly_root2   y² ≡ d ⇒ y is a root of X² + (p − d)
    partner2     y0 + y1 = p, y0² ≡ d ⇒ y1² ≡ d
    sq_count     Σ_{y<p} [y² ≡ d] = legV(d)
-/
import ESChain

namespace SqCount
open FTAChain FrobChain QRChain ESChain

def sqCnt (p d : Nat) : Nat := sumTo p (fun y => b2n (Nat.beq (rem p (y * y)) (rem p d)))

theorem sq_zero (h y : Nat) (hp : Pr (h + h + 1)) (hy : y < h + h + 1)
    (e : rem (h + h + 1) (y * y) = 0) : y = 0 := by
  have hdv : Dv (h + h + 1) y :=
    match euclid _ _ _ hp (dv_of_rem_zero _ _ e) with
    | Or.inl d => d
    | Or.inr d => d
  match y, hdv with
  | 0, _ => rfl
  | k + 1, d => exact absurd d (fun d' => not_dv_of_lt _ _ (Nat.zero_lt_succ k) hy d')

theorem poly_root2 (h d y : Nat) (e : rem (h + h + 1) (y * y) = rem (h + h + 1) d) :
    rem (h + h + 1) (ev y [1, 0, (h + h + 1) - rem (h + h + 1) d]) = 0 := by
  show rem (h + h + 1) (1 * (1 * y * y) + (0 * (1 * y) + (((h + h + 1) - rem (h + h + 1) d) * 1 + 0))) = 0
  rw [Nat.one_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
  rw [rem_add_congr _ _ (rem (h + h + 1) d) _ (e.trans (rem_idem _ d).symm), Nat.add_zero ((h + h + 1) - rem (h + h + 1) d),
    add_sub_of_le' _ _ (Nat.le_of_lt (rem_lt' _ d))]
  exact rem_zero_of_dv _ _ (dv_refl _)

theorem at_most_two2 (h d y y0 y1 : Nat) (hp : Pr (h + h + 1))
    (hy : y < h + h + 1) (hy0 : y0 < h + h + 1) (hy1 : y1 < h + h + 1) (h01 : y0 ≠ y1)
    (e : rem (h + h + 1) (y * y) = rem (h + h + 1) d)
    (e0 : rem (h + h + 1) (y0 * y0) = rem (h + h + 1) d)
    (e1 : rem (h + h + 1) (y1 * y1) = rem (h + h + 1) d) : y = y0 ∨ y = y1 :=
  match Nat.decEq y y0, Nat.decEq y y1 with
  | isTrue a, _ => Or.inl a
  | _, isTrue b => Or.inr b
  | isFalse a, isFalse b => by
    have hle := roots_le (h + h) hp 1 [0, (h + h + 1) - rem (h + h + 1) d] [y, y0, y1]
      (not_dv_of_lt _ 1 Nat.zero_lt_one (Nat.succ_lt_succ (hh_pos h hp)))
      ⟨fun hm => match hm with
        | Or.inl x => a x
        | Or.inr (Or.inl x) => b x,
       fun hm => match hm with
        | Or.inl x => h01 x,
       fun hm => hm, True.intro⟩
      ⟨⟨hy, poly_root2 h d y e⟩, ⟨hy0, poly_root2 h d y0 e0⟩, ⟨hy1, poly_root2 h d y1 e1⟩, True.intro⟩
    exact absurd hle (Nat.not_succ_le_self 2)

theorem partner2 (h d y0 y1 : Nat) (hs : y0 + y1 = h + h + 1)
    (e0 : rem (h + h + 1) (y0 * y0) = rem (h + h + 1) d) :
    rem (h + h + 1) (y1 * y1) = rem (h + h + 1) d := by
  rw [← e0]
  apply rem_cancel_add (h + h) _ _ (y1 * y0)
  have a1 : y1 * y1 + y1 * y0 = y1 * (h + h + 1) := by rw [← hs, nleft_distrib, Nat.add_comm]
  have a2 : y0 * y0 + y1 * y0 = y0 * (h + h + 1) := by rw [← hs, nleft_distrib, nmul_comm y1 y0]
  rw [a1, a2, rem_zero_of_dv (h + h) (y1 * (h + h + 1)) ⟨y1, rfl⟩,
    rem_zero_of_dv (h + h) (y0 * (h + h + 1)) ⟨y0, rfl⟩]

/-- **Square roots**: #{y < p : y² ≡ d} = legV(d). -/
theorem sq_count (h d : Nat) (hp : Pr (h + h + 1)) :
    sqCnt (h + h + 1) d = legV (h + h + 1) d := by
  unfold sqCnt legV
  match Nat.decEq (rem (h + h + 1) d) 0 with
  | isTrue hd =>
    rw [ite_eq_left hd]
    rw [sum_ext _ _ (fun y => eqI y 0) (fun y hy => by
      rw [b2n_beq]
      match Nat.decEq (rem (h + h + 1) (y * y)) (rem (h + h + 1) d) with
      | isTrue e2 =>
        rw [ite_eq_left e2, show eqI y 0 = 1 from ite_eq_left (sq_zero h y hp hy (e2.trans hd))]
      | isFalse n2 =>
        rw [ite_eq_right n2, show eqI y 0 = 0 from
          ite_eq_right (fun e3 => n2 (by rw [e3, hd]; exact rem_of_lt _ _ (Nat.zero_lt_succ _)))])]
    exact sum_eqI 0 _ (Nat.zero_lt_succ _)
  | isFalse hd =>
    rw [ite_eq_right hd]
    cases hl : legB (h + h + 1) d with
    | false =>
      show _ = 0
      exact sum_zero _ _ (fun y _ => by
        rw [b2n_beq]
        exact ite_eq_right (fun e => Bool.noConfusion (hl.symm.trans ((legB_iff (h + h) d).mpr ⟨y, e⟩))))
    | true =>
      show _ = 2
      have ⟨z0, hz0⟩ := (legB_iff (h + h) _).mp hl
      let y0 := rem (h + h + 1) z0
      have hy0 : y0 < h + h + 1 := rem_lt' _ _
      have e0 : rem (h + h + 1) (y0 * y0) = rem (h + h + 1) d :=
        (rem_mul_congr2 _ _ _ _ _ (rem_idem _ z0) (rem_idem _ z0)).trans hz0
      have y0pos : y0 ≠ 0 := fun z => hd (by rw [← e0, z]; rfl)
      have ⟨y1, hy1s⟩ := Nat.le.dest (Nat.le_of_lt hy0)
      have hs : y0 + y1 = h + h + 1 := hy1s
      have hy1 : y1 < h + h + 1 := by
        cases hk : y0 with
        | zero => exact absurd hk y0pos
        | succ k =>
          rw [hk] at hs
          rw [← hs]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self y1) (by rw [Nat.succ_add]; exact Nat.succ_le_succ (Nat.le_add_left y1 k))
      have e1 := partner2 h d y0 y1 hs e0
      have h01 : y0 ≠ y1 := fun e => by
        rw [← e] at hs
        exact absurd (congrArg par hs) (by rw [par_double, par_p]; exact Bool.noConfusion)
      rw [sum_ext _ _ (fun y => eqI y y0 + eqI y y1) (fun y hy => by
        rw [b2n_beq]
        match Nat.decEq (rem (h + h + 1) (y * y)) (rem (h + h + 1) d) with
        | isTrue e2 =>
          rw [ite_eq_left e2]
          match at_most_two2 h d y y0 y1 hp hy hy0 hy1 h01 e2 e0 e1 with
          | Or.inl a =>
            rw [show eqI y y0 = 1 from ite_eq_left a,
              show eqI y y1 = 0 from ite_eq_right (fun b => h01 (a.symm.trans b))]
          | Or.inr b =>
            rw [show eqI y y0 = 0 from ite_eq_right (fun a => h01 (a.symm.trans b)),
              show eqI y y1 = 1 from ite_eq_left b]
        | isFalse n2 =>
          rw [ite_eq_right n2,
            show eqI y y0 = 0 from ite_eq_right (fun a => n2 (by rw [a]; exact e0)),
            show eqI y y1 = 0 from ite_eq_right (fun b => n2 (by rw [b]; exact e1))]),
        sum_add, sum_eqI y0 _ hy0, sum_eqI y1 _ hy1]

end SqCount

#print axioms SqCount.sq_zero
#print axioms SqCount.poly_root2
#print axioms SqCount.at_most_two2
#print axioms SqCount.partner2
#print axioms SqCount.sq_count
