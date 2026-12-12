/-
  T330 piece 156. found/Pnp156 -- counting restrictions that extend a fixed base restriction
  (proof complexity ladder, step 3: bounded-depth Frege, the layer induction).

  extB N b rho: rho agrees with b on every pigeon matched by b. inRx N b l rho: rho is an
  injective restriction with l pairs extending b; cntRx N b l counts them in allSeq. With
  l + m = N and msz N b + q = l + 1:
      cntRx N b (l + 1) * q <= cntRx N b l * ((m + 1) * m)                     (ratioX).
  A restriction rho' of size l + 1 extending b has at least q pigeons matched in rho' but not
  in b (cnt_new); freeing one of them gives a restriction of size l that still extends b
  (liftX). Tools: extB_get, extB_of, cnt_split, cntI_ext.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp155

namespace Found.Pnp156

open Found.Pnp65 (bv cntI anyI)
open Found.Pnp90 (allI allI_true allI_of)
open Found.Pnp115 (lsum lsum_le lsum_zero_of beq_eq beq_self one_mul')
open Found.Pnp122 (lsum_swap one_le_lsum)
open Found.Pnp124 (allSeq allSeq_rng rng mem_rng mem_rng_of extF extF_at lsum_mul_r)
open Found.Pnp125 (lt_of_blt)
open Found.Pnp142 (and_l and_r)
open Found.Pnp143 (agree_le1)
open Found.Pnp144 (mB msz injB freeH inR inR_ext injB_inj free_pig free_hole_le exists_agree)
open Found.Pnp145 (cntR agreeB extF_ne lsum_congr bv_and cnt_lsum freed)
open Found.Pnp149 (add_cancel_l)

def extB (N : Nat) (b rho : Nat -> Nat) : Bool := allI (fun x => !(mB N b x) || Nat.beq (rho x) (b x)) (N + 1)
def inRx (N : Nat) (b : Nat -> Nat) (l : Nat) (rho : Nat -> Nat) : Bool := inR N l rho && extB N b rho
def cntRx (N : Nat) (b : Nat -> Nat) (l : Nat) : Nat := lsum (fun rho => bv (inRx N b l rho)) (allSeq (N + 1) (N + 1))

theorem extB_get (N : Nat) (b rho : Nat -> Nat) (h : extB N b rho = true) (x : Nat) (hx : x < N + 1)
    (hb : mB N b x = true) : rho x = b x := by
  have t := allI_true _ (N + 1) h x hx
  rw [hb] at t
  exact beq_eq _ _ t

theorem extB_of (N : Nat) (b rho : Nat -> Nat) (h : forall x, x < N + 1 -> mB N b x = true -> rho x = b x) :
    extB N b rho = true :=
  allI_of _ (N + 1) (fun x hx => by
    show (!(mB N b x) || Nat.beq (rho x) (b x)) = true
    cases e : mB N b x with
    | false => rfl
    | true => rw [h x hx e, beq_self]; rfl)

theorem cnt_split (g h : Nat -> Bool) : forall n,
    cntI (fun i => g i && h i) n + cntI (fun i => g i && !(h i)) n = cntI g n
  | 0 => rfl
  | n + 1 => by
    show (cntI (fun i => g i && h i) n + bv (g n && h n)) + (cntI (fun i => g i && !(h i)) n + bv (g n && !(h n))) =
      cntI g n + bv (g n)
    have e : bv (g n && h n) + bv (g n && !(h n)) = bv (g n) := by
      cases g n <;> cases h n <;> rfl
    rw [Nat.add_assoc, <- Nat.add_assoc (bv (g n && h n)), Nat.add_comm (bv (g n && h n)),
      Nat.add_assoc, e, <- Nat.add_assoc, cnt_split g h n]

theorem cntI_ext (g g' : Nat -> Bool) : forall n, (forall x, x < n -> g x = g' x) -> cntI g n = cntI g' n
  | 0, _ => rfl
  | n + 1, h => by
    show cntI g n + bv (g n) = cntI g' n + bv (g' n)
    rw [cntI_ext g g' n (fun x hx => h x (Nat.lt_succ_of_lt hx)), h n (Nat.lt_succ_self n)]

/-- The pigeons matched in r but not in the base b. -/
theorem cnt_new (N L : Nat) (b r : Nat -> Nat) (hr : inR N L r = true) (hx : extB N b r = true) :
    msz N b + cntI (fun i => mB N r i && !(mB N b i)) (N + 1) = L := by
  have hs : msz N r = L := beq_eq _ _ (and_r hr)
  have e1 : cntI (fun i => mB N r i && mB N b i) (N + 1) = msz N b :=
    cntI_ext _ _ (N + 1) (fun x hx' => by
      show (mB N r x && mB N b x) = mB N b x
      cases e : mB N b x with
      | false => cases mB N r x <;> rfl
      | true =>
        have t : mB N r x = true := by
          show Nat.blt (r x) N = true
          rw [extB_get N b r hx x hx' e]
          exact e
        rw [t]
        try rfl)
  rw [<- e1, cnt_split (mB N r) (mB N b) (N + 1)]
  exact hs

/-- One pair (rho', i), with i matched in rho' but not in b, is charged to (rho, i, j). -/
theorem liftX (N l : Nat) (b r : Nat -> Nat) (hrA : r ∈ allSeq (N + 1) (N + 1)) (i : Nat) (hi : i ∈ rng (N + 1)) :
    bv (inRx N b (l + 1) r && (mB N r i && !(mB N b i))) <=
      lsum (fun rho => lsum (fun j => bv ((inRx N b l rho && !(mB N rho i) && freeH N rho j) && agreeB N r (extF rho i j)))
        (rng N)) (allSeq (N + 1) (N + 1)) := by
  cases e : (inRx N b (l + 1) r && (mB N r i && !(mB N b i))) with
  | false => exact Nat.zero_le _
  | true =>
    have hr := and_l (and_l e)
    have hxt := and_r (and_l e)
    have hm := and_l (and_r e)
    have hnb : mB N b i = false := by
      have t := and_r (and_r e)
      cases e2 : mB N b i with
      | false => rfl
      | true => rw [e2] at t; exact Bool.noConfusion t
    have hi' := mem_rng _ _ hi
    have inj := injB_inj N r (and_l hr)
    have jN : r i < N := lt_of_blt _ _ hm
    cases exists_agree (N + 1) (extF r i N) (N + 1) (fun x hx => by
        cases Nat.decEq x i with
        | isTrue q => rw [q, extF_at]; exact Nat.lt_succ_self N
        | isFalse q => rw [extF_ne r i N x q]; exact allSeq_rng _ _ r hrA x hx) with
    | intro f hf =>
      have fr0 : inR N l f = true := (inR_ext N l f (extF r i N) hf.2).trans (freed N l r hr i hi' hm)
      have fi : f i = N := (hf.2 i hi').trans (extF_at r i N)
      have fx : forall x, x < N + 1 -> Not (x = i) -> f x = r x := fun x hx q =>
        (hf.2 x hx).trans (extF_ne r i N x q)
      have fe : extB N b f = true := extB_of N b f (fun x hx hb => by
        have q : Not (x = i) := fun q => by
          rw [q, hnb] at hb
          exact Bool.noConfusion hb
        rw [fx x hx q]
        exact extB_get N b r hxt x hx hb)
      have fr : inRx N b l f = true := by
        show (inR N l f && extB N b f) = true
        rw [fr0, fe]
        try rfl
      have nb : (!(mB N f i)) = true := by
        show (!(Nat.blt (f i) N)) = true
        rw [fi, Found.Pnp111.blt_false_of_le (Nat.le_refl N)]
        rfl
      have fh : freeH N f (r i) = true := by
        have hz : anyI (fun x => mB N f x && Nat.beq (f x) (r i)) (N + 1) = false :=
          Found.Pnp131.anyI_none _ (N + 1) (fun x hx => by
          cases Nat.decEq x i with
          | isTrue q =>
            show (Nat.blt (f x) N && Nat.beq (f x) (r i)) = false
            rw [q, fi, Found.Pnp111.blt_false_of_le (Nat.le_refl N)]
            rfl
          | isFalse q =>
            show (Nat.blt (f x) N && Nat.beq (f x) (r i)) = false
            rw [fx x hx q]
            cases e2 : Nat.beq (r x) (r i) with
            | false => cases Nat.blt (r x) N <;> rfl
            | true =>
              have ex : r x = r i := beq_eq _ _ e2
              have lx : r x < N := by rw [ex]; exact jN
              exact absurd (inj x i hx hi' lx ex) q)
        show (!(anyI (fun x => mB N f x && Nat.beq (f x) (r i)) (N + 1))) = true
        rw [hz]
        try rfl
      have ag : agreeB N r (extF f i (r i)) = true := allI_of _ (N + 1) (fun x hx => by
        show Nat.beq (r x) (extF f i (r i) x) = true
        cases Nat.decEq x i with
        | isTrue q => rw [q, extF_at, beq_self]
        | isFalse q => rw [extF_ne f i (r i) x q, fx x hx q, beq_self])
      refine one_le_lsum _ _ f hf.1 (one_le_lsum _ _ (r i) (mem_rng_of _ _ jN) ?_)
      show 1 <= bv ((inRx N b l f && !(mB N f i) && freeH N f (r i)) && agreeB N r (extF f i (r i)))
      rw [fr, nb, fh, ag]
      exact Nat.le_refl 1

/-- The ratio of consecutive counts of extensions of b. -/
theorem ratioX (N l m q : Nat) (b : Nat -> Nat) (hlm : l + m = N) (hq : msz N b + q = l + 1) :
    cntRx N b (l + 1) * q <= cntRx N b l * ((m + 1) * m) := by
  let A := allSeq (N + 1) (N + 1)
  let B : (Nat -> Nat) -> Nat -> Nat -> Bool := fun rho i j => inRx N b l rho && !(mB N rho i) && freeH N rho j
  let T : (Nat -> Nat) -> Nat -> (Nat -> Nat) -> Nat -> Nat := fun r i rho j => bv (B rho i j && agreeB N r (extF rho i j))
  have s1 : cntRx N b (l + 1) * q <=
      lsum (fun r => lsum (fun i => lsum (fun rho => lsum (fun j => T r i rho j) (rng N)) A) (rng (N + 1))) A := by
    refine Nat.le_trans (Nat.le_of_eq (lsum_mul_r _ _ _).symm) (lsum_le _ _ A (fun r hr => ?_))
    refine Nat.le_trans ?_ (lsum_le _ _ _ (fun i hi => liftX N l b r hr i hi))
    rw [<- cnt_lsum]
    cases e : inRx N b (l + 1) r with
    | false => exact Nat.le_trans (Nat.le_of_eq (Found.Pnp97.zero_mul' q)) (Nat.zero_le _)
    | true =>
      have c := cnt_new N (l + 1) b r (and_l e) (and_r e)
      show 1 * q <= cntI (fun i => mB N r i && !(mB N b i)) (N + 1)
      rw [one_mul']
      exact add_cancel_l (msz N b) q _ (Nat.le_of_eq (hq.trans c.symm))
  have s2 : lsum (fun r => lsum (fun i => lsum (fun rho => lsum (fun j => T r i rho j) (rng N)) A) (rng (N + 1))) A =
      lsum (fun rho => lsum (fun i => lsum (fun j => lsum (fun r => T r i rho j) A) (rng N)) (rng (N + 1))) A := by
    refine (lsum_swap (fun r i => lsum (fun rho => lsum (fun j => T r i rho j) (rng N)) A) (rng (N + 1)) A).trans ?_
    refine (lsum_congr (fun i => lsum (fun r => lsum (fun rho => lsum (fun j => T r i rho j) (rng N)) A) A)
      (fun i => lsum (fun rho => lsum (fun j => lsum (fun r => T r i rho j) A) (rng N)) A) (rng (N + 1))
      (fun i _ => (lsum_swap (fun r rho => lsum (fun j => T r i rho j) (rng N)) A A).trans
        (lsum_congr _ _ A (fun rho _ => lsum_swap (fun r j => T r i rho j) (rng N) A)))).trans ?_
    exact lsum_swap (fun i rho => lsum (fun j => lsum (fun r => T r i rho j) A) (rng N)) A (rng (N + 1))
  have s3 : lsum (fun rho => lsum (fun i => lsum (fun j => lsum (fun r => T r i rho j) A) (rng N)) (rng (N + 1))) A <=
      lsum (fun rho => lsum (fun i => lsum (fun j => bv (B rho i j)) (rng N)) (rng (N + 1))) A :=
    lsum_le _ _ A (fun rho _ => lsum_le _ _ _ (fun i _ => lsum_le _ _ _ (fun j _ => by
      show lsum (fun r => bv (B rho i j && agreeB N r (extF rho i j))) A <= bv (B rho i j)
      cases B rho i j with
      | false => exact Nat.le_of_eq (lsum_zero_of _ A (fun _ _ => rfl))
      | true => exact agree_le1 (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) (extF rho i j) (N + 1))))
  have s4 : lsum (fun rho => lsum (fun i => lsum (fun j => bv (B rho i j)) (rng N)) (rng (N + 1))) A <=
      lsum (fun rho => bv (inRx N b l rho) * ((m + 1) * m)) A := by
    refine lsum_le _ _ A (fun rho _ => ?_)
    cases e : inRx N b l rho with
    | false =>
      refine Nat.le_trans (Nat.le_of_eq (lsum_zero_of (fun i => lsum (fun j => bv (B rho i j)) (rng N)) (rng (N + 1))
        (fun i _ => lsum_zero_of (fun j => bv (B rho i j)) (rng N) (fun j _ => ?_)))) (Nat.zero_le _)
      show bv (inRx N b l rho && !(mB N rho i) && freeH N rho j) = 0
      rw [e]
      try rfl
    | true =>
      have e0 : inR N l rho = true := and_l e
      have t : lsum (fun i => lsum (fun j => bv (B rho i j)) (rng N)) (rng (N + 1)) =
          lsum (fun i => bv (!(mB N rho i)) * cntI (freeH N rho) N) (rng (N + 1)) :=
        lsum_congr _ _ _ (fun i _ => by
          rw [cnt_lsum (freeH N rho) N, Found.Pnp115.mul_lsum]
          exact lsum_congr _ _ _ (fun j _ => by
            show bv (inRx N b l rho && !(mB N rho i) && freeH N rho j) = bv (!(mB N rho i)) * bv (freeH N rho j)
            rw [e, bv_and]
            rfl))
      rw [t, lsum_mul_r, <- cnt_lsum, free_pig N l m hlm rho e0]
      show (m + 1) * cntI (freeH N rho) N <= 1 * ((m + 1) * m)
      rw [one_mul']
      exact Found.Pnp99.mul_le_l' (free_hole_le N l m hlm rho e0) (m + 1)
  exact Nat.le_trans s1 (Nat.le_trans (Nat.le_of_eq s2) (Nat.le_trans s3 (Nat.le_trans s4
    (Nat.le_of_eq (lsum_mul_r _ _ _)))))

end Found.Pnp156

#print axioms Found.Pnp156.extB_get
#print axioms Found.Pnp156.extB_of
#print axioms Found.Pnp156.cnt_split
#print axioms Found.Pnp156.cntI_ext
#print axioms Found.Pnp156.cnt_new
#print axioms Found.Pnp156.liftX
#print axioms Found.Pnp156.ratioX
