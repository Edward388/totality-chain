/-
  T330 piece 145. found/Pnp145 -- the ratio of the numbers of restrictions of consecutive
  sizes (proof complexity ladder, step 3: counting restrictions).

  cntR N l counts the injective restrictions with l pairs among the sequences of
  allSeq (N + 1) (N + 1). With l + m = N:
      cntR N (l + 1) * (l + 1) <= cntR N l * ((m + 1) * m).
  Each pair (rho', i) with rho' of size l + 1 and pigeon i matched in rho' goes to
  (rho, i, j) with rho = rho' with pigeon i freed (a restriction of size l), i free in rho and
  j = rho' i a free hole of rho; rho' agrees with rho extended by (i, j), and at most one
  sequence agrees with a given one (agree_le1). Proved: extF_ne, lsum_congr, bv_and,
  cnt_lsum, injB_of, freed, lift, ratio.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp144

namespace Found.Pnp145

open Found.Pnp65 (bv cntI anyI selN)
open Found.Pnp90 (allI allI_true allI_of)
open Found.Pnp96 (anyI_ex)
open Found.Pnp115 (lsum lsum_le lsum_zero_of beq_eq beq_self lt_succ_cases one_mul')
open Found.Pnp122 (lsum_swap one_le_lsum)
open Found.Pnp124 (allSeq allSeq_rng rng mem_rng mem_rng_of extF extF_at lsum_mul_r)
open Found.Pnp125 (blt_of_lt lt_of_blt)
open Found.Pnp133 (ne_of_beq_false)
open Found.Pnp140 (beq_ne)
open Found.Pnp142 (and_l and_r)
open Found.Pnp143 (agree_le1)
open Found.Pnp144 (mB msz injB freeH inR inR_ext injB_inj free_pig free_hole_le exists_agree cntI_drop)

def cntR (N l : Nat) : Nat := lsum (fun rho => bv (inR N l rho)) (allSeq (N + 1) (N + 1))
def agreeB (N : Nat) (f g : Nat -> Nat) : Bool := allI (fun x => Nat.beq (f x) (g x)) (N + 1)

theorem extF_ne (f : Nat -> Nat) (p v x : Nat) (h : Not (x = p)) : extF f p v x = f x := by
  show selN (Nat.beq x p) v (f x) = f x
  rw [beq_ne x p h]
  rfl

theorem lsum_congr {α : Type} (h h' : α -> Nat) (L : List α) (e : forall a, a ∈ L -> h a = h' a) : lsum h L = lsum h' L :=
  Nat.le_antisymm (lsum_le _ _ L (fun a ha => Nat.le_of_eq (e a ha))) (lsum_le _ _ L (fun a ha => Nat.le_of_eq (e a ha).symm))

theorem bv_and (a b : Bool) : bv (a && b) = bv a * bv b := by cases a <;> cases b <;> rfl

theorem cnt_lsum (g : Nat -> Bool) : forall n, cntI g n = lsum (fun i => bv (g i)) (rng n)
  | 0 => rfl
  | n + 1 => by
    show cntI g n + bv (g n) = bv (g n) + lsum (fun i => bv (g i)) (rng n)
    rw [cnt_lsum g n, Nat.add_comm]

theorem injB_of (N : Nat) (g : Nat -> Nat)
    (h : forall x x', x < N + 1 -> x' < N + 1 -> g x < N -> g x = g x' -> x = x') : injB N g = true :=
  allI_of _ (N + 1) (fun x hx => allI_of _ (N + 1) (fun x' hx' => by
    show (!(mB N g x && Nat.beq (g x) (g x') && !(Nat.beq x x'))) = true
    cases e1 : mB N g x with
    | false => rfl
    | true =>
      cases e2 : Nat.beq (g x) (g x') with
      | false => rfl
      | true =>
        rw [h x x' hx hx' (lt_of_blt _ _ e1) (beq_eq _ _ e2), beq_self]
        rfl))

/-- Freeing a matched pigeon of an injective restriction of size l + 1 gives one of size l. -/
theorem freed (N l : Nat) (r : Nat -> Nat) (hr : inR N (l + 1) r = true) (i : Nat) (hi : i < N + 1) (hm : mB N r i = true) :
    inR N l (extF r i N) = true := by
  have inj := injB_inj N r (and_l hr)
  have hs : msz N r = l + 1 := beq_eq _ _ (and_r hr)
  have ij : injB N (extF r i N) = true := injB_of N _ (fun x x' hx hx' hlt he => by
    cases Nat.decEq x i with
    | isTrue q => rw [q, extF_at] at hlt; exact absurd hlt (Nat.lt_irrefl N)
    | isFalse q =>
      rw [extF_ne r i N x q] at hlt he
      cases Nat.decEq x' i with
      | isTrue q' => rw [q', extF_at] at he; rw [he] at hlt; exact absurd hlt (Nat.lt_irrefl N)
      | isFalse q' => rw [extF_ne r i N x' q'] at he; exact inj x x' hx hx' hlt he)
  have d := cntI_drop (mB N r) (mB N (extF r i N)) i hm
    (by show Nat.blt (extF r i N i) N = false; rw [extF_at]; exact Found.Pnp111.blt_false_of_le (Nat.le_refl N))
    (fun x q => by show Nat.blt (r x) N = Nat.blt (extF r i N x) N; rw [extF_ne r i N x q]) (N + 1) hi
  have hs' : msz N (extF r i N) = l := by
    have t : msz N (extF r i N) + 1 = l + 1 := d.symm.trans hs
    exact Nat.succ.inj t
  show (injB N (extF r i N) && Nat.beq (msz N (extF r i N)) l) = true
  rw [ij, hs', beq_self]
  try rfl

/-- One pair (rho', i) is charged to (rho, i, j). -/
theorem lift (N l : Nat) (r : Nat -> Nat) (hrA : r ∈ allSeq (N + 1) (N + 1)) (i : Nat) (hi : i ∈ rng (N + 1)) :
    bv (inR N (l + 1) r && mB N r i) <=
      lsum (fun rho => lsum (fun j => bv ((inR N l rho && !(mB N rho i) && freeH N rho j) && agreeB N r (extF rho i j)))
        (rng N)) (allSeq (N + 1) (N + 1)) := by
  cases e : (inR N (l + 1) r && mB N r i) with
  | false => exact Nat.zero_le _
  | true =>
    have hr := and_l e
    have hm := and_r e
    have hi' := mem_rng _ _ hi
    have inj := injB_inj N r (and_l hr)
    have jN : r i < N := lt_of_blt _ _ hm
    cases exists_agree (N + 1) (extF r i N) (N + 1) (fun x hx => by
        cases Nat.decEq x i with
        | isTrue q => rw [q, extF_at]; exact Nat.lt_succ_self N
        | isFalse q => rw [extF_ne r i N x q]; exact allSeq_rng _ _ r hrA x hx) with
    | intro f hf =>
      have fr : inR N l f = true := (inR_ext N l f (extF r i N) hf.2).trans (freed N l r hr i hi' hm)
      have fi : f i = N := (hf.2 i hi').trans (extF_at r i N)
      have fx : forall x, x < N + 1 -> Not (x = i) -> f x = r x := fun x hx q =>
        (hf.2 x hx).trans (extF_ne r i N x q)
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
      show 1 <= bv ((inR N l f && !(mB N f i) && freeH N f (r i)) && agreeB N r (extF f i (r i)))
      rw [fr, nb, fh, ag]
      exact Nat.le_refl 1

/-- The ratio of consecutive restriction counts. -/
theorem ratio (N l m : Nat) (hlm : l + m = N) : cntR N (l + 1) * (l + 1) <= cntR N l * ((m + 1) * m) := by
  let A := allSeq (N + 1) (N + 1)
  let B : (Nat -> Nat) -> Nat -> Nat -> Bool := fun rho i j => inR N l rho && !(mB N rho i) && freeH N rho j
  let T : (Nat -> Nat) -> Nat -> (Nat -> Nat) -> Nat -> Nat := fun r i rho j => bv (B rho i j && agreeB N r (extF rho i j))
  have s1 : cntR N (l + 1) * (l + 1) <=
      lsum (fun r => lsum (fun i => lsum (fun rho => lsum (fun j => T r i rho j) (rng N)) A) (rng (N + 1))) A := by
    refine Nat.le_trans (Nat.le_of_eq (lsum_mul_r _ _ _).symm) (lsum_le _ _ A (fun r hr => ?_))
    refine Nat.le_trans ?_ (lsum_le _ _ _ (fun i hi => lift N l r hr i hi))
    rw [<- cnt_lsum]
    cases e : inR N (l + 1) r with
    | false => exact Nat.le_trans (Nat.le_of_eq (Found.Pnp97.zero_mul' (l + 1))) (Nat.zero_le _)
    | true =>
      have hs : msz N r = l + 1 := beq_eq _ _ (and_r e)
      show 1 * (l + 1) <= cntI (fun i => true && mB N r i) (N + 1)
      rw [one_mul', <- hs]
      exact Nat.le_refl _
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
      lsum (fun rho => bv (inR N l rho) * ((m + 1) * m)) A := by
    refine lsum_le _ _ A (fun rho _ => ?_)
    cases e : inR N l rho with
    | false =>
      refine Nat.le_trans (Nat.le_of_eq (lsum_zero_of (fun i => lsum (fun j => bv (B rho i j)) (rng N)) (rng (N + 1))
        (fun i _ => lsum_zero_of (fun j => bv (B rho i j)) (rng N) (fun j _ => ?_)))) (Nat.zero_le _)
      show bv (inR N l rho && !(mB N rho i) && freeH N rho j) = 0
      rw [e]
      try rfl
    | true =>
      have t : lsum (fun i => lsum (fun j => bv (B rho i j)) (rng N)) (rng (N + 1)) =
          lsum (fun i => bv (!(mB N rho i)) * cntI (freeH N rho) N) (rng (N + 1)) :=
        lsum_congr _ _ _ (fun i _ => by
          rw [cnt_lsum (freeH N rho) N, Found.Pnp115.mul_lsum]
          exact lsum_congr _ _ _ (fun j _ => by
            show bv (inR N l rho && !(mB N rho i) && freeH N rho j) = bv (!(mB N rho i)) * bv (freeH N rho j)
            rw [e, bv_and]
            rfl))
      rw [t, lsum_mul_r, <- cnt_lsum, free_pig N l m hlm rho e]
      show (m + 1) * cntI (freeH N rho) N <= 1 * ((m + 1) * m)
      rw [one_mul']
      exact Found.Pnp99.mul_le_l' (free_hole_le N l m hlm rho e) (m + 1)
  exact Nat.le_trans s1 (Nat.le_trans (Nat.le_of_eq s2) (Nat.le_trans s3 (Nat.le_trans s4
    (Nat.le_of_eq (lsum_mul_r _ _ _)))))

end Found.Pnp145

#print axioms Found.Pnp145.extF_ne
#print axioms Found.Pnp145.lsum_congr
#print axioms Found.Pnp145.bv_and
#print axioms Found.Pnp145.cnt_lsum
#print axioms Found.Pnp145.injB_of
#print axioms Found.Pnp145.freed
#print axioms Found.Pnp145.lift
#print axioms Found.Pnp145.ratio
