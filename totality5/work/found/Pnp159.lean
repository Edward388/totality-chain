/-
  T330 piece 159. found/Pnp159 -- one layer of the layer induction: a single restriction
  extending the base b that is good for every DNF of a list (proof complexity ladder, step 3).

  ext_exists: an injective restriction b with l0 pairs (in allSeq) has extensions with l0 + d
  pairs in allSeq whenever l0 + d <= N (a free pigeon and a free hole are always there:
  pig_free, hole_free), so cntRx N b (l0 + d) >= 1 (cntRx_pos).
  good_exists: with l + m = N, msz N b + q = l + 1, (m + 1) m <= q, 1 <= q, a list Fs of
  matching DNFs (terms of length <= w on the board) and
      |Fs| * ((m + 1) * (((m + 1) m)^t * |codeM w 2t| * |codeA (2w + 2m + 1) 2t|)) < q^t,
  some rho in allSeq extends b with l pairs and has badB N (2t) F rho = false for every F in
  Fs (union bound over Fs using switch_probX, then a Boolean search over allSeq).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp158

namespace Found.Pnp159

open Found.Pnp65 (bv cntI anyI selN)
open Found.Pnp99 (mul_assoc')
open Found.Pnp115 (lsum lsum_le lsum_const_le beq_eq beq_self anyL Pw)
open Found.Pnp116 (anyL_ex)
open Found.Pnp120 (mapL)
open Found.Pnp122 (lsum_swap one_le_lsum anyL_false_all)
open Found.Pnp124 (allSeq allSeq_rng rng mem_rng mem_rng_of rng_dist len_rng len_mapL extF extF_at lsum_mul_r)
open Found.Pnp125 (lt_of_blt)
open Found.Pnp126 (pigeon)
open Found.Pnp127 (mem_mapL_inv)
open Found.Pnp133 (Compat)
open Found.Pnp142 (and_l and_r)
open Found.Pnp144 (mB msz freeH inR inR_ext free_pig exists_agree dist_mapL)
open Found.Pnp145 (extF_ne)
open Found.Pnp149 (ex_add)
open Found.Pnp151 (codeM codeA)
open Found.Pnp152 (upd_in)
open Found.Pnp154 (badB)
open Found.Pnp156 (extB inRx cntRx extB_get extB_of)
open Found.Pnp158 (switch_probX)

theorem cnt_pos_ex (g : Nat -> Bool) : forall n, 1 <= cntI g n -> Exists fun x => x < n /\ g x = true
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | n + 1, h => by
    cases e : g n with
    | true => exact Exists.intro n (And.intro (Nat.lt_succ_self n) e)
    | false =>
      have h' : 1 <= cntI g n := by
        have t : cntI g (n + 1) = cntI g n + bv (g n) := rfl
        rw [t, e] at h
        exact h
      have ⟨x, hx⟩ := cnt_pos_ex g n h'
      exact Exists.intro x (And.intro (Nat.lt_succ_of_lt hx.1) hx.2)

def srch (g : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => selN (anyI g n) (srch g n) n

theorem srch_spec (g : Nat -> Bool) : forall n, anyI g n = true -> srch g n < n /\ g (srch g n) = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    cases e : anyI g n with
    | true =>
      have ih := srch_spec g n e
      have t : srch g (n + 1) = srch g n := by
        show selN (anyI g n) (srch g n) n = srch g n
        rw [e]
        rfl
      rw [t]
      exact And.intro (Nat.lt_succ_of_lt ih.1) ih.2
    | false =>
      have t : srch g (n + 1) = n := by
        show selN (anyI g n) (srch g n) n = n
        rw [e]
        rfl
      have h' : (anyI g n || g n) = true := h
      rw [e] at h'
      rw [t]
      exact And.intro (Nat.lt_succ_self n) h'

theorem anyI_all_false (g : Nat -> Bool) : forall n, anyI g n = false -> forall x, x < n -> g x = false
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | n + 1, h, x, hx => by
    have h' : (anyI g n || g n) = false := h
    cases e : anyI g n with
    | true => rw [e] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e] at h'
      cases Found.Pnp115.lt_succ_cases hx with
      | inl l => exact anyI_all_false g n e x l
      | inr q => rw [q]; exact h'

/-- An injective restriction with fewer than N pairs leaves a hole free. -/
theorem hole_free (N l : Nat) (rho : Nat -> Nat) (hR : inR N l rho = true) (hl : l < N) :
    Exists fun j => j < N /\ freeH N rho j = true := by
  cases e : anyI (freeH N rho) N with
  | true =>
    have s := srch_spec (freeH N rho) N e
    exact Exists.intro _ s
  | false =>
    have used : forall j, j < N -> anyI (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1) = true := fun j hj => by
      have f := anyI_all_false (freeH N rho) N e j hj
      have f' : (!(anyI (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1))) = false := f
      cases e2 : anyI (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1) with
      | true => rfl
      | false => rw [e2] at f'; exact Bool.noConfusion f'
    let pre : Nat -> Nat := fun j => srch (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1)
    have hpre : forall j, j < N -> pre j < N + 1 /\ mB N rho (pre j) = true /\ rho (pre j) = j := fun j hj => by
      have s := srch_spec (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1) (used j hj)
      exact And.intro s.1 (And.intro (and_l s.2) (beq_eq _ _ (and_r s.2)))
    have T_dist : Found.Pnp123.Dist (mapL pre (rng N)) := dist_mapL pre (rng N) (rng_dist N) (fun a c ha hc q =>
      (hpre a (mem_rng _ _ ha)).2.2.symm.trans ((congrArg rho q).trans (hpre c (mem_rng _ _ hc)).2.2))
    have pg := pigeon (mB N rho) (N + 1) (mapL pre (rng N)) T_dist (fun v hv => by
      have ⟨a, ha⟩ := mem_mapL_inv pre v (rng N) hv
      rw [ha.2]
      exact And.intro (hpre a (mem_rng _ _ ha.1)).1 (hpre a (mem_rng _ _ ha.1)).2.1)
    rw [len_mapL, len_rng] at pg
    have hs : msz N rho = l := beq_eq _ _ (and_r hR)
    have pg' : N <= l := Nat.le_trans pg (Nat.le_of_eq hs)
    exact absurd (Nat.lt_of_le_of_lt pg' hl) (Nat.lt_irrefl N)

/-- An injective restriction with at most N pairs leaves a pigeon free. -/
theorem pig_free (N l : Nat) (rho : Nat -> Nat) (hR : inR N l rho = true) (hl : l <= N) :
    Exists fun i => i < N + 1 /\ mB N rho i = false := by
  have ⟨m, hm⟩ := ex_add l N hl
  have c := free_pig N l m (hm.trans (Nat.add_comm m l)).symm rho hR
  have ⟨x, hx⟩ := cnt_pos_ex (fun i => !(mB N rho i)) (N + 1) (by rw [c]; exact Nat.succ_le_succ (Nat.zero_le m))
  refine Exists.intro x (And.intro hx.1 ?_)
  have t := hx.2
  cases e : mB N rho x with
  | false => rfl
  | true => rw [e] at t; exact Bool.noConfusion t

/-- One more pair. -/
theorem ext_step (N l : Nat) (b rho : Nat -> Nat) (hA : rho ∈ allSeq (N + 1) (N + 1)) (h : inRx N b l rho = true)
    (hl : l < N) : Exists fun rho' => rho' ∈ allSeq (N + 1) (N + 1) /\ inRx N b (l + 1) rho' = true := by
  have hR : inR N l rho = true := and_l h
  have hx : extB N b rho = true := and_r h
  have ⟨i, hi⟩ := pig_free N l rho hR (Nat.le_of_lt hl)
  have ⟨j, hj⟩ := hole_free N l rho hR hl
  have hin : inR N (l + 1) (extF rho i j) = true :=
    upd_in N l rho hR [(i, j)] (fun c hc => by
      cases hc with
      | head => exact And.intro hi.1 (And.intro hj.1 (And.intro hi.2 hj.2))
      | tail _ h2 => exact nomatch h2)
      (And.intro (fun _ h2 => nomatch h2) True.intro) (And.intro (fun _ h2 => nomatch h2) True.intro)
  have ⟨g, hgA, hag⟩ := exists_agree (N + 1) (extF rho i j) (N + 1) (fun x hx' => by
    cases Nat.decEq x i with
    | isTrue q => rw [q, extF_at]; exact Nat.lt_succ_of_lt hj.1
    | isFalse q => rw [extF_ne rho i j x q]; exact allSeq_rng _ _ rho hA x hx')
  have gR : inR N (l + 1) g = true := (inR_ext N (l + 1) g (extF rho i j) hag).trans hin
  have gx : extB N b g = true := extB_of N b g (fun x hx' hb => by
    have rx : rho x = b x := extB_get N b rho hx x hx' hb
    have q : Not (x = i) := fun q => by
      have mx : mB N rho x = true := by
        show Nat.blt (rho x) N = true
        rw [rx]
        exact hb
      rw [q, hi.2] at mx
      exact Bool.noConfusion mx
    rw [hag x hx', extF_ne rho i j x q]
    exact rx)
  refine Exists.intro g (And.intro hgA ?_)
  show (inR N (l + 1) g && extB N b g) = true
  rw [gR, gx]
  try rfl

theorem ext_exists (N l0 : Nat) (b : Nat -> Nat) (hbA : b ∈ allSeq (N + 1) (N + 1)) (hb : inR N l0 b = true) :
    forall d, l0 + d <= N -> Exists fun rho => rho ∈ allSeq (N + 1) (N + 1) /\ inRx N b (l0 + d) rho = true
  | 0, _ => by
    refine Exists.intro b (And.intro hbA ?_)
    show (inR N l0 b && extB N b b) = true
    rw [hb, extB_of N b b (fun _ _ _ => rfl)]
    try rfl
  | d + 1, h => by
    have ⟨rho, hr⟩ := ext_exists N l0 b hbA hb d (Nat.le_of_succ_le h)
    exact ext_step N (l0 + d) b rho hr.1 hr.2 h

theorem cntRx_pos (N l0 d : Nat) (b : Nat -> Nat) (hbA : b ∈ allSeq (N + 1) (N + 1)) (hb : inR N l0 b = true)
    (h : l0 + d <= N) : 1 <= cntRx N b (l0 + d) := by
  have ⟨rho, hr⟩ := ext_exists N l0 b hbA hb d h
  refine one_le_lsum _ _ rho hr.1 ?_
  show 1 <= bv (inRx N b (l0 + d) rho)
  rw [hr.2]
  exact Nat.le_refl 1

theorem lcomm (a b c : Nat) : a * (b * c) = b * (a * c) :=
  (mul_assoc' a b c).symm.trans ((congrArg (fun z => z * c) (Nat.mul_comm a b)).trans (mul_assoc' b a c))

theorem lt_mul_pos (C Z Q : Nat) (hC : 1 <= C) (h : Z < Q) : C * Z < C * Q := by
  have ⟨C', hC'⟩ := ex_add 1 C hC
  rw [hC', Nat.succ_mul, Nat.succ_mul]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left C' (Nat.le_of_lt h)) Z)
    (Nat.add_lt_add_left h _)

/-- One layer: a restriction extending b that is good for every DNF of Fs. -/
theorem good_exists (N l m w t q : Nat) (b : Nat -> Nat) (hlm : l + m = N) (hq : msz N b + q = l + 1)
    (hD : (m + 1) * m <= q) (hq1 : 1 <= q) (Fs : List (List (List (Nat × Nat))))
    (hF : forall F, F ∈ Fs ->
      (forall t, t ∈ F -> Compat t t /\ Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w) /\
      (forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N))
    (hC : 1 <= cntRx N b l)
    (hsmall : Fs.length * ((m + 1) * (((m + 1) * m) ^ t *
      ((codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length))) < q ^ t) :
    Exists fun rho => rho ∈ allSeq (N + 1) (N + 1) /\ inRx N b l rho = true /\
      forall F, F ∈ Fs -> badB N (t + t) F rho = false := by
  let A := allSeq (N + 1) (N + 1)
  let I := (codeM w (t + t)).length * (codeA (w + w + (m + 1 + m)) (t + t)).length
  let X := ((m + 1) * m) ^ t
  let bad : List (List (Nat × Nat)) -> Nat := fun F => lsum (fun rho => bv (inRx N b l rho && badB N (t + t) F rho)) A
  have hs : lsum bad Fs * q ^ t <= Fs.length * ((m + 1) * (cntRx N b l * X * I)) := by
    rw [<- lsum_mul_r]
    exact lsum_const_le _ _ Fs (fun F hF' =>
      switch_probX N l m w t q b hlm hq hD hq1 F (hF F hF').1 (hF F hF').2)
  have eq : Fs.length * ((m + 1) * (cntRx N b l * X * I)) = cntRx N b l * (Fs.length * ((m + 1) * (X * I))) :=
    (congrArg (fun z => Fs.length * ((m + 1) * z)) (mul_assoc' _ _ _)).trans
      ((congrArg (fun z => Fs.length * z) (lcomm _ _ _)).trans (lcomm _ _ _))
  let good : (Nat -> Nat) -> Bool := fun rho => inRx N b l rho && !(anyL (fun F => badB N (t + t) F rho) Fs)
  cases e : anyL good A with
  | true =>
    have ⟨rho, hr⟩ := anyL_ex good A e
    have g1 : inRx N b l rho = true := and_l hr.2
    have g2 : (!(anyL (fun F => badB N (t + t) F rho) Fs)) = true := and_r hr.2
    have g3 : anyL (fun F => badB N (t + t) F rho) Fs = false := by
      cases e3 : anyL (fun F => badB N (t + t) F rho) Fs with
      | false => rfl
      | true => rw [e3] at g2; exact Bool.noConfusion g2
    exact Exists.intro rho (And.intro hr.1 (And.intro g1 (fun F hF' => anyL_false_all _ Fs g3 F hF')))
  | false =>
    have pt : forall rho, rho ∈ A -> bv (inRx N b l rho) <=
        lsum (fun F => bv (inRx N b l rho && badB N (t + t) F rho)) Fs := fun rho hr => by
      have g0 : good rho = false := anyL_false_all good A e rho hr
      cases ei : inRx N b l rho with
      | false => exact Nat.zero_le _
      | true =>
        have g0' : (inRx N b l rho && !(anyL (fun F => badB N (t + t) F rho) Fs)) = false := g0
        rw [ei] at g0'
        cases ea : anyL (fun F => badB N (t + t) F rho) Fs with
        | false => rw [ea] at g0'; exact Bool.noConfusion g0'
        | true =>
          have ⟨F, hF'⟩ := anyL_ex _ Fs ea
          refine one_le_lsum _ Fs F hF'.1 ?_
          show 1 <= bv (true && badB N (t + t) F rho)
          rw [hF'.2]
          exact Nat.le_refl 1
    have c1 : cntRx N b l <= lsum bad Fs :=
      Nat.le_trans (lsum_le _ _ A pt) (Nat.le_of_eq (lsum_swap (fun rho F => bv (inRx N b l rho && badB N (t + t) F rho)) Fs A))
    have c2 : cntRx N b l * q ^ t <= cntRx N b l * (Fs.length * ((m + 1) * (X * I))) :=
      Nat.le_trans (Nat.mul_le_mul_right _ c1) (Nat.le_trans hs (Nat.le_of_eq eq))
    exact absurd (Nat.lt_of_le_of_lt c2 (lt_mul_pos _ _ _ hC hsmall)) (Nat.lt_irrefl _)

end Found.Pnp159

#print axioms Found.Pnp159.cnt_pos_ex
#print axioms Found.Pnp159.srch_spec
#print axioms Found.Pnp159.anyI_all_false
#print axioms Found.Pnp159.hole_free
#print axioms Found.Pnp159.pig_free
#print axioms Found.Pnp159.ext_step
#print axioms Found.Pnp159.ext_exists
#print axioms Found.Pnp159.cntRx_pos
#print axioms Found.Pnp159.lcomm
#print axioms Found.Pnp159.lt_mul_pos
#print axioms Found.Pnp159.good_exists
