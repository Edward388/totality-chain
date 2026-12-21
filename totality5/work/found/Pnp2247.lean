/-
  T330 piece 2247. found/Pnp2247 -- the gap theorem for the step windows of a machine tableau, with the
  table read through a low-degree polynomial (gap reduction, window 5 side, assembled).

  Two cube-zero tests by weighted sum-check (Pnp2240): the window family famG of the machine (Pnp2243,
  Pnp2245) in m = F + 3k variables, and the Boolean-value test Bt (Pnp2246) in F variables, F the address
  length. Completeness (step_complete_w, step_complete_b): for an assignment s satisfying the step
  condition, the reader is the multilinear extension of the computed table tbOf s, and the explicit honest
  prover is accepted in both tests at every weight and random string. Soundness (step_sound): for every
  polynomial P with DegLe d F such that the table tbQ read off evM F P does not follow the machine, one of
  the two tests accepts few (weight, random string) pairs, whatever the prover strategies. Which test is
  decided by finite search over the Boolean cube (allL, cube_t, cube_f): no excluded middle.
    * allL, allL_t, allL_f, cube_t, cube_f, mapv_congr, steps_tb, mono_w, step_complete_w, step_complete_b,
      step_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2246

namespace Found.Pnp2247

set_option autoImplicit false

open DetChain
open LibPoly (Dist)
open Found.Pnp8 (InL allBits allBits_complete allBits_len mapv)
open Found.Pnp9 (V nbV Steps)
open Found.Pnp237 (Mem)
open Found.Pnp2223 (Box nb_box)
open Found.Pnp2225 (embB)
open Found.Pnp2226 (mleR mle_bool)
open Found.Pnp2228 (PwNe)
open Found.Pnp2231 (accS acnt)
open Found.Pnp2233 (PerVar)
open Found.Pnp2234 (AllP mle_per per_mono)
open Found.Pnp2235 (per_comp)
open Found.Pnp2238 (honest)
open Found.Pnp2239 (tsum)
open Found.Pnp2240 (Wb gap_complete gap_sound)
open Found.Pnp2241 (satI)
open Found.Pnp2242 (tbOf tbOf_ok)
open Found.Pnp2243 (sgnI posI S win_yes win_no)
open Found.Pnp2244 (MP evM DegLe per_evM)
open Found.Pnp2245 (famG per_famG famG_cube per_famP)
open Found.Pnp2246 (Bt per_Bt tbQ tbQ_ok bt_mle)

/-- All members of a list of bit strings satisfy f (a Boolean). -/
def allL (f : List Bool -> Bool) : List (List Bool) -> Bool
  | [] => true
  | y :: l => f y && allL f l

theorem allL_t (f : List Bool -> Bool) : forall (l : List (List Bool)) (y : List Bool), allL f l = true -> InL y l -> f y = true
  | [], _, _, h => False.elim h
  | x :: l, y, h, hy => by
    have h' : (f x && allL f l) = true := h
    cases hy with
    | inl e => rw [e]; exact Found.Pnp2243.band_l h'
    | inr t => exact allL_t f l y (Found.Pnp2243.band_r h') t

theorem allL_f (f : List Bool -> Bool) : forall l : List (List Bool), allL f l = false ->
    Exists fun y => InL y l /\ f y = false
  | [], h => Bool.noConfusion h
  | x :: l, h => by
    cases hx : f x with
    | false => exact Exists.intro x (And.intro (Or.inl rfl) hx)
    | true =>
      have h' : (f x && allL f l) = false := h
      rw [hx] at h'
      have ⟨y, hy, hf⟩ := allL_f f l h'
      exact Exists.intro y (And.intro (Or.inr hy) hf)

theorem cube_t (f : List Bool -> Bool) (n : Nat) (h : allL f (allBits n) = true) (y : List Bool) (hy : y.length = n) :
    f y = true := by
  have c := allBits_complete y
  rw [hy] at c
  exact allL_t f _ y h c

theorem cube_f (f : List Bool -> Bool) (n : Nat) (h : allL f (allBits n) = false) :
    Exists fun y => y.length = n /\ f y = false := by
  have ⟨y, hy, hf⟩ := allL_f f _ h
  exact Exists.intro y (And.intro (allBits_len n y hy) hf)

theorem mapv_congr (f g : V -> Bool) : forall ys : List V, (forall v, Mem v ys -> f v = g v) -> mapv f ys = mapv g ys
  | [], _ => rfl
  | y :: ys, h => by
    show f y :: mapv f ys = g y :: mapv g ys
    rw [h y (Or.inl rfl), mapv_congr f g ys (fun v hv => h v (Or.inr hv))]

variable (delta : List Bool -> Nat -> Bool) (LT LW LK k W T : Nat)

/-- The computed table of an assignment following the machine follows the machine. -/
theorem steps_tb (hT : T < 2 ^ LT) (hW : W < 2 ^ LW) (hk : k <= 2 ^ LK) (s : V -> Bool) (hs : Steps s delta k W T) :
    Steps (S LT LW LK (tbOf LT LW s)) delta k W T := by
  have hbox : forall v : V, Box T W k v -> S LT LW LK (tbOf LT LW s) v = s v := fun v hv =>
    tbOf_ok LT LW LK s v (Nat.lt_of_le_of_lt hv.1 hT) (Nat.lt_of_le_of_lt hv.2.1 hW) (Nat.lt_of_lt_of_le hv.2.2 hk)
  intro t ht j hj b hb
  rw [hbox (t + 1, (j, b)) (And.intro ht (And.intro (Nat.le_of_lt hj) hb)),
    mapv_congr _ _ (nbV k W t j) (fun v hv => hbox v (nb_box T W k t j ht hj v hv))]
  exact hs t ht j hj b hb

theorem mono_w (c F d : Nat) : c * (1 + F) <= c * (1 + F * (d + 1)) := by
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  have h := Nat.mul_le_mul_left F (Nat.succ_le_succ (Nat.zero_le d))
  rw [Nat.mul_one] at h
  exact h

variable {R : Type} (K : CRing R)

/-- Completeness, window test. -/
theorem step_complete_w (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : Nat)
    (pts : List R) (hd : Dist pts)
    (hl : pts.length = 1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1)) + 1)
    (hT0 : 0 < T) (hW0 : 0 < W) (hk0 : 0 < k) (hT : T < 2 ^ LT) (hW : W < 2 ^ LW) (hk : k <= 2 ^ LK)
    (s : V -> Bool) (hs : Steps s delta k W T) (beta rs : List R) (hr : rs.length = LT + (LW + LK) + (k + (k + k))) :
    accS K deq (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k)))
      (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
        (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (k + (k + k) + 1)) beta)
      (honest K inv pts (LT + (LW + LK) + (k + (k + k)))
        (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
          (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (k + (k + k) + 1)) beta))
      K.zero rs = true := by
  have hper := per_mono K _ _ (mono_w (k + (k + k) + 1) (LT + (LW + LK)) d) _ _
    (per_famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (LT + (LW + LK)) (sgnI delta LT LW LK k W T)
      (posI LT LW LK k W T) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z)))
      (fun gs hg _ => per_comp K (LT + (LW + LK)) _ _ gs hg) (k + (k + k) + 1))
  refine gap_complete K hK h10 inv hinv deq hdeq _ _ _ hper pts hd hl ?_ beta rs hr
  intro y hy
  rw [famG_cube K _ _ _ _ _ (tbOf LT LW s) (fun z hz => mle_bool K _ _ z hz) y hy,
    win_yes delta LT LW LK k W T hT0 hW0 hk0 _ (steps_tb delta LT LW LK k W T hT hW hk s hs) y hy]
  rfl

/-- Completeness, Boolean-value test. -/
theorem step_complete_b (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : Nat) (hd1 : 1 <= d)
    (pts : List R) (hd : Dist pts) (hl : pts.length = 1 + (d + d) + 1) (F : Nat) (tb : List Bool -> Bool)
    (beta rs : List R) (hr : rs.length = F) :
    accS K deq (1 + (d + d)) F (Wb K (Bt K (mleR K F (fun z => embB K (tb z)))) beta)
      (honest K inv pts F (Wb K (Bt K (mleR K F (fun z => embB K (tb z)))) beta)) K.zero rs = true :=
  gap_complete K hK h10 inv hinv deq hdeq _ _ _
    (per_mono K _ _ (Nat.add_le_add hd1 hd1) _ _ (per_Bt K 1 F _ (mle_per K F _))) pts hd hl
    (fun z hz => bt_mle K F tb z hz) beta rs hr

/-- Soundness: if the table read off P does not follow the machine, one of the two tests accepts few pairs. -/
theorem step_sound (hK : NoZD K) (h10 : Not (K.one = K.zero))
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hd : PwNe els) (d : Nat)
    (hT : T <= 2 ^ LT) (hW : W <= 2 ^ LW) (hk : k <= 2 ^ LK)
    (P : MP R (LT + (LW + LK))) (hP : DegLe (R := R) d (LT + (LW + LK)) P)
    (hno : Steps (S LT LW LK (tbQ K deq (evM K (LT + (LW + LK)) P))) delta k W T -> False)
    (Pw Pb : List R -> List R -> List R) :
    tsum els (LT + (LW + LK)) (fun beta => acnt els (LT + (LW + LK))
        (accS K deq (1 + (d + d)) (LT + (LW + LK)) (Wb K (Bt K (evM K (LT + (LW + LK)) P)) beta) (Pb beta) K.zero)) * els.length <=
      ((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) * (els.length ^ (LT + (LW + LK)) * els.length ^ (LT + (LW + LK)))
    \/
    tsum els (LT + (LW + LK) + (k + (k + k))) (fun beta => acnt els (LT + (LW + LK) + (k + (k + k)))
        (accS K deq (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k)))
          (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
            (evM K (LT + (LW + LK)) P) (k + (k + k) + 1)) beta) (Pw beta) K.zero)) * els.length <=
      ((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) *
        (els.length ^ (LT + (LW + LK) + (k + (k + k))) * els.length ^ (LT + (LW + LK) + (k + (k + k)))) := by
  cases hb : allL (fun z => deq (Bt K (evM K (LT + (LW + LK)) P) (z.map (embB K)))) (allBits (LT + (LW + LK))) with
  | false =>
    have ⟨z, hz, hf⟩ := cube_f _ _ hb
    refine Or.inl (gap_sound K hK deq hdeq els hd _ _ _ (per_Bt K d _ _ (per_evM K d _ P hP)) z hz (fun e => ?_) Pb)
    rw [(hdeq _).2 e] at hf
    exact Bool.noConfusion hf
  | true =>
    have hQ : forall z : List Bool, z.length = LT + (LW + LK) ->
        evM K (LT + (LW + LK)) P (z.map (embB K)) = embB K (tbQ K deq (evM K (LT + (LW + LK)) P) z) :=
      fun z hz => tbQ_ok K hK h10 deq hdeq _ z ((hdeq _).1 (cube_t _ _ hb z hz))
    cases hw : allL (fun y => satI (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
        (tbQ K deq (evM K (LT + (LW + LK)) P)) y (k + (k + k) + 1)) (allBits (LT + (LW + LK) + (k + (k + k)))) with
    | true => exact False.elim (hno (win_no delta LT LW LK k W T hT hW hk _ (fun y hy => cube_t _ _ hw y hy)))
    | false =>
      have ⟨y, hy, hf⟩ := cube_f _ _ hw
      refine Or.inr (gap_sound K hK deq hdeq els hd _ _ _ (per_famP K _ _ d _ _ P hP _) y hy (fun e => ?_) Pw)
      rw [famG_cube K _ _ _ _ _ _ hQ y hy] at e
      have hf' : satI (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
          (tbQ K deq (evM K (LT + (LW + LK)) P)) y (k + (k + k) + 1) = false := hf
      rw [hf'] at e
      exact h10 e

end Found.Pnp2247

#print axioms Found.Pnp2247.allL
#print axioms Found.Pnp2247.allL_t
#print axioms Found.Pnp2247.allL_f
#print axioms Found.Pnp2247.cube_t
#print axioms Found.Pnp2247.cube_f
#print axioms Found.Pnp2247.mapv_congr
#print axioms Found.Pnp2247.steps_tb
#print axioms Found.Pnp2247.mono_w
#print axioms Found.Pnp2247.step_complete_w
#print axioms Found.Pnp2247.step_complete_b
#print axioms Found.Pnp2247.step_sound
