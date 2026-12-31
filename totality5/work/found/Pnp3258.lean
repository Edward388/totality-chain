/-
  T330 piece 3258. found/Pnp3258 -- H67 route (i), step MU3c UniGood U3b-1: the seed goodness condition
  "at most one good circuit agrees with f on the points" (Ec f (RW n s L) ps <= 1, as in approx_oneG of Pnp2663)
  is a pairwise test over codes of length L: any two codes of length L that are good and agree with f on ps are
  equal. Soundness needs no distinctness; completeness uses that allBits L has no repeated entry.
    * filt_cons_t, filt_cons_f, two_le_of, le1_of_pair, pair_of_le1, ec_codes, ec_le1_of, pair_of_ec.
  CIC dependence: none.
-/
import found.Pnp2665
import found.Pnp17
import found.Pnp3088
import found.Pnp2673
namespace Found.Pnp3258
set_option autoImplicit false
open Found.Pnp8 (InL allBits allBits_len allBits_complete)
open Found.Pnp17 (eqL eqL_refl eqL_eq Nodup nodup_allBits)
open Found.Pnp2512 (NG)
open Found.Pnp2607 (filt rightAll filt_and)
open Found.Pnp2641 (Ec)
open Found.Pnp2665 (RW toV goodB filt_map InL_filt)

theorem filt_cons_t (P : List Bool -> Bool) (x : List Bool) (l : List (List Bool)) (h : P x = true) :
    filt P (x :: l) = x :: filt P l := by
  show cond (P x) (x :: filt P l) (filt P l) = x :: filt P l
  rw [h]
  rfl

theorem filt_cons_f (P : List Bool -> Bool) (x : List Bool) (l : List (List Bool)) (h : P x = false) :
    filt P (x :: l) = filt P l := by
  show cond (P x) (x :: filt P l) (filt P l) = filt P l
  rw [h]
  rfl

/-- two different members force length at least two. -/
theorem two_le_of (a b : List Bool) (hab : eqL a b = false) : forall m : List (List Bool), InL a m -> InL b m -> 2 <= m.length
  | [], ha, _ => ha.elim
  | c :: m, ha, hb => by
    cases ha with
    | inl ea =>
      cases hb with
      | inl eb => rw [ea, eb, eqL_refl] at hab; exact Bool.noConfusion hab
      | inr hb' =>
        cases m with
        | nil => exact hb'.elim
        | cons _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    | inr ha' =>
      cases hb with
      | inl _ =>
        cases m with
        | nil => exact ha'.elim
        | cons _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      | inr hb' => exact Nat.le_trans (two_le_of a b hab m ha' hb') (Nat.le_succ _)

/-- soundness of the pairwise test on any list. -/
theorem le1_of_pair (P : List Bool -> Bool) : forall l : List (List Bool), Nodup l ->
    (forall a b, InL a l -> InL b l -> P a = true -> P b = true -> eqL a b = true) -> (filt P l).length <= 1
  | [], _, _ => Nat.zero_le _
  | x :: l, hN, hP => by
    have ih := le1_of_pair P l hN.2 (fun a b ha hb => hP a b (Or.inr ha) (Or.inr hb))
    cases hx : P x with
    | false => rw [filt_cons_f P x l hx]; exact ih
    | true =>
      rw [filt_cons_t P x l hx]
      cases hf : filt P l with
      | nil => exact Nat.le_refl 1
      | cons z t =>
        have hz : InL z (filt P l) := by rw [hf]; exact Or.inl rfl
        have hzl : InL z l := InL_filt P z l hz
        have hpz : P z = true := (Found.Pnp2673.InL_filt_inv P z l hz).1
        have he := hP x z (Or.inl rfl) (Or.inr hzl) hx hpz
        rw [hN.1 z hzl] at he
        exact Bool.noConfusion he

/-- completeness: length at most one forces the pairwise test. -/
theorem pair_of_le1 (P : List Bool -> Bool) (l : List (List Bool)) (h : (filt P l).length <= 1)
    (a b : List Bool) (ha : InL a l) (hb : InL b l) (hpa : P a = true) (hpb : P b = true) : eqL a b = true := by
  cases e : eqL a b with
  | true => rfl
  | false =>
    exact absurd (Nat.le_trans (two_le_of a b e (filt P l) (Found.Pnp2673.InL_filt_of P a hpa l ha) (Found.Pnp2673.InL_filt_of P b hpb l hb)) h)
      (Nat.not_succ_le_self 1)

/-- the count of agreeing good circuits as a count of codes. -/
theorem ec_codes (n s L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) :
    Ec f (RW n s L) ps = (filt (fun w => rightAll f ps (toV L w) && goodB n s (toV L w)) (allBits L)).length := by
  show (filt (rightAll f ps) ((filt (fun w => goodB n s (toV L w)) (allBits L)).map (toV L))).length = _
  rw [filt_map, Found.Pnp3088.map_len, <- filt_and]

/-- **the pairwise test implies Ec at most one.** -/
theorem ec_le1_of (n s L : Nat) (f : List Bool -> Bool) (ps : List (List Bool))
    (h : forall w1 w2 : List Bool, w1.length = L -> w2.length = L ->
      (rightAll f ps (toV L w1) && goodB n s (toV L w1)) = true -> (rightAll f ps (toV L w2) && goodB n s (toV L w2)) = true ->
      eqL w1 w2 = true) :
    Ec f (RW n s L) ps <= 1 := by
  rw [ec_codes]
  exact le1_of_pair _ (allBits L) (nodup_allBits L)
    (fun a b ha hb => h a b (allBits_len L a ha) (allBits_len L b hb))

/-- **Ec at most one implies the pairwise test.** -/
theorem pair_of_ec (n s L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) (hE : Ec f (RW n s L) ps <= 1)
    (w1 w2 : List Bool) (h1 : w1.length = L) (h2 : w2.length = L)
    (c1 : (rightAll f ps (toV L w1) && goodB n s (toV L w1)) = true) (c2 : (rightAll f ps (toV L w2) && goodB n s (toV L w2)) = true) :
    eqL w1 w2 = true := by
  rw [ec_codes] at hE
  have m1 : InL w1 (allBits L) := h1 ▸ allBits_complete w1
  have m2 : InL w2 (allBits L) := h2 ▸ allBits_complete w2
  exact pair_of_le1 _ (allBits L) hE w1 w2 m1 m2 c1 c2

end Found.Pnp3258

#print axioms Found.Pnp3258.filt_cons_t
#print axioms Found.Pnp3258.filt_cons_f
#print axioms Found.Pnp3258.two_le_of
#print axioms Found.Pnp3258.le1_of_pair
#print axioms Found.Pnp3258.pair_of_le1
#print axioms Found.Pnp3258.ec_codes
#print axioms Found.Pnp3258.ec_le1_of
#print axioms Found.Pnp3258.pair_of_ec
