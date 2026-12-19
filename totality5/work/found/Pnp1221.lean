/-
  T330 piece 1221. found/Pnp1221 -- the clocked diagonal meets every language of S (route (a)-2,
  PNP_MAP note 91 progress 22, step (v-3) closed: for L in SL with program nf (wN P') K a c P' and time
  bound t, choose T' and m by Pnp1220.pick and let x be the code of the program followed by T' + 1 in
  unary and m zeros; then on [x] the language SimOf LV (Pnp1218 with the clocked simulator LV of
  Pnp1208) equals L: for fixed y and z1 within the bounds, every record z2 within its bound has LV true
  exactly when the program is not at 2 on [x, y, z1] (lv_diag in its passing branch, uc_hdr_iff of
  Pnp1217 both ways, the stable answer after t, and a rejecting record of length (T' + 1)(w + 2) <= |x|)
  (meet). Hence the flip of SimOf LV is a linear Pi_2 language over DLINL outside SL (hier_SL), and a
  simulation of DLINL inside SL would give NL DLINL not inside DLINL (ppst_SL)).

  e_one, len_x, x_le_tot, hPw_nf, inner, meet, hier_SL, ppst_SL.
    * e_one, len_x, x_le_tot, hPw_nf, inner, meet, hier_SL, ppst_SL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1208
import found.Pnp1209
import found.Pnp1217
import found.Pnp1218
import found.Pnp1220
import found.Pnp777
import lib.Semi

namespace Found.Pnp1221

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp760 (unA)
open Found.Pnp774 (IIns irun)
open Found.Pnp805 (nthS)
open Found.Pnp822 (encP)
open Found.Pnp1109 (tot NL Pi2L)
open Found.Pnp1110 (DLINL)
open Found.Pnp1181 (sp)
open Found.Pnp1193 (nf)
open Found.Pnp1200 (Zn)
open Found.Pnp1208 (LV lv_dlin lv_diag)
open Found.Pnp1211 (wN)
open Found.Pnp1218 (SimOf sim_iff sim_pi2)
open Found.Pnp1219 (SL Rej Stable rd_auto)
open Found.Pnp777 (zs len_zs)

theorem e_one (a : Nat) : 1 * a + 0 = a := by lib_nat

theorem e_len (E T m : Nat) : E + (m + (T + 1) + 1) = E + (T + 1 + 1 + m) := by lib_nat

theorem len_x (P : List IIns) (T m : Nat) :
    (encP P (unA (T + 1) (zs m))).length = (encP P []).length + (T + 1 + 1 + m) := by
  rw [Found.Pnp1220.len_encP0, Found.Pnp766.len_unA_le, len_zs, e_len]

theorem x_le_tot (x y z : List Bool) : x.length <= 1 * tot (([x] ++ [y]) ++ [z]) + 0 := by
  rw [e_one]
  exact Nat.le_add_right _ _

theorem hPw_nf (K a c : Nat) (P' : List IIns) : (nf (wN P') K a c P').length <= wN P' :=
  Nat.le_trans (Nat.le_add_right (P'.length + 2) (3 + (6 + Found.Pnp817.sumT P'))) (Nat.le_add_right _ 0)

/-- For fixed y and z1: every record within the bound has LV true exactly when the run is not at 2. -/
theorem inner (K a c : Nat) (P' : List IIns) (t : Nat -> Nat) (T' m : Nat)
    (hcK : K <= c) (hC : Found.Pnp1215.Closed P') (hK : Found.Pnp793.RegsLt (Found.Pnp1213.nf0 P') K)
    (iH : IIns) (hH : Found.Pnp774.inthI (Found.Pnp1213.nf0 P') 2 = some iH)
    (hF : Found.Pnp825.regE (Found.Pnp825.effOf (some iH)) = none) (hSt : Stable K a c P' t)
    (x : List Bool) (hx : x = encP (nf (wN P') K a c P') (unA (T' + 1) (zs m)))
    (h1 : t x.length <= T') (h2 : sp (T' + 1) (Zn (wN P') K a c P') 28 <= x.length)
    (h3 : (T' + 1) * (wN P' + 2) <= x.length) (y z1 : List Bool) :
    (forall z2 : List Bool, z2.length <= 1 * tot ((([x] ++ [y]) ++ [z1])) + 0 ->
      LV (((([x] ++ [y]) ++ [z1]) ++ [z2])) = true) <-> Not (Rej K a c P' (t x.length) x y z1) := by
  have U := fun xs => Found.Pnp1217.uc_hdr_iff xs [x, y, z1] K a c T' P' hcK hC hK iH hH hF
  have hpass : sp (T' + 1) (Zn (wN P') K a c P') 28 <= (encP (nf (wN P') K a c P') (unA (T' + 1) (zs m))).length := by
    rw [<- hx]; exact h2
  have D := fun z2 : List Bool => lv_diag [x, y, z1, z2] (wN P') K a c P' T' (zs m) (by rw [hx]; rfl) z2 rfl
    (hPw_nf K a c P') [x, y, z1] (fun _ ins _ _ => rd_auto x y z1 z2 ins)
  refine Iff.intro (fun hall hR => ?_) (fun hn z2 _ => ?_)
  · have hT : Rej K a c P' T' x y z1 := (hSt x y z1 T' h1).2 hR
    obtain ⟨s, hs⟩ := (U [x, y, z1]).2 hT
    have hu := hs [x, y, z1, s] rfl
    have hl : s.length <= 1 * tot ((([x] ++ [y]) ++ [z1])) + 0 := by
      rw [hu.1.1.1.1.1]
      exact Nat.le_trans h3 (x_le_tot x y z1)
    have v := hall s hl
    have v' : LV (((([x] ++ [y]) ++ [z1]) ++ [s])) = false := (D s).1 hpass hu
    rw [v'] at v
    exact Bool.noConfusion v
  · refine (D z2).2.1 hpass (fun hc => hn ?_)
    have hT : Rej K a c P' T' x y z1 := (U [x, y, z1, z2]).1 ⟨z2, rfl, hc⟩
    exact (hSt x y z1 T' h1).1 hT

theorem bool_eq_of_iff (a b : Bool) (h : a = true <-> b = true) : a = b := by
  cases a with
  | true => exact (h.1 rfl).symm
  | false =>
    cases b with
    | false => rfl
    | true => exact absurd (h.2 rfl) (fun e => Bool.noConfusion e)

/-- The clocked diagonal agrees with every language of SL somewhere. -/
theorem meet (L : List (List Bool) -> Bool) (hL : SL L) : Exists fun xs => SimOf LV xs = L xs := by
  obtain ⟨P', K, a, c, t, hC, hK, ⟨iH, hH, hF⟩, hcK, ht, hSt, hLx⟩ := hL
  obtain ⟨T', m, h1, h2, h3⟩ := Found.Pnp1220.pick (encP (nf (wN P') K a c P') []).length
    (Zn (wN P') K a c P') (wN P') t ht
  let x := encP (nf (wN P') K a c P') (unA (T' + 1) (zs m))
  have hlen : x.length = (encP (nf (wN P') K a c P') []).length + (T' + 1 + 1 + m) := len_x _ T' m
  have I := fun y z1 => inner K a c P' t T' m hcK hC hK iH hH hF hSt x rfl (by rw [hlen]; exact h1)
    (by rw [hlen]; exact h2) (by rw [hlen]; exact h3) y z1
  refine ⟨[x], bool_eq_of_iff _ _ (Iff.intro (fun h => ?_) (fun h => ?_))⟩
  · obtain ⟨y, hy, hz⟩ := (sim_iff LV [x]).1 h
    exact (hLx x).2 ⟨y, hy, fun z1 hz1 => (I y z1).1 (fun z2 hz2 => hz z1 hz1 z2 hz2)⟩
  · obtain ⟨y, hy, hz⟩ := (hLx x).1 h
    exact (sim_iff LV [x]).2 ⟨y, hy, fun z1 hz1 z2 hz2 => (I y z1).2 (hz z1 hz1) z2 hz2⟩

/-- Lemma 2.2 for SL: a linear Pi_2 language over DLINL outside SL. -/
theorem hier_SL : Exists fun L => Pi2L DLINL L /\ Not (SL L) :=
  ⟨_, sim_pi2 LV lv_dlin, Found.Pnp1209.diag_outL SL (SimOf LV) meet⟩

/-- A simulation of DLINL inside SL gives NL DLINL not inside DLINL. -/
theorem ppst_SL (sim : forall L, DLINL L -> SL L) : Not (forall L, NL DLINL L -> DLINL L) :=
  Found.Pnp1209.ppst_sep2L SL sim (SimOf LV) meet (sim_pi2 LV lv_dlin)

end Found.Pnp1221

#print axioms Found.Pnp1221.e_one
#print axioms Found.Pnp1221.e_len
#print axioms Found.Pnp1221.len_x
#print axioms Found.Pnp1221.x_le_tot
#print axioms Found.Pnp1221.hPw_nf
#print axioms Found.Pnp1221.inner
#print axioms Found.Pnp1221.bool_eq_of_iff
#print axioms Found.Pnp1221.meet
#print axioms Found.Pnp1221.hier_SL
#print axioms Found.Pnp1221.ppst_SL
