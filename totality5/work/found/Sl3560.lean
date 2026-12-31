/-
  T330 generated piece Sl3560 (gen_seedless.py from found/Pnp3560, seedless count of Pnp3613/Pnp3614). found/Sl3560 -- H67 route (i), step 8f-5b-4h: the prefix search of the prep call as a loop.
  The search state is sS u r QQ (the prefix u found so far, r steps left in unary, the query head QQ). One step stS asks
  PrefL whether u ++ [false] extends to a witness of the remaining length and appends the answer bit (stS_val). With
  QQ the head of the honest PrefL inputs of the gap argument, r steps of stS from |u| + r = L run the search srch of
  Pnp2759 with the question Pq of Pnp2762 (iter_stS), so L steps from the empty prefix give srch (Pq n L f ps) L []
  (srch_run). Under NP_RM in P_RM (a theorem hypothesis, never an axiom) one step is computed on every string (cf_stS).
    * sS, qS, stS, stS_val, iter_stS, srch_run, cf_qS, cf_stS.
  CIC dependence: none.
-/
import found.Sl3559
import found.Pnp1316
import found.Pnp2676
import lib.Semi
import found.Pnp3614
namespace Found.Sl3560
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Pnp1010 (BF)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp2761 (PrefL pIn)
open Found.Pnp2762 (Qps Pq)

/-- the search state. -/
def sS (u : List Bool) (r : Nat) (QQ : List Bool) : List Bool := enc u (enc (tr r) (enc QQ []))

/-- the question of one step. -/
def qS (z : List Bool) : List Bool := enc (dp 1 (fET (sET z))) (enc (fET (sET (sET z))) (enc (fET z ++ [false]) []))

/-- **one step of the search.** -/
def stS (z : List Bool) : List Bool :=
  enc (fET z ++ Found.Pnp2676.notL [PrefL (qS z)]) (enc (dp 1 (fET (sET z))) (enc (fET (sET (sET z))) []))

theorem notL1 (b : Bool) : Found.Pnp2676.notL [b] = [cond b false true] := by
  rw [Found.Pnp2676.notL_val]; cases b <;> rfl

theorem trS (r : Nat) : tr (r + 1) = true :: tr r := rfl

theorem stS_val (u : List Bool) (r : Nat) (QQ : List Bool) :
    stS (sS u (r + 1) QQ) = sS (u ++ [cond (PrefL (enc (tr r) (enc QQ (enc (u ++ [false]) [])))) false true]) r QQ := by
  have q : qS (sS u (r + 1) QQ) = enc (tr r) (enc QQ (enc (u ++ [false]) [])) := by
    unfold qS sS
    rw [fET_enc, sET_enc, fET_enc, sET_enc, fET_enc, trS, Found.Pnp2188.dp1c true (tr r)]
  unfold stS
  rw [q, notL1]
  show enc (fET (sS u (r + 1) QQ) ++ _) (enc (dp 1 (fET (sET (sS u (r + 1) QQ)))) (enc (fET (sET (sET (sS u (r + 1) QQ)))) [])) = _
  unfold sS
  rw [fET_enc, sET_enc, fET_enc, sET_enc, fET_enc, trS, Found.Pnp2188.dp1c true (tr r)]

/-- the head of the honest PrefL inputs. -/
def hQ (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) : List Bool := enc (tr (n + 1)) (enc (tr L) (Qps f ps))

theorem ar1 (a m r L : Nat) (h : a + (m + 1) + r = L) : L = (a + 1) + (r + m) := by
  rw [<- h]; lib_nat

theorem ar2 (a m r L : Nat) (h : a + (m + 1) + r = L) : (a + 1) + m + r = L := by
  rw [<- h]; lib_nat

/-- **r steps run the search.** -/
theorem iter_stS (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) :
    forall (m : Nat) (u : List Bool) (r : Nat), u.length + m + r = L ->
      iterL stS m (sS u (r + m) (hQ n L f ps)) = sS (Found.Pnp2759.srch (Pq n L f ps) m u) r (hQ n L f ps)
  | 0, _, _, _ => rfl
  | m + 1, u, r, h => by
    show iterL stS m (stS (sS u ((r + m) + 1) (hQ n L f ps))) =
      sS (Found.Pnp2759.srch (Pq n L f ps) m (u ++ [cond (Pq n L f ps (u ++ [false])) false true])) r (hQ n L f ps)
    have e : Pq n L f ps (u ++ [false]) = PrefL (enc (tr (r + m)) (enc (hQ n L f ps) (enc (u ++ [false]) []))) := by
      show PrefL (pIn n L (Qps f ps) (u ++ [false]) (L - (u ++ [false]).length)) = _
      rw [Found.Pnp1852.len_snoc, ar1 u.length m r L h, Found.Pnp1316.add_sub_l]
      rfl
    rw [stS_val, <- e]
    exact iter_stS n L f ps m _ r (by rw [Found.Pnp1852.len_snoc]; exact ar2 u.length m r L h)

/-- **L steps from the empty prefix give the search result.** -/
theorem srch_run (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) :
    iterL stS L (sS [] L (hQ n L f ps)) = sS (Found.Pnp2759.srch (Pq n L f ps) L []) 0 (hQ n L f ps) := by
  have h := iter_stS n L f ps L [] 0 (by show 0 + L + 0 = L; lib_nat)
  rw [Nat.zero_add] at h
  exact h

theorem cf_qS : CompF Found.Pnp267.T qS :=
  cf_cons2 _ _ _ (Found.Pnp2445.cf_dpK 1 _ (Found.Pnp3127.cf_c sET fET cf_sET cf_fET))
    (cf_cons2 _ _ _ (Found.Pnp3127.cf_c (fun z => sET (sET z)) fET (Found.Pnp3127.cf_c sET sET cf_sET cf_sET) cf_fET)
      (cf_cons2 _ _ _ (Found.Owf274.cf_app2 _ _ _ cf_fET (Found.Pnp271.cf_const _ [false]))
        (Found.Owf222.cf_nil Found.Pnp267.T)))

/-- **under NP_RM in P_RM one step is computed on every string.** -/
theorem cf_stS (hp : Found.Pnp3035.NPinP) : CompF Found.Pnp267.T stS := by
  have cb : BF Found.Pnp267.T (fun z => PrefL (qS z)) :=
    match hp PrefL Found.Pnp2761.np_PrefL with
    | ⟨D, e, hD⟩ => Found.Pnp1062.bf_dec PrefL D e hD qS cf_qS
  have cn : CompF Found.Pnp267.T (fun z => Found.Pnp2676.notL [PrefL (qS z)]) := Found.Pnp2676.cf_notL _ cb
  exact cf_cons2 _ _ _ (Found.Owf274.cf_app2 _ _ _ cf_fET cn)
    (cf_cons2 _ _ _ (Found.Pnp2445.cf_dpK 1 _ (Found.Pnp3127.cf_c sET fET cf_sET cf_fET))
      (cf_cons2 _ _ _ (Found.Pnp3127.cf_c (fun z => sET (sET z)) fET (Found.Pnp3127.cf_c sET sET cf_sET cf_sET) cf_fET)
        (Found.Owf222.cf_nil Found.Pnp267.T)))

end Found.Sl3560

#print axioms Found.Sl3560.notL1
#print axioms Found.Sl3560.trS
#print axioms Found.Sl3560.stS_val
#print axioms Found.Sl3560.ar1
#print axioms Found.Sl3560.ar2
#print axioms Found.Sl3560.iter_stS
#print axioms Found.Sl3560.srch_run
#print axioms Found.Sl3560.cf_qS
#print axioms Found.Sl3560.cf_stS
