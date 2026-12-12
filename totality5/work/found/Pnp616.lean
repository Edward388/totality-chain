/-
  T330 piece 616. found/Pnp616 -- reading and writing a cell of the assignment code are computed
  (route W, algorithmic side: the parts of the search step on the cell vectors of Pnp615).

  On inputs enc (1^v) (enc x r) the map to the two bits of x after 2v (Pnp615.rdC before the
  cell decoding) is computed (Owf219.CompF), by Owf275.cf_dp2 with 1^v ++ 1^v = 1^(2v) and
  Owf275.cf_tk2 (cf_rdC, rdF_val). On inputs enc (1^v) (enc x (enc c r)) the map to
  tk (2v) x ++ (c ++ dp (2v + 2) x) is computed; with c the cell of b it is Pnp615.wrC x v b
  (cf_wrC, wrF_val).
    * P2, P3, kv, rdF, wrF;
    * p2_e, p2_e2, p3_e, p3_e2, p3_e3, tr2, cf_v2, cf_rdC, rdF_val, cf_wrC, wrF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp615
import found.Owf275
import found.Pnp258

namespace Found.Pnp616

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (IsE3 cf_third cf_snd)
open Found.Owf274 (cf_app2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf147 (tr_len)
open Found.Pnp258 (tr_add)
open Found.Pnp615 (cell wrC)

def P2 (z : List Bool) : Prop := Exists fun v => Exists fun x => Exists fun r => z = enc (tr v) (enc x r)
def P3 (z : List Bool) : Prop :=
  Exists fun v => Exists fun x => Exists fun c => Exists fun r => z = enc (tr v) (enc x (enc c r))

def kv (z : List Bool) : Nat := (fE z).length + (fE z).length

def rdF (z : List Bool) : List Bool := tk 2 (dp (kv z) (fE (sE z)))
def wrF (z : List Bool) : List Bool := tk (kv z) (fE (sE z)) ++ (fE (sE (sE z)) ++ dp (kv z + 2) (fE (sE z)))

theorem p2_e (z : List Bool) (h : P2 z) : IsE z := by
  have ⟨v, x, r, hz⟩ := h
  exact ⟨tr v, enc x r, hz⟩

theorem p2_e2 (z : List Bool) (h : P2 z) : IsE2 z := by
  have ⟨v, x, r, hz⟩ := h
  exact ⟨tr v, x, r, hz⟩

theorem p3_e (z : List Bool) (h : P3 z) : IsE z := by
  have ⟨v, x, c, r, hz⟩ := h
  exact ⟨tr v, enc x (enc c r), hz⟩

theorem p3_e2 (z : List Bool) (h : P3 z) : IsE2 z := by
  have ⟨v, x, c, r, hz⟩ := h
  exact ⟨tr v, x, enc c r, hz⟩

theorem p3_e3 (z : List Bool) (h : P3 z) : IsE3 z := by
  have ⟨v, x, c, r, hz⟩ := h
  exact ⟨tr v, x, c, r, hz⟩

theorem tr2 (P : List Bool -> Prop) : CompF P (fun _ => tr 2) :=
  cf_ext P _ _ (cf_app2 P _ _ (cf_one P) (cf_one P)) (fun _ _ => rfl)

/-- 1^v ++ 1^v is 1^(kv z) on the inputs that begin with 1^v. -/
theorem kv_val (v : Nat) (w : List Bool) : kv (enc (tr v) w) = v + v := by
  show (fE (enc (tr v) w)).length + (fE (enc (tr v) w)).length = v + v
  rw [fE_enc, tr_len]

theorem cf_v2 (P : List Bool -> Prop) (hP : forall z, P z -> IsE z) :
    CompF P (fun z => fE z ++ fE z) :=
  cf_app2 P fE fE (cf_mono IsE P fE cf_fst hP) (cf_mono IsE P fE cf_fst hP)

theorem v2_val (z : List Bool) (v : Nat) (w : List Bool) (hz : z = enc (tr v) w) : fE z ++ fE z = tr (kv z) := by
  rw [hz, kv_val, fE_enc, tr_add]

/-- Reading the cell bits of variable v. -/
theorem cf_rdC : CompF P2 rdF := by
  have cX : CompF P2 (fun z => fE (sE z)) := cf_mono IsE2 P2 _ cf_snd p2_e2
  have cD : CompF P2 (fun z => dp (kv z) (fE (sE z))) :=
    cf_dp2 P2 _ _ (cf_v2 P2 p2_e) cX kv (fun z h => by
      have ⟨v, x, r, hz⟩ := h
      exact v2_val z v _ hz)
  exact cf_tk2 P2 _ _ (tr2 P2) cD (fun _ => 2) (fun _ _ => rfl)

theorem rdF_val (v : Nat) (x r : List Bool) : rdF (enc (tr v) (enc x r)) = tk 2 (dp (v + v) x) := by
  show tk 2 (dp (kv (enc (tr v) (enc x r))) (fE (sE (enc (tr v) (enc x r))))) = _
  rw [kv_val, sE_enc, fE_enc]

/-- Writing the cell bits of variable v. -/
theorem cf_wrC : CompF P3 wrF := by
  have cX : CompF P3 (fun z => fE (sE z)) := cf_mono IsE2 P3 _ cf_snd p3_e2
  have cT : CompF P3 (fun z => tk (kv z) (fE (sE z))) :=
    cf_tk2 P3 _ _ (cf_v2 P3 p3_e) cX kv (fun z h => by
      have ⟨v, x, c, r, hz⟩ := h
      exact v2_val z v _ hz)
  have cC : CompF P3 (fun z => fE (sE (sE z))) := cf_mono IsE3 P3 _ cf_third p3_e3
  have cD : CompF P3 (fun z => dp (kv z + 2) (fE (sE z))) :=
    cf_dp2 P3 _ _ (cf_app2 P3 _ _ (cf_v2 P3 p3_e) (tr2 P3)) cX (fun z => kv z + 2) (fun z h => by
      have ⟨v, x, c, r, hz⟩ := h
      show fE z ++ fE z ++ tr 2 = tr (kv z + 2)
      rw [v2_val z v _ hz, tr_add])
  exact cf_app2 P3 _ _ cT (cf_app2 P3 _ _ cC cD)

theorem wrF_val (v : Nat) (x r : List Bool) (b : Bool) :
    wrF (enc (tr v) (enc x (enc (cell (some b)) r))) = wrC x v b := by
  show tk (kv (enc (tr v) (enc x (enc (cell (some b)) r)))) (fE (sE (enc (tr v) (enc x (enc (cell (some b)) r))))) ++
    (fE (sE (sE (enc (tr v) (enc x (enc (cell (some b)) r))))) ++
      dp (kv (enc (tr v) (enc x (enc (cell (some b)) r))) + 2) (fE (sE (enc (tr v) (enc x (enc (cell (some b)) r)))))) =
    tk (v + v) x ++ (cell (some b) ++ dp (v + v + 2) x)
  rw [kv_val, sE_enc, sE_enc, fE_enc, fE_enc]

end Found.Pnp616

#print axioms Found.Pnp616.p2_e
#print axioms Found.Pnp616.p2_e2
#print axioms Found.Pnp616.p3_e
#print axioms Found.Pnp616.p3_e2
#print axioms Found.Pnp616.p3_e3
#print axioms Found.Pnp616.tr2
#print axioms Found.Pnp616.kv_val
#print axioms Found.Pnp616.cf_v2
#print axioms Found.Pnp616.v2_val
#print axioms Found.Pnp616.cf_rdC
#print axioms Found.Pnp616.rdF_val
#print axioms Found.Pnp616.cf_wrC
#print axioms Found.Pnp616.wrF_val
