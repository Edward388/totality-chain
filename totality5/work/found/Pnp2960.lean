/-
  T330 piece 2960. found/Pnp2960 -- cell 3, step C3-7 (s2e-6): the capped member map of orRest is computed.
  The contexts are enc (tr n) (enc (tr k) c) (CC3 on formula codes) and the pairs enc ctx (enc a []) (DP3). The member
  map hO3 v = true :: txO3 (enc (fE (fE v)) (enc (fE (sE v)) (sE (fE v)))) rearranges a pair into the input of Pnp2959
  and gives true before the capped restricted code (hO3_val; on a formula code it is true :: encA (tr n (rs k a f)) [],
  hO3_rt). It is CompF on the pairs (cf_hO3), its output has at most 4 |c| + 1 bits (hO3_len), so Pnp1001.cf_mapR makes
  mapR hO3 [] CompF on its domain (cf_mapO3), and on enc ctx (enc (cList id xs) []) its value is the concatenation of
  the member codes of tr n (orRest k f) over xs (mapO3_val).
    * DP3, CC3, hO3, cf_hO3, hO3_val, hO3_rt, hO3_len, cf_mapO3, mapO3_val.
  CIC dependence: none.
-/
import found.Pnp2959
import found.Pnp2952
namespace Found.Pnp2960
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE fE sE fE_enc sE_enc cf_fst cf_drop)
open Found.Owf274 (cf_cons2)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open Found.Pnp1001 (catM mapR RM)
open Found.Pnp614 (cList)
open Found.Pnp2955 (tx3)
open Found.Pnp2959 (IsT3 txO3 cf_txO3 txO3_val)
open Found.Pnp2952 (BO catM_congr)

/-- the pairs: context enc (tr n) (enc (tr k) c) and a bit string a. -/
def DP3 (v : List Bool) : Prop :=
  Exists fun a => Exists fun n : Nat => Exists fun k : Nat => Exists fun c => v = enc (enc (tr n) (enc (tr k) c)) (enc a [])

/-- the contexts: a cap, a threshold and a formula code. -/
def CC3 (c : List Bool) : Prop := Exists fun n : Nat => Exists fun k : Nat => Exists fun f : AF => c = enc (tr n) (enc (tr k) (encA f []))

def hO3 (v : List Bool) : List Bool := true :: txO3 (enc (fE (fE v)) (enc (fE (sE v)) (sE (fE v))))

theorem d_E (v : List Bool) (h : DP3 v) : IsE v := by
  have ⟨a, n, k, c, e⟩ := h
  exact ⟨_, _, e⟩

theorem cf_hO3 : CompF DP3 hO3 := by
  have cF : CompF DP3 fE := cf_mono IsE DP3 fE cf_fst d_E
  have cS : CompF DP3 sE := cf_mono IsE DP3 sE cf_drop d_E
  have cFF : CompF DP3 (fun v => fE (fE v)) := cf_comp DP3 IsE fE fE cF cf_fst (fun v h => by
    have ⟨a, n, k, c, e⟩ := h
    rw [e, fE_enc]
    exact ⟨_, _, rfl⟩)
  have cSF : CompF DP3 (fun v => sE (fE v)) := cf_comp DP3 IsE fE sE cF cf_drop (fun v h => by
    have ⟨a, n, k, c, e⟩ := h
    rw [e, fE_enc]
    exact ⟨_, _, rfl⟩)
  have cFS : CompF DP3 (fun v => fE (sE v)) := cf_comp DP3 IsE sE fE cS cf_fst (fun v h => by
    have ⟨a, n, k, c, e⟩ := h
    rw [e, sE_enc]
    exact ⟨_, _, rfl⟩)
  have cT : CompF DP3 (fun v => txO3 (enc (fE (fE v)) (enc (fE (sE v)) (sE (fE v))))) :=
    cf_comp DP3 IsT3 _ txO3 (cf_cons2 DP3 _ _ cFF (cf_cons2 DP3 _ _ cFS cSF)) cf_txO3 (fun v h => by
      have ⟨a, n, k, c, e⟩ := h
      rw [e, fE_enc, fE_enc, sE_enc, fE_enc, sE_enc]
      exact ⟨n, a, k, c, rfl⟩)
  exact Found.Pnp2946.cf_cons1 _ cT

theorem hO3_val (a c : List Bool) (n k : Nat) :
    hO3 (enc (enc (tr n) (enc (tr k) c)) (enc a [])) = true :: tx3 n k a .af c := by
  show true :: txO3 (enc (fE (fE (enc (enc (tr n) (enc (tr k) c)) (enc a []))))
    (enc (fE (sE (enc (enc (tr n) (enc (tr k) c)) (enc a [])))) (sE (fE (enc (enc (tr n) (enc (tr k) c)) (enc a [])))))) = _
  rw [fE_enc, fE_enc, sE_enc, fE_enc, sE_enc, txO3_val]

theorem hO3_rt (a : List Bool) (n k : Nat) (f : AF) :
    hO3 (enc (enc (tr n) (enc (tr k) (encA f []))) (enc a [])) =
      true :: encA (LibAccModelTr.tr n (LibAccRestrict.rs k a f)) [] := by
  rw [hO3_val, Found.Pnp2955.tx3_rt]

theorem hO3_len (a c : List Bool) (n k : Nat) :
    (hO3 (enc (enc (tr n) (enc (tr k) c)) (enc a []))).length <= 4 * c.length + 1 := by
  rw [hO3_val]
  exact Nat.succ_le_succ (Found.Pnp2958.tx3_len n k a c .af)

/-- **The capped member map, concatenated over a coded list, is computed.** -/
theorem cf_mapO3 : CompF (RM DP3 CC3 hO3 BO) (mapR hO3 []) :=
  Found.Pnp1001.cf_mapR hO3 [] DP3 CC3 BO cf_hO3 (Found.Pnp271.cf_const _ []) (fun c h => by
    have ⟨n, k, f, e⟩ := h
    rw [e]
    exact ⟨[], n, k, _, rfl⟩)

/-- **Its value: the member codes of tr n (orRest k f) over the list.** -/
theorem mapO3_val (n k : Nat) (f : AF) (xs : List (List Bool)) :
    mapR hO3 [] (enc (enc (tr n) (enc (tr k) (encA f []))) (enc (cList (fun x => x) xs) [])) =
      catM (fun a => true :: encA (LibAccModelTr.tr n (LibAccRestrict.rs k a f)) []) xs := by
  rw [Found.Pnp1001.mapR_val]
  exact catM_congr _ _ (fun a => hO3_rt a n k f) xs

end Found.Pnp2960

#print axioms Found.Pnp2960.d_E
#print axioms Found.Pnp2960.cf_hO3
#print axioms Found.Pnp2960.hO3_val
#print axioms Found.Pnp2960.hO3_rt
#print axioms Found.Pnp2960.hO3_len
#print axioms Found.Pnp2960.cf_mapO3
#print axioms Found.Pnp2960.mapO3_val
