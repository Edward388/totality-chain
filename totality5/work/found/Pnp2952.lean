/-
  T330 piece 2952. found/Pnp2952 -- cell 3, step C3-7 (s2d-4): the member map of orRest is computed.
  hO v = true :: txO (enc (fE (sE v)) (fE v)) reads a pair enc (enc (tr k) c) (enc a []) and gives true before the
  restricted code (hO_val; on a formula code it is true :: encA (rs k a f) [], hO_rs). It is CompF on the pairs (cf_hO),
  its output has at most 4 |c| + 1 bits (hO_len), so Pnp1001.cf_mapR makes mapR hO [] CompF on its domain (cf_mapO),
  and on enc (enc (tr k) (encA f [])) (enc (cList id xs) []) its value is the concatenation of the member codes of
  orRest k f over xs (mapO_val).
    * DP, CC, hO, cf_hO, hO_val, hO_rs, c_le, hO_len, BO, catM_congr, cf_mapO, mapO_val.
  CIC dependence: none.
-/
import found.Pnp2951
namespace Found.Pnp2952
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE fE_enc sE_enc cf_fst cf_drop)
open Found.Owf221 (cf_snd)
open Found.Owf274 (cf_cons2)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open Found.Pnp1001 (catM mapR RM)
open Found.Pnp614 (cList)
open Found.Pnp2943 (tx)
open Found.Pnp2948 (IsT txO cf_txO txO_val)

/-- the pairs: context enc (tr k) c and a bit string a. -/
def DP (v : List Bool) : Prop := Exists fun a => Exists fun k : Nat => Exists fun c => v = enc (enc (tr k) c) (enc a [])

/-- the contexts: a threshold and a formula code. -/
def CC (c : List Bool) : Prop := Exists fun k : Nat => Exists fun f : AF => c = enc (tr k) (encA f [])

def hO (v : List Bool) : List Bool := true :: txO (enc (fE (sE v)) (fE v))

theorem cf_hO : CompF DP hO := by
  have cA : CompF DP (fun v => fE (sE v)) := cf_mono IsE2 DP _ cf_snd (fun v h => by
    have ⟨a, k, c, e⟩ := h
    exact ⟨_, _, _, e⟩)
  have cB : CompF DP fE := cf_mono IsE DP fE cf_fst (fun v h => by
    have ⟨a, k, c, e⟩ := h
    exact ⟨_, _, e⟩)
  have cT : CompF DP (fun v => txO (enc (fE (sE v)) (fE v))) :=
    cf_comp DP IsT _ txO (cf_cons2 DP _ _ cA cB) cf_txO (fun v h => by
      have ⟨a, k, c, e⟩ := h
      rw [e, sE_enc, fE_enc, fE_enc]
      exact ⟨a, k, c, rfl⟩)
  exact Found.Pnp2946.cf_cons1 _ cT

theorem hO_val (a c : List Bool) (k : Nat) : hO (enc (enc (tr k) c) (enc a [])) = true :: tx k a .af c := by
  show true :: txO (enc (fE (sE (enc (enc (tr k) c) (enc a [])))) (fE (enc (enc (tr k) c) (enc a [])))) = _
  rw [sE_enc, fE_enc, fE_enc, txO_val]

theorem hO_rs (a : List Bool) (k : Nat) (f : AF) :
    hO (enc (enc (tr k) (encA f [])) (enc a [])) = true :: encA (LibAccRestrict.rs k a f) [] := by
  rw [hO_val, Found.Pnp2943.tx_rs]

theorem c_eq (K C : Nat) : K + K + 2 + C = C + (K + K + 2) := by lib_nat

theorem c_le (k : Nat) (c : List Bool) : c.length <= (enc (tr k) c).length := by
  rw [Found.Owf140.enc_len]
  exact Found.Pnp2446.le_of_add _ _ _ (c_eq _ _).symm

theorem hO_len (a c : List Bool) (k : Nat) : (hO (enc (enc (tr k) c) (enc a []))).length <= 4 * c.length + 1 := by
  rw [hO_val]
  exact Nat.succ_le_succ (Found.Pnp2947.tx_len k a c .af)

def BO : PE := .add (.mul (.c 4) .x) (.c 1)

theorem catM_congr (g1 g2 : List Bool -> List Bool) (h : forall x, g1 x = g2 x) : forall xs : List (List Bool),
    catM g1 xs = catM g2 xs
  | [] => rfl
  | x :: xs => by
    show g1 x ++ catM g1 xs = g2 x ++ catM g2 xs
    rw [h x, catM_congr g1 g2 h xs]

/-- **The member map, concatenated over a coded list, is computed.** -/
theorem cf_mapO : CompF (RM DP CC hO BO) (mapR hO []) :=
  Found.Pnp1001.cf_mapR hO [] DP CC BO cf_hO (Found.Pnp271.cf_const _ []) (fun c h => by
    have ⟨k, f, e⟩ := h
    rw [e]
    exact ⟨[], k, _, rfl⟩)

/-- **Its value: the member codes of orRest over the list.** -/
theorem mapO_val (k : Nat) (f : AF) (xs : List (List Bool)) :
    mapR hO [] (enc (enc (tr k) (encA f [])) (enc (cList (fun x => x) xs) [])) =
      catM (fun a => true :: encA (LibAccRestrict.rs k a f) []) xs := by
  rw [Found.Pnp1001.mapR_val]
  exact catM_congr _ _ (fun a => hO_rs a k f) xs

end Found.Pnp2952

#print axioms Found.Pnp2952.cf_hO
#print axioms Found.Pnp2952.hO_val
#print axioms Found.Pnp2952.hO_rs
#print axioms Found.Pnp2952.c_eq
#print axioms Found.Pnp2952.c_le
#print axioms Found.Pnp2952.hO_len
#print axioms Found.Pnp2952.catM_congr
#print axioms Found.Pnp2952.cf_mapO
#print axioms Found.Pnp2952.mapO_val
