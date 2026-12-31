/-
  T330 piece 3341. found/Pnp3341 -- H67 route (i), MagU piece U3c-6d-3c: the round count read from the loop layout.
  The loop layout zI M T n L l hh gs rest pts (Pnp3265) keeps 1^L as the third field of its second part, so
  LR z = fE (sE (sE (fE (sE z)))) reads it back and jlZ z = 42 |LR z| + 1 is the round count 42 L + 1 = pJ L + 1 on
  every layout (jl_zI). It is one program on all inputs (cf_jf), positive, and at most 42 |z| + 1 (jl_bound). With it
  the round-count hypothesis of layout_ex (Pnp3339) holds, so a good seed exists on every laid-out input with only the
  hypotheses on x left (layout_exJ).
    * LR, jlZ, jfZ, cf_LR, cf_jf, len_fE, len_sE, len_LR, jl_bound, jl_pos, jl_zI, layout_exJ.
  CIC dependence: none.
-/
import found.Pnp3339
import found.Pnp2966
import found.Pnp271
import found.Owf274
import found.Owf222
import found.Pnp267
import found.Pnp2186
import found.Pnp2182
namespace Found.Pnp3341
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp8 (allBits)
open Found.Pnp23 (tr)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp3335 (pJ)
open Found.Owf219 (CompF fE sE fE_enc sE_enc cf_comp)
open Found.Pnp3339 (nZ LZ AzL AdzL wzL wdzL azL KzL TzL mzL hzL mL)

/-- the third field of the second part of z. -/
def LR (z : List Bool) : List Bool := fE (sE (sE (fE (sE z))))

/-- the round count 42 L + 1. -/
def jlZ (z : List Bool) : Nat := (LR z).length * 42 + 1

def jfZ (z : List Bool) : List Bool := tr (jlZ z)

theorem cf_LR : CompF Found.Pnp267.T LR := by
  have T1 : forall z, Found.Pnp267.T z := fun _ => trivial
  have c1 := cf_comp _ _ sE fE Found.Pnp2966.csE Found.Pnp2966.cfE (fun _ _ => trivial)
  have c2 := cf_comp _ _ _ sE c1 Found.Pnp2966.csE (fun _ _ => trivial)
  have c3 := cf_comp _ _ _ sE c2 Found.Pnp2966.csE (fun _ _ => trivial)
  exact cf_comp _ _ _ fE c3 Found.Pnp2966.cfE (fun _ _ => trivial)

theorem cf_jf : CompF Found.Pnp267.T jfZ := by
  have T1 : forall z, Found.Pnp267.T z := fun _ => trivial
  have cl : CompF Found.Pnp267.T (fun z => tr (LR z).length) :=
    cf_comp _ Found.Pnp267.T LR (fun w => tr w.length) cf_LR (Found.Owf222.cf_len _) (fun _ _ => trivial)
  have cm : CompF Found.Pnp267.T (fun z => tr ((LR z).length * 42)) :=
    Found.Owf274.cf_mul2 _ (fun _ => tr 42) (fun z => tr (LR z).length) (Found.Pnp271.cf_const _ (tr 42)) cl
      (fun _ => 42) (fun z => (LR z).length) (fun _ _ => rfl) (fun _ _ => rfl)
  exact Found.Pnp267.cf_add _ (fun z => (LR z).length * 42) (fun _ => 1) cm (Found.Owf274.cf_one _)

theorem len_fE (w : List Bool) : (fE w).length <= w.length :=
  Nat.le_trans (Nat.le_of_eq (congrArg List.length (Found.Pnp261.fET_val w).symm)) (Found.Pnp2186.len_fET w)

theorem len_sE (w : List Bool) : (sE w).length <= w.length :=
  Nat.le_trans (Nat.le_of_eq (congrArg List.length (Found.Pnp2181.sET_val w).symm)) (Found.Pnp2182.len_sET w)

theorem len_LR (z : List Bool) : (LR z).length <= z.length :=
  Nat.le_trans (len_fE _) (Nat.le_trans (len_sE _) (Nat.le_trans (len_sE _) (Nat.le_trans (len_fE _) (len_sE z))))

/-- the round count is at most 42 |z| + 1. -/
theorem jl_bound (z : List Bool) : jlZ z <= pe (.add (.mul (.c 42) .x) (.c 1)) z.length := by
  show (LR z).length * 42 + 1 <= 42 * z.length + 1
  rw [Nat.mul_comm (LR z).length 42]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left 42 (len_LR z))

theorem jl_pos (z : List Bool) : 0 < jlZ z := Nat.succ_pos _

/-- **on every loop layout the round count is pJ L + 1.** -/
theorem jl_zI (M : Nat) (T : List Bool) (n L l hh : Nat) (gs : List (List Bool)) (rest : List Bool) (pts : List (List Bool)) :
    jlZ (Found.Pnp3265.zI M T n L l hh gs rest pts) = pJ L + 1 := by
  unfold jlZ LR Found.Pnp3265.zI
  rw [sE_enc, fE_enc, sE_enc, sE_enc, fE_enc, Found.Pnp23.tr_len]
  rfl

section
variable (nx Lx : List Bool -> Nat) (Tx : List Bool -> List Bool)

/-- **a good seed exists on every laid-out input, with the round count jlZ.** -/
theorem layout_exJ (n L : Nat) (x : List Bool) (hn : nx x = n) (hL : Lx x = L) (rz : List Bool -> List Bool)
    (hT : pow2 (n + 1) = (Tx x).length)
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length ->
      C.length ≤ 3 + (n + 1 + n) * L + 3 * (n + 1) * (n + 1 + n) ->
      Exists fun y => List.Mem y (allBits (n + 1)) /\ rdW (runN y C) o ≠ Found.Pnp3127.nthD (Tx x) (Found.Owf295.val y)) :
    Exists fun s : List Bool => s.length = mL nx Lx x /\ Found.Pnp3309.pZ (TzL Tx) (mzL nx) (enc x s) = true /\
      Found.Pnp3318.gZB jlZ (AzL nx Lx) (AdzL nx Lx) (wzL Lx) (wdzL Lx) (azL nx Lx) (KzL Lx) sE (TzL Tx) (nZ nx) (LZ Lx)
        (fun _ => 42) (hzL nx Lx) rz (mzL nx) (enc x s) = true :=
  Found.Pnp3339.layout_ex nx Lx Tx n L x hn hL jlZ rz
    (fun s _ => (jl_zI _ _ _ _ _ _ _ _ _).trans (congrArg (fun a => pJ a + 1) ((congrArg Lx (fE_enc x s)).trans hL)))
    hT hno
end

end Found.Pnp3341

#print axioms Found.Pnp3341.cf_LR
#print axioms Found.Pnp3341.cf_jf
#print axioms Found.Pnp3341.len_fE
#print axioms Found.Pnp3341.len_sE
#print axioms Found.Pnp3341.len_LR
#print axioms Found.Pnp3341.jl_bound
#print axioms Found.Pnp3341.jl_pos
#print axioms Found.Pnp3341.jl_zI
#print axioms Found.Pnp3341.layout_exJ
