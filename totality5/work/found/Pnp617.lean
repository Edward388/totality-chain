/-
  T330 piece 617. found/Pnp617 -- the truth of a literal under the cell code is computed (route W,
  algorithmic side: the first part of the clause test of the search step).

  A literal (s, v) is coded s :: 1^v (Pnp614.cLit). On inputs enc l (enc x r), l a literal code or
  empty (LitC), the map
  litF compares the two cell bits of v in x (Pnp616.cf_rdC on enc (1^v) (enc x [])) with
  [true, s]; it is computed (cf_litF), and when x is the cell code of rho on n > v variables its
  value is 1^(litTrue rho (s, v)) (litF_val; the cell bits are tk 2 (dp 2v x) = cell (rho v),
  cell_at); with no literal left it is 0 (litF_nil), so a loop over a clause may run past its end.
    * LitC, PL, sgF, vF, prF, litF;
    * cell_at, bq, pl_e, cf_fL, cf_sgF, cf_vF, vF_val, sgF_val, vF_lit, cf_prF, cf_litF, litF_val, bq0,
      litF_nil (no literal left: 0).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp616

namespace Found.Pnp617

open Found.RootComp (Lit)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf1 (beqL)
open Found.Owf37 (tk dp)
open Found.Owf305 (bitv)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_pair IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (cf_snd)
open Found.Owf274 (cf_app2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf310 (cf_eq2)
open Found.Pnp327 (litTrue)
open Found.Pnp607 (Asg)
open Found.Pnp615 (cell vC dp0 dp_app tk_app dp_full len_vC tk_cell two_le len_dp_ge lt_cases)
open Found.Pnp616 (P2 rdF cf_rdC rdF_val)

/-- The cell bits of v in the cell code are the cell of rho v. -/
theorem cell_at (rho : Asg) : forall (n v : Nat), v < n -> tk 2 (dp (v + v) (vC rho n)) = cell (rho v)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, v, h => by
    show tk 2 (dp (v + v) (vC rho n ++ cell (rho n))) = cell (rho v)
    cases lt_cases v n h with
    | inl l =>
      have hl : v + v + 2 <= (vC rho n).length := by rw [len_vC]; exact two_le v n l
      rw [dp_app _ (v + v) _ (Nat.le_trans (Nat.le_add_right _ 2) hl), tk_app _ 2 _ (len_dp_ge _ _ hl)]
      exact cell_at rho n v l
    | inr e =>
      rw [e]
      have hl : n + n = (vC rho n).length := (len_vC rho n).symm
      rw [hl, dp_full, tk_cell]

theorem bq (rho : Asg) (v : Nat) (s : Bool) : beqL (cell (rho v)) [true, s] = litTrue rho (s, v) := by
  show beqL (cell (rho v)) [true, s] = (match rho v with | some b => Found.Pnp62.beqB b s | none => false)
  cases rho v with
  | none => cases s with
    | false => rfl
    | true => rfl
  | some b => cases b with
    | false => cases s with
      | false => rfl
      | true => rfl
    | true => cases s with
      | false => rfl
      | true => rfl

/-- A literal code, or the empty string (no literal left). -/
def LitC (l : List Bool) : Prop := l = [] \/ Exists fun s => Exists fun v => l = s :: tr v

def PL (z : List Bool) : Prop :=
  Exists fun l => Exists fun x => Exists fun r => LitC l /\ z = enc l (enc x r)

theorem pl_e (z : List Bool) (h : PL z) : IsE2 z := by
  have ⟨l, x, r, _, hz⟩ := h
  exact ⟨l, x, r, hz⟩

def sgF (z : List Bool) : List Bool := tk 1 (fE z)
def vF (z : List Bool) : List Bool := dp 1 (fE z)
def prF (z : List Bool) : List Bool := enc (vF z) (enc (fE (sE z)) [])
def litF (z : List Bool) : List Bool := tr (bitv (beqL (rdF (prF z)) (tr 1 ++ sgF z)))

theorem cf_fL : CompF PL fE := cf_mono IsE PL fE cf_fst (fun z h => by
  have ⟨a, b, r, hz⟩ := pl_e z h
  exact ⟨a, enc b r, hz⟩)

theorem cf_sgF : CompF PL sgF := cf_tk2 PL _ _ (cf_one PL) cf_fL (fun _ => 1) (fun _ _ => rfl)
theorem cf_vF : CompF PL vF := cf_dp2 PL _ _ (cf_one PL) cf_fL (fun _ => 1) (fun _ _ => rfl)

theorem vF_val (s : Bool) (v : Nat) (w : List Bool) : vF (enc (s :: tr v) w) = tr v := by
  show dp 1 (fE (enc (s :: tr v) w)) = tr v
  rw [fE_enc]
  exact dp0 (tr v)

theorem sgF_val (s : Bool) (v : Nat) (w : List Bool) : sgF (enc (s :: tr v) w) = [s] := by
  show tk 1 (fE (enc (s :: tr v) w)) = [s]
  rw [fE_enc]
  cases v with
  | zero => rfl
  | succ _ => rfl

theorem vF_lit (l w : List Bool) (h : LitC l) : Exists fun v => vF (enc l w) = tr v := by
  cases h with
  | inl e => rw [e]; exact ⟨0, rfl⟩
  | inr h' =>
    have ⟨s, v, e⟩ := h'
    rw [e]
    exact ⟨v, vF_val s v w⟩

theorem cf_prF : CompF PL prF := cf_pair PL vF _ cf_vF (cf_mono IsE2 PL _ cf_snd pl_e)

theorem cf_litF : CompF PL litF := by
  have cR : CompF PL (fun z => rdF (prF z)) := cf_comp PL P2 prF rdF cf_prF cf_rdC (fun z h => by
    have ⟨l, x, r, hl, hz⟩ := h
    have ⟨v, hv⟩ := vF_lit l (enc x r) hl
    refine ⟨v, x, [], ?_⟩
    show enc (vF z) (enc (fE (sE z)) []) = _
    rw [hz, hv, sE_enc, fE_enc])
  exact cf_eq2 PL _ _ cR (cf_app2 PL _ _ (cf_one PL) cf_sgF)

/-- The value: 1 exactly when the literal is true under rho. -/
theorem litF_val (rho : Asg) (n : Nat) (s : Bool) (v : Nat) (hv : v < n) (r : List Bool) :
    litF (enc (s :: tr v) (enc (vC rho n) r)) = tr (bitv (litTrue rho (s, v))) := by
  show tr (bitv (beqL (rdF (enc (vF (enc (s :: tr v) (enc (vC rho n) r)))
      (enc (fE (sE (enc (s :: tr v) (enc (vC rho n) r)))) []))) (tr 1 ++ sgF (enc (s :: tr v) (enc (vC rho n) r))))) = _
  rw [vF_val, sE_enc, fE_enc, rdF_val, sgF_val, cell_at rho n v hv]
  exact congrArg (fun b => tr (bitv b)) (bq rho v s)

theorem bq0 (o : Option Bool) : beqL (cell o) [true] = false := by
  cases o with
  | none => rfl
  | some b => cases b with
    | false => rfl
    | true => rfl

/-- With no literal left the value is 0, on every cell code. -/
theorem litF_nil (rho : Asg) (n : Nat) (r : List Bool) : litF (enc [] (enc (vC rho n) r)) = tr 0 := by
  show tr (bitv (beqL (rdF (enc (vF (enc [] (enc (vC rho n) r))) (enc (fE (sE (enc [] (enc (vC rho n) r)))) [])))
    (tr 1 ++ sgF (enc [] (enc (vC rho n) r))))) = tr 0
  have e1 : vF (enc [] (enc (vC rho n) r)) = tr 0 := rfl
  have e2 : sgF (enc [] (enc (vC rho n) r)) = [] := rfl
  rw [e1, e2, sE_enc, fE_enc, rdF_val]
  cases n with
  | zero => rfl
  | succ m =>
    have c := cell_at rho (m + 1) 0 (Nat.succ_pos m)
    have e3 : tr 1 ++ ([] : List Bool) = [true] := rfl
    rw [c, e3, bq0]
    rfl

end Found.Pnp617

#print axioms Found.Pnp617.cell_at
#print axioms Found.Pnp617.bq
#print axioms Found.Pnp617.pl_e
#print axioms Found.Pnp617.cf_fL
#print axioms Found.Pnp617.cf_sgF
#print axioms Found.Pnp617.cf_vF
#print axioms Found.Pnp617.vF_val
#print axioms Found.Pnp617.sgF_val
#print axioms Found.Pnp617.cf_prF
#print axioms Found.Pnp617.cf_litF
#print axioms Found.Pnp617.vF_lit
#print axioms Found.Pnp617.bq0
#print axioms Found.Pnp617.litF_nil
#print axioms Found.Pnp617.litF_val
