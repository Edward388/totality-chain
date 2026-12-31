/-
  T330 piece 253. found/Pnp253 -- the clocked universal function (route W, W3 step U3 (b)).

  On w = enc (1^t) (enc (encP P) x) for a program P whose jump targets are at most |P|, uOut
  builds the initial coded state SE 0 P (rs0 x m) with m = |encP P| + 3 (Pnp252), runs the
  coded step t times (Pnp251) and returns the first two bits of the code at the final counter
  together with register 16. These are the values of the register machine run of P on x for
  t steps from the convention Pnp59.inpR (rm_link).
    * trk, tr_snoc, tr_app3, twoT_eq: unary constants and blocks;
    * wf_mono, inv1: the invariant with R = |encP P| + 17, so register 16 exists;
    * UR, uOut, u_val, cf_uOut, rm_link.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp252

namespace Found.Pnp253

open Found.Pnp20 (Ins nthI Cfg run Eqv run_eqv)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp cf_ext)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2)
open Found.Pnp238 (encP)
open Found.Pnp239 (St nthR runD toC run_toC eqv_trans)
open Found.Pnp242 (dropI)
open Found.Pnp243 (encR RR readF read_val cf_read)
open Found.Pnp245 (Tgt WF)
open Found.Pnp246 (SE SR codeE rE se_vals cf_codeE cf_rE)
open Found.Pnp250 (Inv run_inv)
open Found.Pnp251 (RunR runF run_val cf_runF)
open Found.Pnp252 (rs0 twoT nth_rs0 encR_rs0 len_rs0 WFJ wf_of_wfj inv0)

theorem trk (Q : List Bool -> Prop) : forall k : Nat, CompF Q (fun _ => tr k)
  | 0 => cf_nil Q
  | k + 1 => cf_ext Q _ _ (cf_app2 Q (fun _ => tr 1) (fun _ => tr k) (cf_one Q) (trk Q k)) (fun _ _ => rfl)

theorem tr_snoc : forall (n : Nat) (l : List Bool), tr n ++ true :: l = true :: (tr n ++ l)
  | 0, _ => rfl
  | n + 1, l => congrArg (true :: ·) (tr_snoc n l)

theorem tr_app3 (k : Nat) : tr k ++ tr 3 = tr (k + 3) := by
  show tr k ++ true :: true :: true :: [] = true :: true :: true :: tr k
  rw [tr_snoc, tr_snoc, tr_snoc]
  show true :: true :: true :: (tr k ++ []) = _
  rw [Found.Owf125.app_nil']

theorem twoT_eq : forall n : Nat, tr n ++ tr n = twoT n
  | 0 => rfl
  | n + 1 => by
    show true :: (tr n ++ true :: tr n) = true :: true :: twoT n
    rw [tr_snoc, twoT_eq n]

theorem wf_mono (P : List Ins) (R R' : Nat) (h : WF P R) (hR : R <= R') : WF P R' := by
  intro pc i hn
  have ht := h pc i hn
  cases i with
  | push r b => exact Nat.lt_of_lt_of_le ht hR
  | pop r e z o => exact And.intro (Nat.lt_of_lt_of_le ht.1 hR) ht.2
  | jmp l => exact ht

theorem len17 (a : Nat) : 13 + (a + 3 + 1) = a + 17 := by lib_nat

def mP (P : List Ins) : Nat := (encP P).length + 3

theorem inv1 (P : List Ins) (h : WFJ P) (x : List Bool) :
    Inv P ((encP P).length + 17) (0, rs0 x (mP P)) := by
  have ⟨_, _, h3, h4⟩ := inv0 P h x
  have hl : (rs0 x (mP P)).length = (encP P).length + 17 := (len_rs0 x _).trans (len17 _)
  refine And.intro (wf_mono P _ _ (wf_of_wfj P h) (Nat.le_add_right _ _)) (And.intro ?_ (And.intro h3 h4))
  show (encP P).length + 17 <= (rs0 x (mP P)).length
  rw [hl]
  exact Nat.le_refl _

def UR (w : List Bool) : Prop :=
  Exists fun t : Nat => Exists fun P : List Ins => Exists fun x : List Bool => WFJ P /\ w = enc (tr t) (enc (encP P) x)

def tE (w : List Bool) : List Bool := fE w
def cE (w : List Bool) : List Bool := fE (sE w)
def xE (w : List Bool) : List Bool := sE (sE w)
def kE (w : List Bool) : List Bool := tr (cE w).length ++ tr 3
def blk (w : List Bool) : List Bool := kE w ++ kE w
def regs0 (w : List Bool) : List Bool := tr 26 ++ enc (xE w) (blk w)
def st0 (w : List Bool) : List Bool := enc (tr 0) (enc (cE w) (regs0 w))
def fin (w : List Bool) : List Bool := runF (enc (tE w) (st0 w))
def uOut (w : List Bool) : List Bool := enc (tk 2 (codeE (fin w))) (readF (enc (tr 16) (rE (fin w))))

/-- The final state of the run of P on x for t steps. -/
def sT (P : List Ins) (x : List Bool) (t : Nat) : St := runD P t (0, rs0 x (mP P))

theorem st0_val (t : Nat) (P : List Ins) (x : List Bool) :
    enc (tE (enc (tr t) (enc (encP P) x))) (st0 (enc (tr t) (enc (encP P) x))) =
      enc (tr t) (SE 0 P (rs0 x (mP P))) := by
  have h1 : tE (enc (tr t) (enc (encP P) x)) = tr t := fE_enc _ _
  have h2 : cE (enc (tr t) (enc (encP P) x)) = encP P := by
    show fE (sE (enc (tr t) (enc (encP P) x))) = _
    rw [sE_enc, fE_enc]
  have h3 : xE (enc (tr t) (enc (encP P) x)) = x := by
    show sE (sE (enc (tr t) (enc (encP P) x))) = _
    rw [sE_enc, sE_enc]
  have hb : blk (enc (tr t) (enc (encP P) x)) = twoT (mP P) := by
    show (tr (cE _).length ++ tr 3) ++ (tr (cE _).length ++ tr 3) = _
    rw [h2, tr_app3]
    exact twoT_eq _
  show enc (tE _) (enc (tr 0) (enc (cE _) (tr 26 ++ enc (xE _) (blk _)))) = enc (tr t) (enc (tr 0) (enc (encP P) (encR (rs0 x (mP P)))))
  rw [h1, h2, h3, hb, encR_rs0]
  rfl

theorem fin_val (t : Nat) (P : List Ins) (h : WFJ P) (x : List Bool) :
    fin (enc (tr t) (enc (encP P) x)) = SE (sT P x t).1 P (sT P x t).2 := by
  show runF (enc (tE _) (st0 _)) = _
  rw [st0_val]
  exact run_val t P _ (0, rs0 x (mP P)) (inv1 P h x)

theorem u_val (t : Nat) (P : List Ins) (h : WFJ P) (x : List Bool) :
    uOut (enc (tr t) (enc (encP P) x)) = enc (tk 2 (encP (dropI (sT P x t).1 P))) (nthR (sT P x t).2 16) := by
  have hI := (run_inv P _ t _ (inv1 P h x)).1
  have hv := se_vals (sT P x t).1 P (sT P x t).2 hI.2.2.1
  have h16 : 16 < (sT P x t).2.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_left 17 _)) hI.2.1
  show enc (tk 2 (codeE (fin _))) (readF (enc (tr 16) (rE (fin _)))) = _
  rw [fin_val t P h x, hv.2.2.2, hv.2.2.1, read_val 16 _ h16]

theorem ur_isE (w : List Bool) (h : UR w) : IsE w :=
  match h with
  | Exists.intro t (Exists.intro _ (Exists.intro _ hr)) => Exists.intro (tr t) (Exists.intro _ hr.2)

theorem ur_isE2 (w : List Bool) (h : UR w) : IsE (sE w) :=
  match h with
  | Exists.intro t (Exists.intro P (Exists.intro x hr)) => by
    rw [hr.2, sE_enc]; exact Exists.intro (encP P) (Exists.intro x rfl)

theorem fin_sr (w : List Bool) (h : UR w) : SR (fin w) :=
  match h with
  | Exists.intro t (Exists.intro P (Exists.intro x hr)) => by
    rw [hr.2, fin_val t P hr.1 x]
    have hI := (run_inv P _ t _ (inv1 P hr.1 x)).1
    exact Exists.intro _ (Exists.intro P (Exists.intro _ (And.intro hI.2.2.1 (And.intro hI.2.2.2 rfl))))

theorem cf_fin : CompF UR fin := by
  have cS : CompF UR sE := cf_mono IsE UR sE cf_drop ur_isE
  have cT : CompF UR tE := cf_mono IsE UR fE cf_fst ur_isE
  have cC : CompF UR cE := cf_comp UR IsE sE fE cS cf_fst ur_isE2
  have cX : CompF UR xE := cf_comp UR IsE sE sE cS cf_drop ur_isE2
  have cK : CompF UR kE :=
    cf_app2 UR _ _ (cf_comp UR (fun _ => True) cE (fun y => tr y.length) cC (cf_len _) (fun _ _ => True.intro)) (trk UR 3)
  have cB : CompF UR blk := cf_app2 UR kE kE cK cK
  have cR : CompF UR regs0 := cf_app2 UR _ _ (trk UR 26) (cf_cons2 UR xE blk cX cB)
  have c0 : CompF UR st0 := cf_cons2 UR _ _ (trk UR 0) (cf_cons2 UR cE regs0 cC cR)
  exact cf_comp UR RunR (fun w => enc (tE w) (st0 w)) runF (cf_cons2 UR tE st0 cT c0) cf_runF (fun w hw =>
    match hw with
    | Exists.intro t (Exists.intro P (Exists.intro x hr)) => by
      rw [hr.2, st0_val]
      exact Exists.intro t (Exists.intro P (Exists.intro _ (Exists.intro (0, rs0 x (mP P)) (And.intro (inv1 P hr.1 x) rfl)))))

theorem cf_uOut : CompF UR uOut := by
  have cF := cf_fin
  have cCode : CompF UR (fun w => codeE (fin w)) := cf_comp UR SR fin codeE cF cf_codeE fin_sr
  have cTk : CompF UR (fun w => tk 2 (codeE (fin w))) :=
    cf_tk2 UR (fun _ => tr 2) _ (trk UR 2) cCode (fun _ => 2) (fun _ _ => rfl)
  have cRE : CompF UR (fun w => rE (fin w)) := cf_comp UR SR fin rE cF cf_rE fin_sr
  have cRd : CompF UR (fun w => readF (enc (tr 16) (rE (fin w)))) :=
    cf_comp UR RR (fun w => enc (tr 16) (rE (fin w))) readF (cf_cons2 UR _ _ (trk UR 16) cRE) cf_read (fun w hw =>
      match hw with
      | Exists.intro t (Exists.intro P (Exists.intro x hr)) => by
        rw [hr.2, fin_val t P hr.1 x]
        have hI : Inv P _ (sT P x t) := (run_inv P _ t _ (inv1 P hr.1 x)).1
        rw [(se_vals (sT P x t).1 P (sT P x t).2 hI.2.2.1).2.2.1]
        exact Exists.intro 16 (Exists.intro _ (And.intro
          (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_left 17 _)) hI.2.1) rfl)))
  exact cf_cons2 UR _ _ cTk cRd

/-- The coded run is the register machine run from the input convention. -/
theorem rm_link (P : List Ins) (x : List Bool) (t : Nat) :
    Eqv (run P t (Cfg.mk 0 (Found.Pnp59.inpR x))) (toC (sT P x t)) := by
  have h0 : Eqv (Cfg.mk 0 (Found.Pnp59.inpR x)) (toC (0, rs0 x (mP P))) :=
    And.intro rfl (fun i => (nth_rs0 x (mP P) i).symm)
  exact eqv_trans _ _ _ (run_eqv P t _ _ h0) (run_toC P t _)

end Found.Pnp253

#print axioms Found.Pnp253.trk
#print axioms Found.Pnp253.tr_snoc
#print axioms Found.Pnp253.tr_app3
#print axioms Found.Pnp253.twoT_eq
#print axioms Found.Pnp253.wf_mono
#print axioms Found.Pnp253.len17
#print axioms Found.Pnp253.inv1
#print axioms Found.Pnp253.st0_val
#print axioms Found.Pnp253.fin_val
#print axioms Found.Pnp253.u_val
#print axioms Found.Pnp253.fin_sr
#print axioms Found.Pnp253.cf_fin
#print axioms Found.Pnp253.cf_uOut
#print axioms Found.Pnp253.rm_link
#print axioms Found.Pnp253.ur_isE
#print axioms Found.Pnp253.ur_isE2
