/-
  T330 piece 662. found/Pnp662 -- the leaf test and the leaf value of the search nodes are
  computed on codes (route W, algorithmic side: lfB and vB of Pnp654.tree_rm for the search nodes
  of Pnp658).

  A search node (F, n, (t, rho)) is coded cdN = enc (cF F) (enc (1^n) (enc (1^t) (vC rho n))).
  Its parts are read with the total projections fET and sET (pN). The first open clause is
  Pnp620.foF, its open literals Pnp621.unF; the node is a leaf when t = 0, no clause is open or no
  literal is open (lfB), and the leaf value 2^(free rho n) is Pnp627.addF on Pnp624.frF (vB).
  On the nodes whose clauses use variables below n (DomN) both agree with Pnp655 (lfB_val, vB_val),
  and both are computed on the codes of DomN (cf_lfB, cf_vB).
    * cdN, DomN, q1, q2, q3, q4, foN, unN, lfB, vB;
    * pN, enc_pos, dp_foC, lfB_val, vB_val, cf_q, cf_foN, cf_unN, cf_lenF, cf_lfB, cf_vB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp661

namespace Found.Pnp662

open Found.RootComp (Clause CNF)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono fE sE fE_enc sE_enc)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_one cf_cons2)
open Found.Owf283 (cf_selS)
open Found.Owf305 (bitv)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp327 (uns firstOpen free)
open Found.Pnp611 (val val_addP)
open Found.Pnp614 (cCl cF)
open Found.Pnp615 (vC)
open Found.Pnp618 (sET sET_val cf_sET)
open Found.Pnp620 (foC foF cf_foF foF_val AllF RF)
open Found.Pnp621 (unF cf_unF unF_val)
open Found.Pnp619 (RC)
open Found.Pnp622 (dp1)
open Found.Pnp624 (frF cf_frF frF_val)
open Found.Pnp627 (addF cf_addF addF_val PA)
open Found.Pnp628 (fo_shape firstOpen_mem)
open Found.Pnp648 (PC)
open Found.Pnp655 (lfU lfO1 vO1 lfS vS)
open Found.Pnp658 (SN)

/-- The code of a search node. -/
def cdN (z : SN) : List Bool := enc (cF z.1) (enc (tr z.2.1) (enc (tr z.2.2.1) (vC z.2.2.2 z.2.1)))

/-- The nodes whose clauses use variables below n. -/
def DomN (z : SN) : Prop := AllF z.2.1 z.1

def q1 (w : List Bool) : List Bool := fET w
def q2 (w : List Bool) : List Bool := fET (sET w)
def q3 (w : List Bool) : List Bool := fET (sET (sET w))
def q4 (w : List Bool) : List Bool := sET (sET (sET w))

theorem pN (F : CNF) (n t : Nat) (rho : Found.Pnp607.Asg) :
    q1 (cdN (F, (n, (t, rho)))) = cF F /\ q2 (cdN (F, (n, (t, rho)))) = tr n /\
    q3 (cdN (F, (n, (t, rho)))) = tr t /\ q4 (cdN (F, (n, (t, rho)))) = vC rho n := by
  refine ⟨fET_enc _ _, ?_, ?_, ?_⟩
  · show fET (sET (enc (cF F) (enc (tr n) (enc (tr t) (vC rho n))))) = tr n
    rw [sET_val, sE_enc, fET_enc]
  · show fET (sET (sET (enc (cF F) (enc (tr n) (enc (tr t) (vC rho n)))))) = tr t
    rw [sET_val, sET_val, sE_enc, sE_enc, fET_enc]
  · show sET (sET (sET (enc (cF F) (enc (tr n) (enc (tr t) (vC rho n)))))) = vC rho n
    rw [sET_val, sET_val, sET_val, sE_enc, sE_enc, sE_enc]

def foN (w : List Bool) : List Bool := foF (enc (q1 w) (enc (q4 w) []))
def unN (w : List Bool) : List Bool := unF (enc (dp 1 (foN w)) (enc (q4 w) []))

/-- The leaf test: 1 when t = 0, no clause is open or no literal is open. -/
def lfB (w : List Bool) : List Bool :=
  selE (tr 1) (selE (tr 1) (selE (tr 1) [] (unN w).length 0) (foN w).length 0) (q3 w).length 0

/-- The leaf value: 2^(free) in binary at a satisfied node, 0 otherwise. -/
def vB (w : List Bool) : List Bool :=
  selE [] (selE (addF (enc (frF (q4 w)) (enc [] []))) [] (foN w).length 0) (q3 w).length 0

theorem enc_pos (a b : List Bool) : 0 < (enc a b).length := by
  rw [enc_len]
  exact Nat.lt_of_lt_of_le (Nat.succ_pos 1) (Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_add_right _ _))

theorem dp_foC : forall o : Option Clause, Exists fun ls => dp 1 (foC o) = cCl ls
  | none => ⟨[], rfl⟩
  | some C => ⟨C, dp1 true (cCl C)⟩

theorem lfB_val (F : CNF) (n t : Nat) (rho : Found.Pnp607.Asg) (h : AllF n F) :
    lfB (cdN (F, (n, (t, rho)))) = tr (bitv (lfS F (t, rho))) := by
  have ⟨p1, _, p3, p4⟩ := pN F n t rho
  show selE (tr 1) (selE (tr 1) (selE (tr 1) [] (unF (enc (dp 1 (foF (enc (q1 (cdN (F, (n, (t, rho)))))
    (enc (q4 (cdN (F, (n, (t, rho))))) [])))) (enc (q4 (cdN (F, (n, (t, rho))))) []))).length 0)
    (foF (enc (q1 (cdN (F, (n, (t, rho))))) (enc (q4 (cdN (F, (n, (t, rho))))) []))).length 0)
    (q3 (cdN (F, (n, (t, rho))))).length 0 = _
  rw [p1, p3, p4]
  cases t with
  | zero => exact sel_le _ _ 0 0 (Nat.le_refl 0)
  | succ t' =>
    have hx : 0 < (tr (t' + 1)).length := Nat.succ_pos _
    rw [sel_gt _ _ _ 0 hx, foF_val rho n F h]
    show _ = tr (bitv (lfO1 rho (firstOpen rho F)))
    cases e : firstOpen rho F with
    | none => exact sel_le _ _ 0 0 (Nat.le_refl 0)
    | some C =>
      have hy : 0 < (foC (some C)).length := Nat.succ_pos _
      rw [sel_gt _ _ _ 0 hy]
      have ed : dp 1 (foC (some C)) = cCl C := dp1 true (cCl C)
      rw [ed, unF_val rho n C (firstOpen_mem rho n C F h e)]
      show _ = tr (bitv (lfU (uns rho C)))
      cases eu : uns rho C with
      | nil => exact sel_le _ _ 0 0 (Nat.le_refl 0)
      | cons l ls =>
        have hz : 0 < (cCl (l :: ls)).length := enc_pos _ _
        rw [sel_gt _ _ _ 0 hz]
        rfl

theorem vB_val (F : CNF) (n t : Nat) (rho : Found.Pnp607.Asg) (h : AllF n F) :
    val (vB (cdN (F, (n, (t, rho))))) = vS F n (t, rho) := by
  have ⟨p1, _, p3, p4⟩ := pN F n t rho
  show val (selE [] (selE (addF (enc (frF (q4 (cdN (F, (n, (t, rho)))))) (enc [] []))) []
    (foF (enc (q1 (cdN (F, (n, (t, rho))))) (enc (q4 (cdN (F, (n, (t, rho))))) []))).length 0)
    (q3 (cdN (F, (n, (t, rho))))).length 0) = _
  rw [p1, p3, p4]
  cases t with
  | zero =>
    have h0 : (tr 0).length <= 0 := Nat.le_refl 0
    rw [sel_le _ _ _ 0 h0]
    rfl
  | succ t' =>
    have hx : 0 < (tr (t' + 1)).length := Nat.succ_pos _
    rw [sel_gt _ _ _ 0 hx, foF_val rho n F h]
    show _ = vO1 n rho (firstOpen rho F)
    cases firstOpen rho F with
    | none =>
      have h0 : (foC none).length <= 0 := Nat.le_refl 0
      rw [sel_le _ _ _ 0 h0, frF_val, addF_val, val_addP]
      exact Nat.zero_add _
    | some C =>
      have hy : 0 < (foC (some C)).length := Nat.succ_pos _
      rw [sel_gt _ _ _ 0 hy]
      rfl

theorem cf_q (P : List Bool -> Prop) : CompF P q1 /\ CompF P q2 /\ CompF P q3 /\ CompF P q4 := by
  have t1 : CompF P fET := cf_mono (fun _ => True) _ _ cf_fET (fun _ _ => True.intro)
  have s1 : CompF P sET := cf_mono (fun _ => True) _ _ cf_sET (fun _ _ => True.intro)
  have s2 : CompF P (fun w => sET (sET w)) := cf_comp _ (fun _ => True) _ sET s1 cf_sET (fun _ _ => True.intro)
  have s3 : CompF P (fun w => sET (sET (sET w))) := cf_comp _ (fun _ => True) _ sET s2 cf_sET (fun _ _ => True.intro)
  exact ⟨t1, cf_comp _ (fun _ => True) _ fET s1 cf_fET (fun _ _ => True.intro),
    cf_comp _ (fun _ => True) _ fET s2 cf_fET (fun _ _ => True.intro), s3⟩

theorem cf_foN : CompF (PC cdN DomN) foN := by
  have ⟨c1, _, _, c4⟩ := cf_q (PC cdN DomN)
  exact cf_comp _ RF _ foF (cf_cons2 _ _ _ c1 (cf_cons2 _ _ _ c4 (cf_nil _))) cf_foF (fun w hw => by
    have ⟨⟨F, n, t, rho⟩, _, e⟩ := hw
    have ⟨p1, _, _, p4⟩ := pN F n t rho
    show RF (enc (q1 w) (enc (q4 w) []))
    rw [e, p1, p4]
    exact ⟨F, _, rfl⟩)

theorem cf_unN : CompF (PC cdN DomN) unN := by
  have ⟨_, _, _, c4⟩ := cf_q (PC cdN DomN)
  have cD : CompF (PC cdN DomN) (fun w => dp 1 (foN w)) :=
    Found.Owf275.cf_dp2 _ (fun _ => tr 1) _ (cf_one _) cf_foN (fun _ => 1) (fun _ _ => rfl)
  exact cf_comp _ RC _ unF (cf_cons2 _ _ _ cD (cf_cons2 _ _ _ c4 (cf_nil _))) cf_unF (fun w hw => by
    have ⟨⟨F, n, t, rho⟩, _, e⟩ := hw
    have ⟨p1, _, _, p4⟩ := pN F n t rho
    have ⟨o, ho⟩ := fo_shape F (vC rho n)
    have ⟨ls, hl⟩ := dp_foC o
    show RC (enc (dp 1 (foF (enc (q1 w) (enc (q4 w) [])))) (enc (q4 w) []))
    rw [e, p1, p4, ho, hl]
    exact ⟨ls, _, rfl⟩)

theorem cf_lenF (P : List Bool -> Prop) (g : List Bool -> List Bool) (cg : CompF P g) : CompF P (fun w => tr (g w).length) :=
  cf_comp _ (fun _ => True) _ (fun y => tr y.length) cg (cf_len _) (fun _ _ => True.intro)

theorem cf_lfB : CompF (PC cdN DomN) lfB := by
  have ⟨_, _, c3, _⟩ := cf_q (PC cdN DomN)
  have s1 := cf_selS _ (fun _ => tr 1) (fun _ => []) (fun w => (unN w).length) (fun _ => 0) (cf_one _) (cf_nil _)
    (cf_lenF _ _ cf_unN) (cf_nil _)
  have s2 := cf_selS _ (fun _ => tr 1) _ (fun w => (foN w).length) (fun _ => 0) (cf_one _) s1 (cf_lenF _ _ cf_foN) (cf_nil _)
  exact cf_ext _ _ _ (cf_selS _ (fun _ => tr 1) _ (fun w => (q3 w).length) (fun _ => 0) (cf_one _) s2 (cf_lenF _ _ c3) (cf_nil _))
    (fun _ _ => rfl)

theorem cf_vB : CompF (PC cdN DomN) vB := by
  have ⟨_, _, c3, c4⟩ := cf_q (PC cdN DomN)
  have cR : CompF (PC cdN DomN) (fun w => frF (q4 w)) := cf_comp _ (fun _ => True) _ frF c4 cf_frF (fun _ _ => True.intro)
  have cA : CompF (PC cdN DomN) (fun w => addF (enc (frF (q4 w)) (enc [] []))) :=
    cf_comp _ PA _ addF (cf_cons2 _ _ _ cR (cf_cons2 _ _ _ (cf_nil _) (cf_nil _))) cf_addF (fun w hw => by
      have ⟨⟨F, n, t, rho⟩, _, e⟩ := hw
      have ⟨_, _, _, p4⟩ := pN F n t rho
      show PA (enc (frF (q4 w)) (enc [] []))
      rw [e, p4, frF_val]
      exact ⟨_, _, rfl⟩)
  have s1 := cf_selS _ _ (fun _ => []) (fun w => (foN w).length) (fun _ => 0) cA (cf_nil _) (cf_lenF _ _ cf_foN) (cf_nil _)
  exact cf_ext _ _ _ (cf_selS _ (fun _ => []) _ (fun w => (q3 w).length) (fun _ => 0) (cf_nil _) s1 (cf_lenF _ _ c3) (cf_nil _))
    (fun _ _ => rfl)

end Found.Pnp662

#print axioms Found.Pnp662.pN
#print axioms Found.Pnp662.enc_pos
#print axioms Found.Pnp662.dp_foC
#print axioms Found.Pnp662.lfB_val
#print axioms Found.Pnp662.vB_val
#print axioms Found.Pnp662.cf_q
#print axioms Found.Pnp662.cf_foN
#print axioms Found.Pnp662.cf_unN
#print axioms Found.Pnp662.cf_lenF
#print axioms Found.Pnp662.cf_lfB
#print axioms Found.Pnp662.cf_vB
