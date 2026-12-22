/-
  T330 piece 2459. found/Pnp2459 -- the token scanner in polynomial time (M8, BF of phi0 step 3).

  A scanner state (p, r) with header width W is encoded as encV W (p, r) = enc 1^p (enc r (enc 1^W [])). The step gV
  reads the phase as a length, the first bit with lead and tk, and chooses with selE only, so it is computed on all
  inputs (cf_gV); gV_ok: gV (encV W s) = encV W (stepV W s). The scanner never grows its rest, so |y| + 2 steps from
  the start state stay below 8 |y| + 20 bits and the truncated loop of Pnp2457 runs it uncut (okC_eq). Hence the
  acceptance bit okS of Pnp2458, which is true exactly when prs y succeeds, is a polynomial-time Boolean (bf_okS).
    * mkV, encV, phO, rO, wtO, pjV, failV, br0, br1, br2, gV, gV_ok, step_bd, run_bd, iter_enc, lead_le, len_encV,
      cf_wtO, cf_gV, c0V, Bv, okC, okC_eq, cf_c0V, bf_okS.
  CIC dependence: none.
-/
import found.Pnp2458
import found.Pnp1032

namespace Found.Pnp2459

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_app2 cf_cons2)
open Found.Owf275 (cf_dp2)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp271 (cf_const)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp266 (wR wR_enc cf_wR)
open Found.Pnp1010 (BF cf_sel bf_beq)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2445 (cf_tkK cf_dpK cf_leadOf cf_succ)
open Found.Pnp2457 (stT iterT_val cf_loopT)
open Found.Pnp2458 (stepV runV okS)

def mkV (p : Nat) (r Wt : List Bool) : List Bool := enc (tr p) (enc r (enc Wt []))

def encV (W : Nat) (s : Prod Nat (List Bool)) : List Bool := mkV s.1 s.2 (tr W)

def phO (z : List Bool) : Nat := (fET z).length
def rO (z : List Bool) : List Bool := fET (wR z)
def wtO (z : List Bool) : List Bool := fET (wR (wR z))

theorem pjV (W p : Nat) (r : List Bool) : phO (encV W (p, r)) = p /\ rO (encV W (p, r)) = r /\ wtO (encV W (p, r)) = tr W := by
  refine ⟨?_, ?_, ?_⟩
  · show (fET (enc (tr p) _)).length = p
    rw [fET_enc, Found.Owf147.tr_len]
  · show fET (wR (enc (tr p) (enc r _))) = r
    rw [wR_enc, fET_enc]
  · show fET (wR (wR (enc (tr p) (enc r (enc (tr W) []))))) = tr W
    rw [wR_enc, wR_enc, fET_enc]

def failV (z : List Bool) : List Bool := mkV 3 [] (wtO z)

def br0 (z : List Bool) : List Bool :=
  selE (failV z) (selE (mkV 2 (dp 1 (rO z)) (wtO z)) (mkV 1 (dp 1 (rO z)) (wtO z)) (lead (tk 1 (rO z))) 0)
    (tk 1 (rO z)).length 0

def br1 (z : List Bool) : List Bool :=
  selE (failV z)
    (selE (mkV 0 (dp 1 (rO z)) (wtO z))
      (selE (failV z) (mkV 1 (dp ((wtO z ++ wtO z).length + 1) (dp 1 (rO z))) (wtO z))
        (dp 1 (rO z)).length (wtO z ++ wtO z).length)
      (lead (tk 1 (rO z))) 0)
    (tk 1 (rO z)).length 0

def br2 (z : List Bool) : List Bool := selE (mkV 2 [] (wtO z)) (failV z) (tk 1 (rO z)).length 0

def gV (z : List Bool) : List Bool := selE (br0 z) (selE (br1 z) (selE (br2 z) (failV z) (phO z) 2) (phO z) 1) (phO z) 0

theorem pos1 (b : Bool) (r : List Bool) : 0 < (tk 1 (b :: r)).length := by
  show 0 < (b :: tk 0 r).length
  exact Nat.zero_lt_succ _

theorem lz (r : List Bool) : lead (tk 1 (false :: r)) <= 0 := by
  show lead (false :: tk 0 r) <= 0
  exact Nat.le_refl 0

theorem lp (r : List Bool) : 0 < lead (tk 1 (true :: r)) := by
  show 0 < lead (tk 0 r) + 1
  exact Nat.zero_lt_succ _

theorem ww (W : Nat) : (tr W ++ tr W).length = W + W := by
  rw [Found.Pnp2398.len_appG, Found.Owf147.tr_len]

theorem lt03 (n : Nat) : 0 < n + 3 := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_add_left 3 n)
theorem lt13 (n : Nat) : 1 < n + 3 := Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) (Nat.le_add_left 3 n)
theorem lt23 (n : Nat) : 2 < n + 3 := Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 n)

theorem gV_ok (W : Nat) : forall s : Prod Nat (List Bool), gV (encV W s) = encV W (stepV W s)
  | (0, []) => by
    unfold gV br0 failV
    rw [(pjV W 0 []).1, (pjV W 0 []).2.1, (pjV W 0 []).2.2, sel_le _ _ 0 0 (Nat.le_refl 0),
      sel_le _ _ (tk 1 ([] : List Bool)).length 0 (Nat.le_refl 0)]
    rfl
  | (0, false :: r) => by
    unfold gV br0 failV
    rw [(pjV W 0 (false :: r)).1, (pjV W 0 (false :: r)).2.1, (pjV W 0 (false :: r)).2.2,
      sel_le _ _ 0 0 (Nat.le_refl 0), sel_gt _ _ (tk 1 (false :: r)).length 0 (pos1 false r),
      sel_le _ _ (lead (tk 1 (false :: r))) 0 (lz r)]
    show mkV 2 (dp 0 r) (tr W) = mkV 2 r (tr W)
    rw [Found.Pnp2437.dp0]
  | (0, true :: r) => by
    unfold gV br0 failV
    rw [(pjV W 0 (true :: r)).1, (pjV W 0 (true :: r)).2.1, (pjV W 0 (true :: r)).2.2,
      sel_le _ _ 0 0 (Nat.le_refl 0), sel_gt _ _ (tk 1 (true :: r)).length 0 (pos1 true r),
      sel_gt _ _ (lead (tk 1 (true :: r))) 0 (lp r)]
    show mkV 1 (dp 0 r) (tr W) = mkV 1 r (tr W)
    rw [Found.Pnp2437.dp0]
  | (1, []) => by
    unfold gV br1 failV
    rw [(pjV W 1 []).1, (pjV W 1 []).2.1, (pjV W 1 []).2.2, sel_gt _ _ 1 0 (Nat.zero_lt_succ 0),
      sel_le _ _ 1 1 (Nat.le_refl 1), sel_le _ _ (tk 1 ([] : List Bool)).length 0 (Nat.le_refl 0)]
    rfl
  | (1, false :: r) => by
    unfold gV br1 failV
    rw [(pjV W 1 (false :: r)).1, (pjV W 1 (false :: r)).2.1, (pjV W 1 (false :: r)).2.2,
      sel_gt _ _ 1 0 (Nat.zero_lt_succ 0), sel_le _ _ 1 1 (Nat.le_refl 1),
      sel_gt _ _ (tk 1 (false :: r)).length 0 (pos1 false r),
      sel_le _ _ (lead (tk 1 (false :: r))) 0 (lz r)]
    show mkV 0 (dp 0 r) (tr W) = mkV 0 r (tr W)
    rw [Found.Pnp2437.dp0]
  | (1, true :: r) => by
    unfold gV br1 failV
    rw [(pjV W 1 (true :: r)).1, (pjV W 1 (true :: r)).2.1, (pjV W 1 (true :: r)).2.2,
      sel_gt _ _ 1 0 (Nat.zero_lt_succ 0), sel_le _ _ 1 1 (Nat.le_refl 1),
      sel_gt _ _ (tk 1 (true :: r)).length 0 (pos1 true r),
      sel_gt _ _ (lead (tk 1 (true :: r))) 0 (lp r), ww W,
      show dp 1 (true :: r) = r from Found.Pnp2437.dp0 r]
    show _ = encV W (cond (Nat.ble (W + W + 1) r.length) (1, dp (W + W + 1) r) (3, []))
    cases hb : Nat.ble (W + W + 1) r.length with
    | true =>
      rw [sel_gt _ _ r.length (W + W) (Nat.le_of_ble_eq_true hb)]
      rfl
    | false =>
      have hle : r.length <= W + W := by
        cases Nat.lt_or_ge r.length (W + W + 1) with
        | inl h => exact Nat.le_of_lt_succ h
        | inr h =>
          rw [Nat.ble_eq_true_of_le h] at hb
          exact Bool.noConfusion hb
      rw [sel_le _ _ r.length (W + W) hle]
      rfl
  | (2, []) => by
    unfold gV br2 failV
    rw [(pjV W 2 []).1, (pjV W 2 []).2.1, (pjV W 2 []).2.2, sel_gt _ _ 2 0 (Nat.zero_lt_succ 1),
      sel_gt _ _ 2 1 (Nat.lt_succ_self 1), sel_le _ _ 2 2 (Nat.le_refl 2),
      sel_le _ _ (tk 1 ([] : List Bool)).length 0 (Nat.le_refl 0)]
    rfl
  | (2, b :: r) => by
    unfold gV br2 failV
    rw [(pjV W 2 (b :: r)).1, (pjV W 2 (b :: r)).2.1, (pjV W 2 (b :: r)).2.2, sel_gt _ _ 2 0 (Nat.zero_lt_succ 1),
      sel_gt _ _ 2 1 (Nat.lt_succ_self 1), sel_le _ _ 2 2 (Nat.le_refl 2),
      sel_gt _ _ (tk 1 (b :: r)).length 0 (pos1 b r)]
    rfl
  | (n + 3, r) => by
    unfold gV failV
    rw [(pjV W (n + 3) r).1, (pjV W (n + 3) r).2.2, sel_gt _ _ (n + 3) 0 (lt03 n), sel_gt _ _ (n + 3) 1 (lt13 n),
      sel_gt _ _ (n + 3) 2 (lt23 n)]
    rfl

theorem step_bd (W : Nat) : forall s : Prod Nat (List Bool), s.1 <= 3 ->
    (stepV W s).1 <= 3 /\ (stepV W s).2.length <= s.2.length
  | (0, []), _ => ⟨Nat.le_refl 3, Nat.le_refl 0⟩
  | (0, false :: _), _ => ⟨Nat.le_succ_of_le (Nat.le_refl 2), Nat.le_succ _⟩
  | (0, true :: _), _ => ⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_succ _⟩
  | (1, []), _ => ⟨Nat.le_refl 3, Nat.le_refl 0⟩
  | (1, false :: _), _ => ⟨Nat.zero_le 3, Nat.le_succ _⟩
  | (1, true :: r), _ => by
    show (cond (Nat.ble (W + W + 1) r.length) (1, dp (W + W + 1) r) (3, [])).1 <= 3 /\
      (cond (Nat.ble (W + W + 1) r.length) (1, dp (W + W + 1) r) (3, [])).2.length <= r.length + 1
    cases Nat.ble (W + W + 1) r.length with
    | true => exact ⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_trans (Found.Pnp246.dp_len _ r) (Nat.le_succ _)⟩
    | false => exact ⟨Nat.le_refl 3, Nat.zero_le _⟩
  | (2, []), _ => ⟨Nat.le_succ 2, Nat.le_refl 0⟩
  | (2, _ :: _), _ => ⟨Nat.le_refl 3, Nat.zero_le _⟩
  | (_ + 3, _), _ => ⟨Nat.le_refl 3, Nat.zero_le _⟩

theorem run_bd (W : Nat) : forall (n : Nat) (s : Prod Nat (List Bool)), s.1 <= 3 ->
    (runV W n s).1 <= 3 /\ (runV W n s).2.length <= s.2.length
  | 0, _, h => ⟨h, Nat.le_refl _⟩
  | n + 1, s, h => by
    have ⟨a, b⟩ := step_bd W s h
    have ⟨c, d⟩ := run_bd W n (stepV W s) a
    exact ⟨c, Nat.le_trans d b⟩

theorem iter_enc (W : Nat) : forall (n : Nat) (s : Prod Nat (List Bool)), iterL gV n (encV W s) = encV W (runV W n s)
  | 0, _ => rfl
  | n + 1, s => by
    show iterL gV n (gV (encV W s)) = encV W (runV W n (stepV W s))
    rw [gV_ok]
    exact iter_enc W n (stepV W s)

theorem lead_le : forall l : List Bool, lead l <= l.length
  | [] => Nat.le_refl 0
  | false :: _ => Nat.zero_le _
  | true :: l => Nat.succ_le_succ (lead_le l)

theorem len_encV (W p : Nat) (r : List Bool) :
    (encV W (p, r)).length = p + p + 2 + (r.length + r.length + 2 + (W + W + 2 + 0)) := by
  show (enc (tr p) (enc r (enc (tr W) []))).length = _
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len, Found.Owf147.tr_len]
  rfl

theorem bnd (p r W n : Nat) (hp : p <= 3) (hr : r <= n) (hW : W <= n) :
    p + p + 2 + (r + r + 2 + (W + W + 2 + 0)) <= 8 * n + 20 := by
  have h1 : p + p + 2 + (r + r + 2 + (W + W + 2 + 0)) <= 3 + 3 + 2 + (n + n + 2 + (n + n + 2 + 0)) :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hp hp) 2)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hr hr) 2)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hW hW) 2) 0))
  exact Nat.le_trans h1 (Found.Pnp2448.le_of_add _ _ (4 * n + 8) (by lib_nat))

def cf_T := (fun _ : List Bool => True)

theorem cf_rO : CompF (fun _ => True) rO := cf_comp _ (fun _ => True) wR fET cf_wR cf_fET (fun _ _ => True.intro)

theorem cf_wtO : CompF (fun _ => True) wtO :=
  cf_comp _ (fun _ => True) (fun z => wR (wR z)) fET (cf_comp _ (fun _ => True) wR wR cf_wR cf_wR (fun _ _ => True.intro))
    cf_fET (fun _ _ => True.intro)

theorem cf_mkV (p : Nat) (R : List Bool -> List Bool) (cR : CompF (fun _ => True) R) :
    CompF (fun _ => True) (fun z => mkV p (R z) (wtO z)) :=
  cf_cons2 _ _ _ (cf_const _ (tr p)) (cf_cons2 _ _ _ cR (cf_cons2 _ _ _ cf_wtO (cf_nil _)))

theorem cf_gV : CompF (fun _ => True) gV := by
  have cR := cf_rO
  have cPh : CompF (fun _ => True) (fun z => tr (phO z)) := cf_lenOf _ fET cf_fET
  have cE : CompF (fun _ => True) (fun z => tr (tk 1 (rO z)).length) := cf_lenOf _ _ (cf_tkK 1 _ cR)
  have cB : CompF (fun _ => True) (fun z => tr (lead (tk 1 (rO z)))) := cf_leadOf _ (cf_tkK 1 _ cR)
  have cD1 : CompF (fun _ => True) (fun z => dp 1 (rO z)) := cf_dpK 1 _ cR
  have cD1l : CompF (fun _ => True) (fun z => tr (dp 1 (rO z)).length) := cf_lenOf _ _ cD1
  have cWW : CompF (fun _ => True) (fun z => tr (wtO z ++ wtO z).length) :=
    cf_lenOf _ _ (cf_app2 _ _ _ cf_wtO cf_wtO)
  have cWW1 : CompF (fun _ => True) (fun z => tr ((wtO z ++ wtO z).length + 1)) := cf_succ _ cWW
  have cDL : CompF (fun _ => True) (fun z => dp ((wtO z ++ wtO z).length + 1) (dp 1 (rO z))) :=
    cf_dp2 _ _ _ cWW1 cD1 (fun z => (wtO z ++ wtO z).length + 1) (fun _ _ => rfl)
  have cF : CompF (fun _ => True) failV := cf_mkV 3 _ (cf_nil _)
  have c0 : CompF (fun _ => True) (fun _ => tr 0) := cf_const _ (tr 0)
  have c1 : CompF (fun _ => True) (fun _ => tr 1) := cf_const _ (tr 1)
  have c2 : CompF (fun _ => True) (fun _ => tr 2) := cf_const _ (tr 2)
  have cB0 : CompF (fun _ => True) br0 :=
    cf_sel _ _ _ _ _ cF (cf_sel _ _ _ _ _ (cf_mkV 2 _ cD1) (cf_mkV 1 _ cD1) cB c0) cE c0
  have cB1 : CompF (fun _ => True) br1 :=
    cf_sel _ _ _ _ _ cF (cf_sel _ _ _ _ _ (cf_mkV 0 _ cD1) (cf_sel _ _ _ _ _ cF (cf_mkV 1 _ cDL) cD1l cWW) cB c0) cE c0
  have cB2 : CompF (fun _ => True) br2 := cf_sel _ _ _ _ _ (cf_mkV 2 _ (cf_nil _)) cF cE c0
  exact cf_sel _ _ _ _ _ cB0 (cf_sel _ _ _ _ _ cB1 (cf_sel _ _ _ _ _ cB2 cF cPh c2) cPh c1) cPh c0

/-- The start state of the scanner on y. -/
def c0V (z : List Bool) : List Bool := mkV 0 (dp (lead z + 1) z) (tr (lead z))

def Bv : PE := .add (.mul (.c 8) .x) (.c 20)

def okC (z : List Bool) : Bool :=
  Nat.beq (fET (fET (wR (iterL (stT gV) (z.length + 2) (enc (tr (pe Bv z.length)) (enc (c0V z) [])))))).length 2

theorem fit (z : List Bool) : forall n : Nat,
    (iterL gV n (c0V z)).length <= pe Bv z.length := by
  intro n
  have e : c0V z = encV (lead z) (0, dp (lead z + 1) z) := rfl
  rw [e, iter_enc]
  have ⟨h1, h2⟩ := run_bd (lead z) n (0, dp (lead z + 1) z) (Nat.zero_le 3)
  have hr := Nat.le_trans h2 (Found.Pnp246.dp_len _ z)
  have t := len_encV (lead z) (runV (lead z) n (0, dp (lead z + 1) z)).1 (runV (lead z) n (0, dp (lead z + 1) z)).2
  rw [t]
  exact bnd _ _ _ _ h1 hr (lead_le z)

theorem okC_eq (z : List Bool) : okC z = okS z := by
  unfold okC
  have hP : (tr (pe Bv z.length)).length = pe Bv z.length := Found.Owf147.tr_len _
  rw [iterT_val gV (tr (pe Bv z.length)) (z.length + 2) (c0V z) (fun k _ => by rw [hP]; exact fit z (k + 1)),
    wR_enc, fET_enc]
  have e : c0V z = encV (lead z) (0, dp (lead z + 1) z) := rfl
  rw [e, iter_enc]
  show Nat.beq (fET (enc (tr (runV (lead z) (z.length + 2) (0, dp (lead z + 1) z)).1) _)).length 2 = okS z
  rw [fET_enc, Found.Owf147.tr_len]
  rfl

theorem cf_c0V : CompF (fun _ => True) c0V := by
  have cL : CompF (fun _ => True) (fun z => tr (lead z)) := Found.Owf308.cf_lead _
  have cD : CompF (fun _ => True) (fun z => dp (lead z + 1) z) :=
    cf_dp2 _ _ _ (cf_succ _ cL) (Found.Owf219.cf_id _) (fun z => lead z + 1) (fun _ _ => rfl)
  exact cf_cons2 _ _ _ (cf_const _ (tr 0)) (cf_cons2 _ _ _ cD (cf_cons2 _ _ _ cL (cf_nil _)))

/-- **The scanner acceptance bit is computed in polynomial time.** -/
theorem bf_okS : BF (fun _ => True) okS := by
  have cRes := cf_loopT gV cf_gV (fun _ => True) (fun z => tr (pe Bv z.length)) c0V (fun z => tr (z.length + 2))
    (fun z => z.length + 2) (Found.Pnp1032.cf_pe Bv) cf_c0V
    (cf_succ _ (cf_succ _ (Found.Owf222.cf_len _))) (fun _ _ => rfl) Bv
    (fun z _ => Nat.le_of_eq (Found.Owf147.tr_len _))
    (fun z _ => by
      rw [Found.Owf147.tr_len]
      exact fit z 0)
  have cC : CompF (fun _ => True) (fun z => tr (fET (fET (wR (iterL (stT gV) (z.length + 2)
      (enc (tr (pe Bv z.length)) (enc (c0V z) [])))))).length) :=
    cf_lenOf _ _ (cf_comp _ (fun _ => True) _ fET (cf_comp _ (fun _ => True) _ fET
      (cf_comp _ (fun _ => True) _ wR cRes cf_wR (fun _ _ => True.intro)) cf_fET (fun _ _ => True.intro)) cf_fET
      (fun _ _ => True.intro))
  have bC : BF (fun _ => True) okC := bf_beq _ _ (fun _ => 2) cC (cf_const _ (tr 2))
  exact cf_ext _ _ _ bC (fun z _ => by rw [okC_eq])

end Found.Pnp2459

#print axioms Found.Pnp2459.pjV
#print axioms Found.Pnp2459.pos1
#print axioms Found.Pnp2459.lz
#print axioms Found.Pnp2459.lp
#print axioms Found.Pnp2459.ww
#print axioms Found.Pnp2459.lt03
#print axioms Found.Pnp2459.lt13
#print axioms Found.Pnp2459.lt23
#print axioms Found.Pnp2459.gV_ok
#print axioms Found.Pnp2459.step_bd
#print axioms Found.Pnp2459.run_bd
#print axioms Found.Pnp2459.iter_enc
#print axioms Found.Pnp2459.lead_le
#print axioms Found.Pnp2459.len_encV
#print axioms Found.Pnp2459.bnd
#print axioms Found.Pnp2459.cf_rO
#print axioms Found.Pnp2459.cf_wtO
#print axioms Found.Pnp2459.cf_mkV
#print axioms Found.Pnp2459.cf_gV
#print axioms Found.Pnp2459.fit
#print axioms Found.Pnp2459.okC_eq
#print axioms Found.Pnp2459.cf_c0V
#print axioms Found.Pnp2459.bf_okS
