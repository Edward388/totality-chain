/-
  T330 piece 2460. found/Pnp2460 -- a scanner with an accumulator over the Sigma_3 body (M8, BF of phi0 step 4).

  The scanner of Pnp2459 is extended with a literal counter j and an accumulator a, threaded through two update maps:
  uL sees (a, j, the literal bits, ctx) at every literal and uC sees (a, j, ctx) at every clause end. On every input the
  step is computed by selE only (cf_gA) and matches an abstract step (gA_ok); when the updates do not lengthen the
  accumulator, every run stays below 12 |z| + 30 bits, so the truncated loop of Pnp2457 computes the scan on all inputs
  (cf_scanA). On the body of a well-formed encoding the scan returns the left fold of the updates over the clauses
  (scan_val).
    * mkA, phA, rA, jA, aA, wtA, cxA, pjA, UL, UC, stepA, encS, gA, gA_ok, iterA, step_inv, run_inv, run_j, fCl, fCnf,
      cl_run, cnf_run, two_stayA, stF_enc, st0, Bs, scanA, fitA, scan_val, cf_scanA.
  CIC dependence: none.
-/
import found.Pnp2459
import found.Pnp2186

namespace Found.Pnp2460

set_option autoImplicit false

open LibAccCoEdCnf (Lit)
open LibAccBinCnf (encLitB encClB encCnfB)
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
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2445 (cf_tkK cf_dpK cf_leadOf cf_succ)
open Found.Pnp2457 (stT iterT_val cf_loopT)
open Found.Pnp2458 (stF lenLit dpA)
open Found.Pnp2459 (pos1 lz lp ww lt03 lt13 lt23 lead_le)

def mkA (Wt ctx : List Bool) (p : Nat) (r : List Bool) (j : Nat) (a : List Bool) : List Bool :=
  enc (tr p) (enc r (enc (tr j) (enc a (enc Wt (enc ctx [])))))

def phA (z : List Bool) : Nat := (fET z).length
def rA (z : List Bool) : List Bool := fET (wR z)
def jA (z : List Bool) : Nat := (fET (wR (wR z))).length
def aA (z : List Bool) : List Bool := fET (wR (wR (wR z)))
def wtA (z : List Bool) : List Bool := fET (wR (wR (wR (wR z))))
def cxA (z : List Bool) : List Bool := fET (wR (wR (wR (wR (wR z)))))

theorem pjA (Wt ctx : List Bool) (p : Nat) (r : List Bool) (j : Nat) (a : List Bool) :
    phA (mkA Wt ctx p r j a) = p /\ rA (mkA Wt ctx p r j a) = r /\ jA (mkA Wt ctx p r j a) = j /\
    aA (mkA Wt ctx p r j a) = a /\ wtA (mkA Wt ctx p r j a) = Wt /\ cxA (mkA Wt ctx p r j a) = ctx := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold phA mkA
    rw [fET_enc, Found.Owf147.tr_len]
  · unfold rA mkA
    rw [wR_enc, fET_enc]
  · unfold jA mkA
    rw [wR_enc, wR_enc, fET_enc, Found.Owf147.tr_len]
  · unfold aA mkA
    rw [wR_enc, wR_enc, wR_enc, fET_enc]
  · unfold wtA mkA
    rw [wR_enc, wR_enc, wR_enc, wR_enc, fET_enc]
  · unfold cxA mkA
    rw [wR_enc, wR_enc, wR_enc, wR_enc, wR_enc, fET_enc]

def UL (uL : List Bool -> List Bool) (a : List Bool) (j : Nat) (lit ctx : List Bool) : List Bool :=
  uL (enc a (enc (tr j) (enc lit ctx)))

def UC (uC : List Bool -> List Bool) (a : List Bool) (j : Nat) (ctx : List Bool) : List Bool :=
  uC (enc a (enc (tr j) ctx))

/-- Abstract step; a state is (phase, rest, counter, accumulator). -/
def stepA (uL uC : List Bool -> List Bool) (Wt ctx : List Bool) :
    Prod Nat (Prod (List Bool) (Prod Nat (List Bool))) -> Prod Nat (Prod (List Bool) (Prod Nat (List Bool)))
  | (0, ([], q)) => (3, ([], q))
  | (0, (false :: r, q)) => (2, (r, q))
  | (0, (true :: r, q)) => (1, (r, q))
  | (1, ([], q)) => (3, ([], q))
  | (1, (false :: r, (j, a))) => (0, (r, (j, UC uC a j ctx)))
  | (1, (true :: r, (j, a))) => cond (Nat.ble ((Wt ++ Wt).length + 1) r.length)
      (1, (dp ((Wt ++ Wt).length + 1) r, (j + 1, UL uL a j (tk ((Wt ++ Wt).length + 1) r) ctx))) (3, ([], (j, a)))
  | (2, ([], q)) => (2, ([], q))
  | (2, (_ :: _, q)) => (3, ([], q))
  | (_ + 3, (_, q)) => (3, ([], q))

def encS (Wt ctx : List Bool) (s : Prod Nat (Prod (List Bool) (Prod Nat (List Bool)))) : List Bool :=
  mkA Wt ctx s.1 s.2.1 s.2.2.1 s.2.2.2

def failA (z : List Bool) : List Bool := mkA (wtA z) (cxA z) 3 [] (jA z) (aA z)

def litA (uL : List Bool -> List Bool) (z : List Bool) : List Bool :=
  mkA (wtA z) (cxA z) 1 (dp ((wtA z ++ wtA z).length + 1) (dp 1 (rA z))) (jA z + 1)
    (uL (enc (aA z) (enc (tr (jA z)) (enc (tk ((wtA z ++ wtA z).length + 1) (dp 1 (rA z))) (cxA z)))))

def br0 (z : List Bool) : List Bool :=
  selE (failA z) (selE (mkA (wtA z) (cxA z) 2 (dp 1 (rA z)) (jA z) (aA z)) (mkA (wtA z) (cxA z) 1 (dp 1 (rA z)) (jA z) (aA z))
    (lead (tk 1 (rA z))) 0) (tk 1 (rA z)).length 0

def br1 (uL uC : List Bool -> List Bool) (z : List Bool) : List Bool :=
  selE (failA z)
    (selE (mkA (wtA z) (cxA z) 0 (dp 1 (rA z)) (jA z) (uC (enc (aA z) (enc (tr (jA z)) (cxA z)))))
      (selE (failA z) (litA uL z) (dp 1 (rA z)).length (wtA z ++ wtA z).length)
      (lead (tk 1 (rA z))) 0)
    (tk 1 (rA z)).length 0

def br2 (z : List Bool) : List Bool := selE (mkA (wtA z) (cxA z) 2 [] (jA z) (aA z)) (failA z) (tk 1 (rA z)).length 0

def gA (uL uC : List Bool -> List Bool) (z : List Bool) : List Bool :=
  selE (br0 z) (selE (br1 uL uC z) (selE (br2 z) (failA z) (phA z) 2) (phA z) 1) (phA z) 0

theorem gA_ok (uL uC : List Bool -> List Bool) (Wt ctx : List Bool) :
    forall s, gA uL uC (encS Wt ctx s) = encS Wt ctx (stepA uL uC Wt ctx s)
  | (0, ([], (j, a))) => by
    have ⟨e1, e2, e3, e4, e5, e6⟩ := pjA Wt ctx 0 [] j a
    show gA uL uC (mkA Wt ctx 0 [] j a) = encS Wt ctx (stepA uL uC Wt ctx _)
    unfold gA br0 failA
    rw [e1, e2, e3, e4, e5, e6, sel_le _ _ 0 0 (Nat.le_refl 0), sel_le _ _ (tk 1 ([] : List Bool)).length 0 (Nat.le_refl 0)]
    rfl
  | (0, (false :: r, (j, a))) => by
    have ⟨e1, e2, e3, e4, e5, e6⟩ := pjA Wt ctx 0 (false :: r) j a
    show gA uL uC (mkA Wt ctx 0 (false :: r) j a) = encS Wt ctx (stepA uL uC Wt ctx _)
    unfold gA br0
    rw [e1, sel_le _ _ 0 0 (Nat.le_refl 0), e2, e3, e4, e5, e6, sel_gt _ _ (tk 1 (false :: r)).length 0 (pos1 false r),
      sel_le _ _ (lead (tk 1 (false :: r))) 0 (lz r)]
    show mkA Wt ctx 2 (dp 0 r) j a = mkA Wt ctx 2 r j a
    rw [Found.Pnp2437.dp0]
  | (0, (true :: r, (j, a))) => by
    have ⟨e1, e2, e3, e4, e5, e6⟩ := pjA Wt ctx 0 (true :: r) j a
    show gA uL uC (mkA Wt ctx 0 (true :: r) j a) = encS Wt ctx (stepA uL uC Wt ctx _)
    unfold gA br0
    rw [e1, sel_le _ _ 0 0 (Nat.le_refl 0), e2, e3, e4, e5, e6, sel_gt _ _ (tk 1 (true :: r)).length 0 (pos1 true r),
      sel_gt _ _ (lead (tk 1 (true :: r))) 0 (lp r)]
    show mkA Wt ctx 1 (dp 0 r) j a = mkA Wt ctx 1 r j a
    rw [Found.Pnp2437.dp0]
  | (1, ([], (j, a))) => by
    have ⟨e1, e2, e3, e4, e5, e6⟩ := pjA Wt ctx 1 [] j a
    show gA uL uC (mkA Wt ctx 1 [] j a) = encS Wt ctx (stepA uL uC Wt ctx _)
    unfold gA br1
    rw [e1, sel_gt _ _ 1 0 (Nat.zero_lt_succ 0), sel_le _ _ 1 1 (Nat.le_refl 1), e2,
      sel_le _ _ (tk 1 ([] : List Bool)).length 0 (Nat.le_refl 0)]
    unfold failA
    rw [e3, e4, e5, e6]
    rfl
  | (1, (false :: r, (j, a))) => by
    have ⟨e1, e2, e3, e4, e5, e6⟩ := pjA Wt ctx 1 (false :: r) j a
    show gA uL uC (mkA Wt ctx 1 (false :: r) j a) = encS Wt ctx (stepA uL uC Wt ctx _)
    unfold gA br1
    rw [e1, sel_gt _ _ 1 0 (Nat.zero_lt_succ 0), sel_le _ _ 1 1 (Nat.le_refl 1), e2,
      sel_gt _ _ (tk 1 (false :: r)).length 0 (pos1 false r), sel_le _ _ (lead (tk 1 (false :: r))) 0 (lz r), e3, e4, e5, e6]
    show mkA Wt ctx 0 (dp 0 r) j _ = mkA Wt ctx 0 r j _
    rw [Found.Pnp2437.dp0]
    rfl
  | (1, (true :: r, (j, a))) => by
    have ⟨e1, e2, e3, e4, e5, e6⟩ := pjA Wt ctx 1 (true :: r) j a
    show gA uL uC (mkA Wt ctx 1 (true :: r) j a) = encS Wt ctx (stepA uL uC Wt ctx _)
    unfold gA br1
    rw [e1, sel_gt _ _ 1 0 (Nat.zero_lt_succ 0), sel_le _ _ 1 1 (Nat.le_refl 1), e2,
      sel_gt _ _ (tk 1 (true :: r)).length 0 (pos1 true r), sel_gt _ _ (lead (tk 1 (true :: r))) 0 (lp r)]
    unfold litA failA
    rw [e2, e3, e4, e5, e6, show dp 1 (true :: r) = r from Found.Pnp2437.dp0 r]
    show _ = encS Wt ctx (cond (Nat.ble ((Wt ++ Wt).length + 1) r.length)
      (1, (dp ((Wt ++ Wt).length + 1) r, (j + 1, UL uL a j (tk ((Wt ++ Wt).length + 1) r) ctx))) (3, ([], (j, a))))
    cases hb : Nat.ble ((Wt ++ Wt).length + 1) r.length with
    | true =>
      rw [sel_gt _ _ r.length (Wt ++ Wt).length (Nat.le_of_ble_eq_true hb)]
      rfl
    | false =>
      have hle : r.length <= (Wt ++ Wt).length := by
        cases Nat.lt_or_ge r.length ((Wt ++ Wt).length + 1) with
        | inl h => exact Nat.le_of_lt_succ h
        | inr h =>
          rw [Nat.ble_eq_true_of_le h] at hb
          exact Bool.noConfusion hb
      rw [sel_le _ _ r.length (Wt ++ Wt).length hle]
      rfl
  | (2, ([], (j, a))) => by
    have ⟨e1, e2, e3, e4, e5, e6⟩ := pjA Wt ctx 2 [] j a
    show gA uL uC (mkA Wt ctx 2 [] j a) = encS Wt ctx (stepA uL uC Wt ctx _)
    unfold gA br2
    rw [e1, sel_gt _ _ 2 0 (Nat.zero_lt_succ 1), sel_gt _ _ 2 1 (Nat.lt_succ_self 1), sel_le _ _ 2 2 (Nat.le_refl 2), e2,
      sel_le _ _ (tk 1 ([] : List Bool)).length 0 (Nat.le_refl 0), e3, e4, e5, e6]
    rfl
  | (2, (b :: r, (j, a))) => by
    have ⟨e1, e2, e3, e4, e5, e6⟩ := pjA Wt ctx 2 (b :: r) j a
    show gA uL uC (mkA Wt ctx 2 (b :: r) j a) = encS Wt ctx (stepA uL uC Wt ctx _)
    unfold gA br2
    rw [e1, sel_gt _ _ 2 0 (Nat.zero_lt_succ 1), sel_gt _ _ 2 1 (Nat.lt_succ_self 1), sel_le _ _ 2 2 (Nat.le_refl 2), e2,
      sel_gt _ _ (tk 1 (b :: r)).length 0 (pos1 b r)]
    unfold failA
    rw [e3, e4, e5, e6]
    rfl
  | (n + 3, (r, (j, a))) => by
    have ⟨e1, _, e3, e4, e5, e6⟩ := pjA Wt ctx (n + 3) r j a
    show gA uL uC (mkA Wt ctx (n + 3) r j a) = encS Wt ctx (stepA uL uC Wt ctx _)
    unfold gA
    rw [e1, sel_gt _ _ (n + 3) 0 (lt03 n), sel_gt _ _ (n + 3) 1 (lt13 n), sel_gt _ _ (n + 3) 2 (lt23 n)]
    unfold failA
    rw [e3, e4, e5, e6]
    rfl

def runA (uL uC : List Bool -> List Bool) (Wt ctx : List Bool) :
    Nat -> Prod Nat (Prod (List Bool) (Prod Nat (List Bool))) -> Prod Nat (Prod (List Bool) (Prod Nat (List Bool)))
  | 0, s => s
  | n + 1, s => runA uL uC Wt ctx n (stepA uL uC Wt ctx s)

theorem iterA (uL uC : List Bool -> List Bool) (Wt ctx : List Bool) : forall (n : Nat) s,
    iterL (gA uL uC) n (encS Wt ctx s) = encS Wt ctx (runA uL uC Wt ctx n s)
  | 0, _ => rfl
  | n + 1, s => by
    show iterL (gA uL uC) n (gA uL uC (encS Wt ctx s)) = _
    rw [gA_ok]
    exact iterA uL uC Wt ctx n _

theorem runA_add (uL uC : List Bool -> List Bool) (Wt ctx : List Bool) : forall (a b : Nat) s,
    runA uL uC Wt ctx (a + b) s = runA uL uC Wt ctx b (runA uL uC Wt ctx a s)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by
    have e : a + 1 + b = (a + b) + 1 := by lib_nat
    rw [e]
    exact runA_add uL uC Wt ctx a b _

/-- Invariant: phase at most 3, rest and accumulator not longer than given bounds, counter grows by at most one. -/
theorem step_inv (uL uC : List Bool -> List Bool) (Wt ctx : List Bool)
    (hL : forall x, (uL x).length <= (fET x).length) (hC : forall x, (uC x).length <= (fET x).length) (R K J : Nat) :
    forall s : Prod Nat (Prod (List Bool) (Prod Nat (List Bool))), s.1 <= 3 -> s.2.1.length <= R -> s.2.2.2.length <= K ->
    s.2.2.1 <= J -> (stepA uL uC Wt ctx s).1 <= 3 /\ (stepA uL uC Wt ctx s).2.1.length <= R /\
      (stepA uL uC Wt ctx s).2.2.2.length <= K /\ (stepA uL uC Wt ctx s).2.2.1 <= J + 1
  | (0, ([], (_, _))), _, _, hk, hj => ⟨Nat.le_refl 3, Nat.zero_le _, hk, Nat.le_succ_of_le hj⟩
  | (0, (false :: _, (_, _))), _, hr, hk, hj =>
    ⟨Nat.le_succ_of_le (Nat.le_refl 2), Nat.le_trans (Nat.le_succ _) hr, hk, Nat.le_succ_of_le hj⟩
  | (0, (true :: _, (_, _))), _, hr, hk, hj =>
    ⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_trans (Nat.le_succ _) hr, hk, Nat.le_succ_of_le hj⟩
  | (1, ([], (_, _))), _, _, hk, hj => ⟨Nat.le_refl 3, Nat.zero_le _, hk, Nat.le_succ_of_le hj⟩
  | (1, (false :: _, (j, a))), _, hr, hk, hj => by
    refine ⟨Nat.zero_le 3, Nat.le_trans (Nat.le_succ _) hr, ?_, Nat.le_succ_of_le hj⟩
    show (uC (enc a (enc (tr j) ctx))).length <= K
    refine Nat.le_trans (hC _) ?_
    rw [fET_enc]
    exact hk
  | (1, (true :: r, (j, a))), _, hr, hk, hj => by
    have est : stepA uL uC Wt ctx (1, (true :: r, (j, a))) = cond (Nat.ble ((Wt ++ Wt).length + 1) r.length)
      (1, (dp ((Wt ++ Wt).length + 1) r, (j + 1, UL uL a j (tk ((Wt ++ Wt).length + 1) r) ctx))) (3, ([], (j, a))) := rfl
    have hk' : a.length <= K := hk
    have hj' : j <= J := hj
    have hr' : r.length + 1 <= R := hr
    rw [est]
    cases Nat.ble ((Wt ++ Wt).length + 1) r.length with
    | true =>
      refine ⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_trans (Found.Pnp246.dp_len _ r) (Nat.le_trans (Nat.le_succ _) hr'), ?_,
        Nat.succ_le_succ hj'⟩
      show (uL (enc a _)).length <= K
      refine Nat.le_trans (hL _) ?_
      rw [fET_enc]
      exact hk'
    | false => exact ⟨Nat.le_refl 3, Nat.zero_le _, hk', Nat.le_succ_of_le hj'⟩
  | (2, ([], (_, _))), _, _, hk, hj => ⟨Nat.le_succ 2, Nat.zero_le _, hk, Nat.le_succ_of_le hj⟩
  | (2, (_ :: _, (_, _))), _, _, hk, hj => ⟨Nat.le_refl 3, Nat.zero_le _, hk, Nat.le_succ_of_le hj⟩
  | (_ + 3, (_, (_, _))), _, _, hk, hj => ⟨Nat.le_refl 3, Nat.zero_le _, hk, Nat.le_succ_of_le hj⟩

theorem run_inv (uL uC : List Bool -> List Bool) (Wt ctx : List Bool)
    (hL : forall x, (uL x).length <= (fET x).length) (hC : forall x, (uC x).length <= (fET x).length) (R K : Nat) :
    forall (n J : Nat) (s : Prod Nat (Prod (List Bool) (Prod Nat (List Bool)))), s.1 <= 3 -> s.2.1.length <= R ->
    s.2.2.2.length <= K -> s.2.2.1 <= J -> (runA uL uC Wt ctx n s).1 <= 3 /\ (runA uL uC Wt ctx n s).2.1.length <= R /\
      (runA uL uC Wt ctx n s).2.2.2.length <= K /\ (runA uL uC Wt ctx n s).2.2.1 <= J + n
  | 0, _, _, h1, h2, h3, h4 => ⟨h1, h2, h3, h4⟩
  | n + 1, J, s, h1, h2, h3, h4 => by
    have ⟨a1, a2, a3, a4⟩ := step_inv uL uC Wt ctx hL hC R K J s h1 h2 h3 h4
    have ⟨b1, b2, b3, b4⟩ := run_inv uL uC Wt ctx hL hC R K n (J + 1) _ a1 a2 a3 a4
    refine ⟨b1, b2, b3, ?_⟩
    have e : J + 1 + n = J + (n + 1) := by lib_nat
    rw [<- e]
    exact b4

/-- The fold that the scan computes on a well-formed body. -/
def fCl (uL uC : List Bool -> List Bool) (W : Nat) (ctx : List Bool) : List Lit -> Prod Nat (List Bool) -> Prod Nat (List Bool)
  | [], (j, a) => (j, UC uC a j ctx)
  | l :: c, (j, a) => fCl uL uC W ctx c (j + 1, UL uL a j (encLitB W l) ctx)

def fCnf (uL uC : List Bool -> List Bool) (W : Nat) (ctx : List Bool) :
    List (List Lit) -> Prod Nat (List Bool) -> Prod Nat (List Bool)
  | [], q => q
  | c :: f, q => fCnf uL uC W ctx f (fCl uL uC W ctx c q)

theorem tkA : forall (u w : List Bool), tk u.length (u ++ w) = u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | b :: u, w => congrArg (b :: ·) (tkA u w)

theorem cl_run (uL uC : List Bool -> List Bool) (W : Nat) (ctx rest : List Bool) :
    forall (c : List Lit) (q : Prod Nat (List Bool)),
    runA uL uC (tr W) ctx (c.length + 1) (1, (encClB W c ++ rest, q)) = (0, (rest, fCl uL uC W ctx c q))
  | [], (j, a) => rfl
  | l :: c, (j, a) => by
    have e1 : encClB W (l :: c) ++ rest = true :: (encLitB W l ++ (encClB W c ++ rest)) := by
      show (true :: (encLitB W l ++ encClB W c)) ++ rest = _
      show true :: ((encLitB W l ++ encClB W c) ++ rest) = _
      rw [Found.Owf140.app_assoc']
    rw [e1]
    have ew : (tr W ++ tr W).length + 1 = (encLitB W l).length := by rw [ww, lenLit]
    have hb : Nat.ble ((tr W ++ tr W).length + 1) (encLitB W l ++ (encClB W c ++ rest)).length = true := by
      rw [ew, Found.Pnp2398.len_appG]
      exact Nat.ble_eq_true_of_le (Nat.le_add_right _ _)
    show runA uL uC (tr W) ctx (c.length + 1) (cond (Nat.ble ((tr W ++ tr W).length + 1)
      (encLitB W l ++ (encClB W c ++ rest)).length) _ _) = _
    rw [hb]
    show runA uL uC (tr W) ctx (c.length + 1) (1, (dp ((tr W ++ tr W).length + 1) (encLitB W l ++ (encClB W c ++ rest)),
      (j + 1, UL uL a j (tk ((tr W ++ tr W).length + 1) (encLitB W l ++ (encClB W c ++ rest))) ctx))) = _
    rw [ew, dpA, tkA]
    exact cl_run uL uC W ctx rest c (j + 1, UL uL a j (encLitB W l) ctx)

theorem cnf_run (uL uC : List Bool -> List Bool) (W : Nat) (ctx rest : List Bool) :
    forall (f : List (List Lit)) (q : Prod Nat (List Bool)),
    runA uL uC (tr W) ctx (stF f) (0, (encCnfB W f ++ rest, q)) = (2, (rest, fCnf uL uC W ctx f q))
  | [], _ => rfl
  | c :: f, q => by
    have e1 : encCnfB W (c :: f) ++ rest = true :: (encClB W c ++ (encCnfB W f ++ rest)) := by
      show (true :: (encClB W c ++ encCnfB W f)) ++ rest = _
      show true :: ((encClB W c ++ encCnfB W f) ++ rest) = _
      rw [Found.Owf140.app_assoc']
    rw [e1]
    have es : stF (c :: f) = 1 + ((c.length + 1) + stF f) := by
      show c.length + 1 + 1 + stF f = _
      lib_nat
    rw [es, runA_add, runA_add]
    show runA uL uC (tr W) ctx (stF f) (runA uL uC (tr W) ctx (c.length + 1) (1, (encClB W c ++ (encCnfB W f ++ rest), q))) = _
    rw [cl_run]
    exact cnf_run uL uC W ctx rest f _

theorem two_stayA (uL uC : List Bool -> List Bool) (Wt ctx : List Bool) (q : Prod Nat (List Bool)) :
    forall n, runA uL uC Wt ctx n (2, ([], q)) = (2, ([], q))
  | 0 => rfl
  | n + 1 => two_stayA uL uC Wt ctx q n

theorem stF_enc (W : Nat) : forall f : List (List Lit), stF f <= (encCnfB W f).length
  | [] => Nat.le_refl 1
  | c :: f => by
    show c.length + 1 + 1 + stF f <= (encClB W c ++ encCnfB W f).length + 1
    rw [Found.Pnp2398.len_appG]
    have e : c.length + 1 + 1 + stF f = (c.length + 1) + stF f + 1 := by lib_nat
    rw [e]
    exact Nat.succ_le_succ (Nat.add_le_add (Found.Pnp2453.len_cl W c) (stF_enc W f))

/-- The start state: the input is enc body (enc acc0 (enc Wt (enc ctx []))). -/
def st0 (z : List Bool) : List Bool := mkA (fET (wR (wR z))) (fET (wR (wR (wR z)))) 0 (fET z) 0 (fET (wR z))

def Bs : PE := .add (.mul (.c 12) .x) (.c 30)

def scanA (uL uC : List Bool -> List Bool) (z : List Bool) : List Bool :=
  aA (fET (wR (iterL (stT (gA uL uC)) (z.length + 2) (enc (tr (pe Bs z.length)) (enc (st0 z) [])))))

theorem len_mkA (Wt ctx : List Bool) (p : Nat) (r : List Bool) (j : Nat) (a : List Bool) :
    (mkA Wt ctx p r j a).length = p + p + 2 + (r.length + r.length + 2 + (j + j + 2 + (a.length + a.length + 2 +
      (Wt.length + Wt.length + 2 + (ctx.length + ctx.length + 2 + 0))))) := by
  unfold mkA
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len,
    Found.Owf140.enc_len, Found.Owf147.tr_len, Found.Owf147.tr_len]
  rfl

theorem bndA (p r j a w c Z : Nat) (hp : p <= 3) (hr : r <= Z) (hj : j <= Z + 2) (ha : a <= Z) (hw : w <= Z) (hc : c <= Z) :
    p + p + 2 + (r + r + 2 + (j + j + 2 + (a + a + 2 + (w + w + 2 + (c + c + 2 + 0))))) <= 12 * Z + 30 := by
  have h1 : p + p + 2 + (r + r + 2 + (j + j + 2 + (a + a + 2 + (w + w + 2 + (c + c + 2 + 0))))) <=
      3 + 3 + 2 + (Z + Z + 2 + ((Z + 2) + (Z + 2) + 2 + (Z + Z + 2 + (Z + Z + 2 + (Z + Z + 2 + 0))))) :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hp hp) 2)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hr hr) 2)
        (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hj hj) 2)
          (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2)
            (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hw hw) 2)
              (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hc hc) 2) 0)))))
  exact Nat.le_trans h1 (Found.Pnp2448.le_of_add _ _ (2 * Z + 8) (by lib_nat))

theorem wR_le (z : List Bool) : (wR z).length <= z.length := Found.Pnp246.dp_len _ z

theorem fitA (uL uC : List Bool -> List Bool)
    (hL : forall x, (uL x).length <= (fET x).length) (hC : forall x, (uC x).length <= (fET x).length)
    (z : List Bool) (n : Nat) (hn : n <= z.length + 2) : (iterL (gA uL uC) n (st0 z)).length <= pe Bs z.length := by
  have e : st0 z = encS (fET (wR (wR z))) (fET (wR (wR (wR z)))) (0, (fET z, (0, fET (wR z)))) := rfl
  rw [e, iterA]
  have h0 : (fET z).length <= z.length := Found.Pnp2186.len_fET z
  have h1 : (fET (wR z)).length <= z.length := Nat.le_trans (Found.Pnp2186.len_fET _) (wR_le z)
  have h2 : (fET (wR (wR z))).length <= z.length :=
    Nat.le_trans (Found.Pnp2186.len_fET _) (Nat.le_trans (wR_le _) (wR_le z))
  have h3 : (fET (wR (wR (wR z)))).length <= z.length :=
    Nat.le_trans (Found.Pnp2186.len_fET _) (Nat.le_trans (wR_le _) (Nat.le_trans (wR_le _) (wR_le z)))
  have ⟨b1, b2, b3, b4⟩ := run_inv uL uC (fET (wR (wR z))) (fET (wR (wR (wR z)))) hL hC (fET z).length (fET (wR z)).length n 0 (0, (fET z, (0, fET (wR z))))
    (Nat.zero_le 3) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl 0)
  show (mkA _ _ _ _ _ _).length <= _
  rw [len_mkA]
  exact bndA _ _ _ _ _ _ _ b1 (Nat.le_trans b2 h0) (Nat.le_trans b4 (by rw [Nat.zero_add]; exact hn)) (Nat.le_trans b3 h1) h2 h3

/-- **On a well-formed body the scan returns the fold.** -/
theorem scan_val (uL uC : List Bool -> List Bool)
    (hL : forall x, (uL x).length <= (fET x).length) (hC : forall x, (uC x).length <= (fET x).length)
    (W : Nat) (f : List (List Lit)) (a0 ctx : List Bool) :
    scanA uL uC (enc (encCnfB W f) (enc a0 (enc (tr W) (enc ctx [])))) = (fCnf uL uC W ctx f (0, a0)).2 := by
  have hP : forall z : List Bool, (tr (pe Bs z.length)).length = pe Bs z.length := fun z => Found.Owf147.tr_len _
  unfold scanA
  rw [iterT_val (gA uL uC) _ _ _ (fun k hk => by rw [hP]; exact fitA uL uC hL hC _ (k + 1) hk), wR_enc, fET_enc]
  have e : st0 (enc (encCnfB W f) (enc a0 (enc (tr W) (enc ctx [])))) =
      encS (tr W) ctx (0, (encCnfB W f ++ [], (0, a0))) := by
    unfold st0
    rw [wR_enc, wR_enc, wR_enc, fET_enc, fET_enc, fET_enc, fET_enc, Found.Owf125.app_nil']
    rfl
  rw [e, iterA]
  have hs : stF f <= (enc (encCnfB W f) (enc a0 (enc (tr W) (enc ctx [])))).length + 2 := by
    rw [Found.Owf140.enc_len]
    have key : forall A B : Nat, A <= A + A + 2 + B + 2 := fun A B => Found.Pnp2448.le_of_add _ _ (A + 2 + B + 2) (by lib_nat)
    exact Nat.le_trans (stF_enc W f) (key _ _)
  have ⟨d, hd⟩ := Nat.le.dest hs
  rw [<- hd, runA_add, cnf_run, two_stayA]
  exact (pjA _ _ _ _ _ _).2.2.2.1

theorem cf_mkA (p : Nat) (R : List Bool -> List Bool) (J : List Bool -> Nat) (A : List Bool -> List Bool)
    (cR : CompF (fun _ => True) R) (cJ : CompF (fun _ => True) (fun z => tr (J z))) (cA : CompF (fun _ => True) A) :
    CompF (fun _ => True) (fun z => mkA (wtA z) (cxA z) p (R z) (J z) (A z)) := by
  have cW : CompF (fun _ => True) wtA :=
    cf_comp _ (fun _ => True) _ fET (cf_comp _ (fun _ => True) _ wR (cf_comp _ (fun _ => True) _ wR
      (cf_comp _ (fun _ => True) wR wR cf_wR cf_wR (fun _ _ => True.intro)) cf_wR (fun _ _ => True.intro)) cf_wR
      (fun _ _ => True.intro)) cf_fET (fun _ _ => True.intro)
  have cC : CompF (fun _ => True) cxA :=
    cf_comp _ (fun _ => True) _ fET (cf_comp _ (fun _ => True) _ wR (cf_comp _ (fun _ => True) _ wR
      (cf_comp _ (fun _ => True) _ wR (cf_comp _ (fun _ => True) wR wR cf_wR cf_wR (fun _ _ => True.intro)) cf_wR
      (fun _ _ => True.intro)) cf_wR (fun _ _ => True.intro)) cf_wR (fun _ _ => True.intro)) cf_fET (fun _ _ => True.intro)
  exact cf_cons2 _ _ _ (cf_const _ (tr p)) (cf_cons2 _ _ _ cR (cf_cons2 _ _ _ cJ (cf_cons2 _ _ _ cA
    (cf_cons2 _ _ _ cW (cf_cons2 _ _ _ cC (cf_nil _))))))

theorem cf_gA (uL uC : List Bool -> List Bool) (cL : CompF (fun _ => True) uL) (cU : CompF (fun _ => True) uC) :
    CompF (fun _ => True) (gA uL uC) := by
  have cR : CompF (fun _ => True) rA := cf_comp _ (fun _ => True) wR fET cf_wR cf_fET (fun _ _ => True.intro)
  have cJx : CompF (fun _ => True) (fun z => fET (wR (wR z))) :=
    cf_comp _ (fun _ => True) _ fET (cf_comp _ (fun _ => True) wR wR cf_wR cf_wR (fun _ _ => True.intro)) cf_fET
      (fun _ _ => True.intro)
  have cJ : CompF (fun _ => True) (fun z => tr (jA z)) := cf_lenOf _ _ cJx
  have cAc : CompF (fun _ => True) aA :=
    cf_comp _ (fun _ => True) _ fET (cf_comp _ (fun _ => True) _ wR (cf_comp _ (fun _ => True) wR wR cf_wR cf_wR
      (fun _ _ => True.intro)) cf_wR (fun _ _ => True.intro)) cf_fET (fun _ _ => True.intro)
  have cW : CompF (fun _ => True) wtA :=
    cf_comp _ (fun _ => True) _ fET (cf_comp _ (fun _ => True) _ wR (cf_comp _ (fun _ => True) _ wR
      (cf_comp _ (fun _ => True) wR wR cf_wR cf_wR (fun _ _ => True.intro)) cf_wR (fun _ _ => True.intro)) cf_wR
      (fun _ _ => True.intro)) cf_fET (fun _ _ => True.intro)
  have cC : CompF (fun _ => True) cxA :=
    cf_comp _ (fun _ => True) _ fET (cf_comp _ (fun _ => True) _ wR (cf_comp _ (fun _ => True) _ wR
      (cf_comp _ (fun _ => True) _ wR (cf_comp _ (fun _ => True) wR wR cf_wR cf_wR (fun _ _ => True.intro)) cf_wR
      (fun _ _ => True.intro)) cf_wR (fun _ _ => True.intro)) cf_wR (fun _ _ => True.intro)) cf_fET (fun _ _ => True.intro)
  have cPh : CompF (fun _ => True) (fun z => tr (phA z)) := cf_lenOf _ fET cf_fET
  have cE : CompF (fun _ => True) (fun z => tr (tk 1 (rA z)).length) := cf_lenOf _ _ (cf_tkK 1 _ cR)
  have cB : CompF (fun _ => True) (fun z => tr (lead (tk 1 (rA z)))) := cf_leadOf _ (cf_tkK 1 _ cR)
  have cD1 : CompF (fun _ => True) (fun z => dp 1 (rA z)) := cf_dpK 1 _ cR
  have cD1l : CompF (fun _ => True) (fun z => tr (dp 1 (rA z)).length) := cf_lenOf _ _ cD1
  have cWW : CompF (fun _ => True) (fun z => tr (wtA z ++ wtA z).length) := cf_lenOf _ _ (cf_app2 _ _ _ cW cW)
  have cWW1 : CompF (fun _ => True) (fun z => tr ((wtA z ++ wtA z).length + 1)) := cf_succ _ cWW
  have cDL : CompF (fun _ => True) (fun z => dp ((wtA z ++ wtA z).length + 1) (dp 1 (rA z))) :=
    cf_dp2 _ _ _ cWW1 cD1 (fun z => (wtA z ++ wtA z).length + 1) (fun _ _ => rfl)
  have cTL : CompF (fun _ => True) (fun z => tk ((wtA z ++ wtA z).length + 1) (dp 1 (rA z))) :=
    Found.Owf275.cf_tk2 _ _ _ cWW1 cD1 (fun z => (wtA z ++ wtA z).length + 1) (fun _ _ => rfl)
  have cULa : CompF (fun _ => True) (fun z => uL (enc (aA z) (enc (tr (jA z)) (enc (tk ((wtA z ++ wtA z).length + 1)
      (dp 1 (rA z))) (cxA z))))) :=
    cf_comp _ (fun _ => True) _ uL (cf_cons2 _ _ _ cAc (cf_cons2 _ _ _ cJ (cf_cons2 _ _ _ cTL cC))) cL (fun _ _ => True.intro)
  have cUCa : CompF (fun _ => True) (fun z => uC (enc (aA z) (enc (tr (jA z)) (cxA z)))) :=
    cf_comp _ (fun _ => True) _ uC (cf_cons2 _ _ _ cAc (cf_cons2 _ _ _ cJ cC)) cU (fun _ _ => True.intro)
  have cF : CompF (fun _ => True) failA := cf_mkA 3 _ jA aA (cf_nil _) cJ cAc
  have cLit : CompF (fun _ => True) (litA uL) := cf_mkA 1 _ (fun z => jA z + 1) _ cDL (cf_succ _ cJ) cULa
  have c0 : CompF (fun _ => True) (fun _ => tr 0) := cf_const _ (tr 0)
  have c1 : CompF (fun _ => True) (fun _ => tr 1) := cf_const _ (tr 1)
  have c2 : CompF (fun _ => True) (fun _ => tr 2) := cf_const _ (tr 2)
  have cB0 : CompF (fun _ => True) br0 :=
    cf_sel _ _ _ _ _ cF (cf_sel _ _ _ _ _ (cf_mkA 2 _ jA aA cD1 cJ cAc) (cf_mkA 1 _ jA aA cD1 cJ cAc) cB c0) cE c0
  have cB1 : CompF (fun _ => True) (br1 uL uC) :=
    cf_sel _ _ _ _ _ cF (cf_sel _ _ _ _ _ (cf_mkA 0 _ jA _ cD1 cJ cUCa) (cf_sel _ _ _ _ _ cF cLit cD1l cWW) cB c0) cE c0
  have cB2 : CompF (fun _ => True) br2 := cf_sel _ _ _ _ _ (cf_mkA 2 _ jA aA (cf_nil _) cJ cAc) cF cE c0
  exact cf_sel _ _ _ _ _ cB0 (cf_sel _ _ _ _ _ cB1 (cf_sel _ _ _ _ _ cB2 cF cPh c2) cPh c1) cPh c0
where
  cf_sel := Found.Pnp1010.cf_sel

/-- **The scan is computed on all inputs.** -/
theorem cf_scanA (uL uC : List Bool -> List Bool) (cL : CompF (fun _ => True) uL) (cU : CompF (fun _ => True) uC)
    (hL : forall x, (uL x).length <= (fET x).length) (hC : forall x, (uC x).length <= (fET x).length) :
    CompF (fun _ => True) (scanA uL uC) := by
  have cS0 : CompF (fun _ => True) st0 := by
    have cR : CompF (fun _ => True) (fun z => fET (wR z)) := cf_comp _ (fun _ => True) wR fET cf_wR cf_fET (fun _ _ => True.intro)
    have cW : CompF (fun _ => True) (fun z => fET (wR (wR z))) :=
      cf_comp _ (fun _ => True) _ fET (cf_comp _ (fun _ => True) wR wR cf_wR cf_wR (fun _ _ => True.intro)) cf_fET
        (fun _ _ => True.intro)
    have cC : CompF (fun _ => True) (fun z => fET (wR (wR (wR z)))) :=
      cf_comp _ (fun _ => True) _ fET (cf_comp _ (fun _ => True) _ wR (cf_comp _ (fun _ => True) wR wR cf_wR cf_wR
        (fun _ _ => True.intro)) cf_wR (fun _ _ => True.intro)) cf_fET (fun _ _ => True.intro)
    exact cf_cons2 _ _ _ (cf_const _ (tr 0)) (cf_cons2 _ _ _ cf_fET (cf_cons2 _ _ _ (cf_const _ (tr 0))
      (cf_cons2 _ _ _ cR (cf_cons2 _ _ _ cW (cf_cons2 _ _ _ cC (cf_nil _))))))
  have cRes := cf_loopT (gA uL uC) (cf_gA uL uC cL cU) (fun _ => True) (fun z => tr (pe Bs z.length)) st0
    (fun z => tr (z.length + 2)) (fun z => z.length + 2) (Found.Pnp1032.cf_pe Bs) cS0
    (cf_succ _ (cf_succ _ (Found.Owf222.cf_len _))) (fun _ _ => rfl) Bs
    (fun z _ => Nat.le_of_eq (Found.Owf147.tr_len _))
    (fun z _ => by
      rw [Found.Owf147.tr_len]
      exact fitA uL uC hL hC z 0 (Nat.zero_le _))
  have cAc : CompF (fun _ => True) aA :=
    cf_comp _ (fun _ => True) _ fET (cf_comp _ (fun _ => True) _ wR (cf_comp _ (fun _ => True) wR wR cf_wR cf_wR
      (fun _ _ => True.intro)) cf_wR (fun _ _ => True.intro)) cf_fET (fun _ _ => True.intro)
  exact cf_comp _ (fun _ => True) _ aA (cf_comp _ (fun _ => True) _ fET (cf_comp _ (fun _ => True) _ wR cRes cf_wR
    (fun _ _ => True.intro)) cf_fET (fun _ _ => True.intro)) cAc (fun _ _ => True.intro)

end Found.Pnp2460

#print axioms Found.Pnp2460.pjA
#print axioms Found.Pnp2460.gA_ok
#print axioms Found.Pnp2460.iterA
#print axioms Found.Pnp2460.runA_add
#print axioms Found.Pnp2460.step_inv
#print axioms Found.Pnp2460.run_inv
#print axioms Found.Pnp2460.tkA
#print axioms Found.Pnp2460.cl_run
#print axioms Found.Pnp2460.cnf_run
#print axioms Found.Pnp2460.two_stayA
#print axioms Found.Pnp2460.stF_enc
#print axioms Found.Pnp2460.len_mkA
#print axioms Found.Pnp2460.bndA
#print axioms Found.Pnp2460.wR_le
#print axioms Found.Pnp2460.fitA
#print axioms Found.Pnp2460.scan_val
#print axioms Found.Pnp2460.cf_mkA
#print axioms Found.Pnp2460.cf_gA
#print axioms Found.Pnp2460.cf_scanA
