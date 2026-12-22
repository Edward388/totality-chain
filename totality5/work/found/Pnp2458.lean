/-
  T330 piece 2458. found/Pnp2458 -- a token scanner that accepts exactly the Sigma_3-SAT encodings (M8, BF of phi0
  step 2).

  The scanner reads the body after the unary header token by token: at the CNF level a 1 opens a clause and a 0 ends
  the CNF; at the clause level a 0 closes the clause and a 1 is followed by a literal of exactly W + W + 1 bits; after
  the end of the CNF the rest must be empty; phase 3 is failure and absorbs. On every input, after |y| + 2 steps the
  scanner is in the accepting phase 2 exactly when prs y succeeds (okS, ok_some, ok_none): a successful parse is
  replayed clause by clause (cl_some, cnf_some), and a failing parse drives the scanner into phase 3 (cl_none,
  cnf_none).
    * dpA, dp_ge, takeN_ok, lit_step, lit_none, stepV, runV, run_add, absorb, two_stay, cl_some, cl_none, stF, stF_le,
      cnf_some, cnf_none, lead_hdr, dp_hdr, hdr_none, okS, ok_some, ok_none.
  CIC dependence: none.
-/
import found.Pnp2457

namespace Found.Pnp2458

set_option autoImplicit false

open LibAccCoEdCnf (Lit)
open LibAccBinCnf (encLitB encClB encCnfB)
open LibAccSig3Bin (hdr)
open LibAccHadAgree (len_binT)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Pnp2453 (takeN litP clP cnfP hdrP prs litP_sound clP_sound cnfP_sound hdrP_sound len_cl)

theorem dpA : forall (u w : List Bool), dp u.length (u ++ w) = w
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: u, w => dpA u w

theorem dp_ge : forall (n m : Nat) (l : List Bool), n + m <= l.length -> m <= (dp n l).length
  | 0, _, [], h => by
    rw [Nat.zero_add] at h
    exact h
  | 0, _, _ :: _, h => by
    rw [Nat.zero_add] at h
    exact h
  | n + 1, m, [], h => by
    have e : n + 1 + m = (n + m) + 1 := by lib_nat
    rw [e] at h
    exact absurd h (Nat.not_succ_le_zero _)
  | n + 1, m, _ :: l, h => dp_ge n m l (by
      have e : n + 1 + m = (n + m) + 1 := by lib_nat
      rw [e] at h
      exact Nat.le_of_succ_le_succ h)

theorem takeN_ok : forall (n : Nat) (r : List Bool), n <= r.length -> takeN n r = some (tk n r, dp n r)
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, b :: r, h => by
    show (match takeN n r with | none => none | some (u, v) => some (b :: u, v)) = some (b :: tk n r, dp n r)
    rw [takeN_ok n r (Nat.le_of_succ_le_succ h)]

theorem lenLit (W : Nat) (l : Lit) : (encLitB W l).length = W + W + 1 := by
  show (LibAccHadAgree.binT W l.2.1 ++ LibAccHadAgree.binT W l.2.2).length + 1 = _
  rw [Found.Pnp2398.len_appG, len_binT, len_binT]

theorem lit_step (W : Nat) (r : List Bool) (l : Lit) (r1 : List Bool) (h : litP W r = some (l, r1)) :
    Nat.ble (W + W + 1) r.length = true /\ dp (W + W + 1) r = r1 := by
  have e := (litP_sound W r l r1 h).1
  rw [e]
  refine ⟨Nat.ble_eq_true_of_le ?_, ?_⟩
  · rw [Found.Pnp2398.len_appG, lenLit]
    exact Nat.le_add_right _ _
  · rw [<- lenLit W l]
    exact dpA _ _

theorem lit_none (W : Nat) (r : List Bool) (h : litP W r = none) : r.length < W + W + 1 := by
  match r with
  | [] => exact Nat.zero_lt_succ _
  | s :: r0 =>
    cases Nat.lt_or_ge (s :: r0).length (W + W + 1) with
    | inl hl => exact hl
    | inr hge =>
      have h0 : W + W <= r0.length := Nat.le_of_succ_le_succ hge
      have hW : W <= r0.length := Nat.le_trans (Nat.le_add_right W W) h0
      have hW2 : W <= (dp W r0).length := dp_ge W W r0 h0
      have h' : (match takeN W r0 with
        | none => none
        | some (u, r1) => match takeN W r1 with
          | none => none
          | some (v, r2) => some ((s, (Found.Pnp2453.valB u, Found.Pnp2453.valB v)), r2)) = none := h
      rw [takeN_ok W r0 hW] at h'
      have h'' : (match takeN W (dp W r0) with
          | none => none
          | some (v, r2) => some ((s, (Found.Pnp2453.valB (tk W r0), Found.Pnp2453.valB v)), r2)) = none := h'
      rw [takeN_ok W (dp W r0) hW2] at h''
      cases h''

/-- One token step. Phases: 0 CNF level, 1 clause level, 2 after the CNF, 3 failure. -/
def stepV (W : Nat) : Prod Nat (List Bool) -> Prod Nat (List Bool)
  | (0, []) => (3, [])
  | (0, false :: r) => (2, r)
  | (0, true :: r) => (1, r)
  | (1, []) => (3, [])
  | (1, false :: r) => (0, r)
  | (1, true :: r) => cond (Nat.ble (W + W + 1) r.length) (1, dp (W + W + 1) r) (3, [])
  | (2, []) => (2, [])
  | (2, _ :: _) => (3, [])
  | (_ + 3, _) => (3, [])

def runV (W : Nat) : Nat -> Prod Nat (List Bool) -> Prod Nat (List Bool)
  | 0, s => s
  | n + 1, s => runV W n (stepV W s)

theorem run_add (W : Nat) : forall (a b : Nat) (s : Prod Nat (List Bool)), runV W (a + b) s = runV W b (runV W a s)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by
    have e : a + 1 + b = (a + b) + 1 := by lib_nat
    rw [e]
    exact run_add W a b (stepV W s)

theorem absorb (W : Nat) : forall (n : Nat) (r : List Bool), (runV W n (3, r)).1 = 3
  | 0, _ => rfl
  | n + 1, _ => absorb W n []

theorem two_stay (W : Nat) : forall n : Nat, runV W n (2, []) = (2, [])
  | 0 => rfl
  | n + 1 => two_stay W n

theorem cl_some (W : Nat) : forall (k : Nat) (r : List Bool) (c : List Lit) (r2 : List Bool),
    clP W k r = some (c, r2) -> runV W (c.length + 1) (1, r) = (0, r2)
  | 0, _, _, _, h => by cases h
  | _ + 1, [], _, _, h => by cases h
  | _ + 1, false :: r, c, r2, h => by
    have ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj h)
    rw [<- q1, <- q2]
    rfl
  | k + 1, true :: r, c, r2, h => by
    have h' : (match litP W r with
      | none => none
      | some (l, r1) => match clP W k r1 with
        | none => none
        | some (c, r2) => some (l :: c, r2)) = some (c, r2) := h
    cases h1 : litP W r with
    | none => rw [h1] at h'; cases h'
    | some p =>
      cases p with
      | mk l r1 =>
        rw [h1] at h'
        have h'' : (match clP W k r1 with
          | none => none
          | some (c', r2') => some (l :: c', r2')) = some (c, r2) := h'
        cases h2 : clP W k r1 with
        | none => rw [h2] at h''; cases h''
        | some q =>
          cases q with
          | mk c' r3 =>
            rw [h2] at h''
            have ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj h'')
            rw [<- q1, <- q2]
            have ⟨b1, b2⟩ := lit_step W r l r1 h1
            show runV W (c'.length + 1) (cond (Nat.ble (W + W + 1) r.length) (1, dp (W + W + 1) r) (3, [])) = (0, r3)
            rw [b1, b2]
            exact cl_some W k r1 c' r3 h2

theorem cl_none (W : Nat) : forall (k : Nat) (r : List Bool), r.length < k -> clP W k r = none ->
    forall m, r.length + 1 <= m -> (runV W m (1, r)).1 = 3
  | 0, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | _ + 1, [], _, _, m, hm => by
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero _)
    | succ m' => exact absorb W m' []
  | _ + 1, false :: _, _, h, _, _ => by cases h
  | k + 1, true :: r, hk, h, m, hm => by
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero _)
    | succ m' =>
      show (runV W m' (cond (Nat.ble (W + W + 1) r.length) (1, dp (W + W + 1) r) (3, []))).1 = 3
      cases h1 : litP W r with
      | none =>
        have hb : Nat.ble (W + W + 1) r.length = false := by
          cases hb' : Nat.ble (W + W + 1) r.length with
          | false => rfl
          | true => exact absurd (Nat.le_of_ble_eq_true hb') (Nat.not_le_of_gt (lit_none W r h1))
        rw [hb]
        exact absorb W m' []
      | some p =>
        cases p with
        | mk l r1 =>
          have h' : (match litP W r with
            | none => none
            | some (l, r1) => match clP W k r1 with
              | none => none
              | some (c, r2) => some (l :: c, r2)) = none := h
          rw [h1] at h'
          have h'' : (match clP W k r1 with
            | none => none
            | some (c', r2') => some (l :: c', r2')) = none := h'
          have h2 : clP W k r1 = none := by
            cases h3 : clP W k r1 with
            | none => rfl
            | some q =>
              rw [h3] at h''
              cases q with
              | mk _ _ => cases h''
          have ⟨b1, b2⟩ := lit_step W r l r1 h1
          rw [b1, b2]
          have hr1 : r1.length <= r.length := by
            rw [(litP_sound W r l r1 h1).1, Found.Pnp2398.len_appG]
            exact Nat.le_add_left _ _
          exact cl_none W k r1 (Nat.lt_of_le_of_lt hr1 (Nat.lt_of_succ_lt_succ hk)) h2 m'
            (Nat.le_trans (Nat.succ_le_succ hr1) (Nat.le_of_succ_le_succ hm))

def stF : List (List Lit) -> Nat
  | [] => 1
  | c :: f => c.length + 1 + 1 + stF f

theorem cl_len (W : Nat) (c : List Lit) : c.length + 1 <= (encClB W c).length := len_cl W c

theorem stF_le (W N : Nat) : forall (k : Nat) (r : List Bool) (f : List (List Lit)) (r2 : List Bool),
    cnfP W N k r = some (f, r2) -> stF f + r2.length <= r.length
  | 0, _, _, _, h => by cases h
  | _ + 1, [], _, _, h => by cases h
  | _ + 1, false :: r, f, r2, h => by
    have ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj h)
    rw [<- q1, <- q2]
    exact Nat.le_of_eq (by show 1 + r.length = r.length + 1; lib_nat)
  | k + 1, true :: r, f, r2, h => by
    have h' : (match clP W N r with
      | none => none
      | some (c, r1) => match cnfP W N k r1 with
        | none => none
        | some (f, r2) => some (c :: f, r2)) = some (f, r2) := h
    cases h1 : clP W N r with
    | none => rw [h1] at h'; cases h'
    | some p =>
      cases p with
      | mk c r1 =>
        rw [h1] at h'
        have h'' : (match cnfP W N k r1 with
          | none => none
          | some (f', r2') => some (c :: f', r2')) = some (f, r2) := h'
        cases h2 : cnfP W N k r1 with
        | none => rw [h2] at h''; cases h''
        | some q =>
          cases q with
          | mk f' r3 =>
            rw [h2] at h''
            have ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj h'')
            rw [<- q1, <- q2]
            have ih := stF_le W N k r1 f' r3 h2
            have er : r.length = (encClB W c).length + r1.length := by
              rw [(clP_sound W N r c r1 h1).1, Found.Pnp2398.len_appG]
            show c.length + 1 + 1 + stF f' + r3.length <= r.length + 1
            rw [er]
            have e2 : c.length + 1 + 1 + stF f' + r3.length = (c.length + 1) + (stF f' + r3.length) + 1 := by lib_nat
            rw [e2]
            exact Nat.succ_le_succ (Nat.add_le_add (cl_len W c) ih)

theorem cnf_some (W N : Nat) : forall (k : Nat) (r : List Bool) (f : List (List Lit)) (r2 : List Bool),
    r.length <= N -> cnfP W N k r = some (f, r2) -> runV W (stF f) (0, r) = (2, r2)
  | 0, _, _, _, _, h => by cases h
  | _ + 1, [], _, _, _, h => by cases h
  | _ + 1, false :: r, f, r2, _, h => by
    have ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj h)
    rw [<- q1, <- q2]
    rfl
  | k + 1, true :: r, f, r2, hN, h => by
    have h' : (match clP W N r with
      | none => none
      | some (c, r1) => match cnfP W N k r1 with
        | none => none
        | some (f, r2) => some (c :: f, r2)) = some (f, r2) := h
    cases h1 : clP W N r with
    | none => rw [h1] at h'; cases h'
    | some p =>
      cases p with
      | mk c r1 =>
        rw [h1] at h'
        have h'' : (match cnfP W N k r1 with
          | none => none
          | some (f', r2') => some (c :: f', r2')) = some (f, r2) := h'
        cases h2 : cnfP W N k r1 with
        | none => rw [h2] at h''; cases h''
        | some q =>
          cases q with
          | mk f' r3 =>
            rw [h2] at h''
            have ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj h'')
            rw [<- q1, <- q2]
            have hr1 : r1.length <= r.length := by
              rw [(clP_sound W N r c r1 h1).1, Found.Pnp2398.len_appG]
              exact Nat.le_add_left _ _
            show runV W (c.length + 1 + 1 + stF f') (0, true :: r) = (2, r3)
            rw [run_add]
            have e1 : runV W (c.length + 1 + 1) (0, true :: r) = (0, r1) := cl_some W N r c r1 h1
            rw [e1]
            exact cnf_some W N k r1 f' r3 (Nat.le_trans hr1 (Nat.le_trans (Nat.le_succ _) hN)) h2

theorem cnf_none (W N : Nat) : forall (k : Nat) (r : List Bool), r.length <= k -> r.length <= N -> cnfP W N k r = none ->
    forall m, r.length + 1 <= m -> (runV W m (0, r)).1 = 3
  | 0, [], _, _, _, m, hm => by
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero _)
    | succ m' => exact absorb W m' []
  | 0, _ :: _, hk, _, _, _, _ => absurd hk (Nat.not_succ_le_zero _)
  | _ + 1, [], _, _, _, m, hm => by
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero _)
    | succ m' => exact absorb W m' []
  | _ + 1, false :: _, _, _, h, _, _ => by cases h
  | k + 1, true :: r, hk, hN, h, m, hm => by
    cases h1 : clP W N r with
    | none =>
      cases m with
      | zero => exact absurd hm (Nat.not_succ_le_zero _)
      | succ m' =>
        exact cl_none W N r (Nat.lt_of_succ_le hN) h1 m' (Nat.le_of_succ_le_succ hm)
    | some p =>
      cases p with
      | mk c r1 =>
        have h' : (match clP W N r with
          | none => none
          | some (c, r1) => match cnfP W N k r1 with
            | none => none
            | some (f, r2) => some (c :: f, r2)) = none := h
        rw [h1] at h'
        have h'' : (match cnfP W N k r1 with
          | none => none
          | some (f', r2') => some (c :: f', r2')) = none := h'
        have h2 : cnfP W N k r1 = none := by
          cases h3 : cnfP W N k r1 with
          | none => rfl
          | some q =>
            rw [h3] at h''
            cases q with
            | mk _ _ => cases h''
        have er : r.length = (encClB W c).length + r1.length := by
          rw [(clP_sound W N r c r1 h1).1, Found.Pnp2398.len_appG]
        have hcl := cl_len W c
        have hle : (c.length + 1 + 1) + (r1.length + 1) <= m := by
          refine Nat.le_trans ?_ hm
          show c.length + 1 + 1 + (r1.length + 1) <= r.length + 1 + 1
          rw [er]
          have e2 : c.length + 1 + 1 + (r1.length + 1) = (c.length + 1) + r1.length + 1 + 1 := by lib_nat
          rw [e2]
          exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add_right hcl _))
        have ⟨d, hd⟩ := Nat.le.dest hle
        have hm' : m = (c.length + 1 + 1) + (r1.length + 1 + d) := by
          rw [<- hd]
          lib_nat
        rw [hm', run_add]
        have e1 : runV W (c.length + 1 + 1) (0, true :: r) = (0, r1) := cl_some W N r c r1 h1
        rw [e1]
        have hr1 : r1.length <= r.length := by
          rw [er]
          exact Nat.le_add_left _ _
        exact cnf_none W N k r1 (Nat.le_trans hr1 (Nat.le_of_succ_le_succ hk))
          (Nat.le_trans hr1 (Nat.le_trans (Nat.le_succ _) hN)) h2 _ (Nat.le_add_right _ _)

theorem lead_hdr : forall (W : Nat) (r : List Bool), lead (hdr W ++ r) = W
  | 0, _ => rfl
  | W + 1, r => congrArg (· + 1) (lead_hdr W r)

theorem dp_hdr : forall (W : Nat) (r : List Bool), dp (W + 1) (hdr W ++ r) = r
  | 0, r => Found.Pnp2437.dp0 r
  | W + 1, r => dp_hdr W r

theorem hdr_none : forall y : List Bool, hdrP y = none -> dp (lead y + 1) y = []
  | [], _ => rfl
  | false :: _, h => by cases h
  | true :: y, h => by
    have h' : (match hdrP y with | none => none | some (w, r') => some (w + 1, r')) = none := h
    cases h1 : hdrP y with
    | none => exact hdr_none y h1
    | some p =>
      rw [h1] at h'
      cases p with
      | mk _ _ => cases h'

/-- The scanner accepts. -/
def okS (y : List Bool) : Bool := Nat.beq (runV (lead y) (y.length + 2) (0, dp (lead y + 1) y)).1 2

theorem ok_some (y : List Bool) (W : Nat) (f : List (List Lit)) (h : prs y = some (W, f)) : okS y = true := by
  unfold prs at h
  cases h1 : hdrP y with
  | none => rw [h1] at h; cases h
  | some p =>
    cases p with
    | mk W' r =>
      rw [h1] at h
      have ey := hdrP_sound y W' r h1
      have h' : (match cnfP W' r.length r.length r with
        | none => none
        | some (f, []) => some (W', f)
        | some (_, _ :: _) => none) = some (W, f) := h
      cases h2 : cnfP W' r.length r.length r with
      | none => rw [h2] at h'; cases h'
      | some q =>
        cases q with
        | mk f' rest =>
          cases rest with
          | cons _ _ => rw [h2] at h'; cases h'
          | nil =>
            have hs := stF_le W' r.length r.length r f' [] h2
            have hry : r.length <= y.length := by
              rw [ey, Found.Pnp2398.len_appG]
              exact Nat.le_add_left _ _
            have ⟨d, hd⟩ := Nat.le.dest (Nat.le_trans hs (Nat.le_trans hry (Nat.le_add_right y.length 2)))
            unfold okS
            rw [ey, lead_hdr, dp_hdr, <- ey, <- hd]
            show Nat.beq (runV W' (stF f' + 0 + d) (0, r)).1 2 = true
            rw [Nat.add_zero, run_add, cnf_some W' r.length r.length r f' [] (Nat.le_refl _) h2, two_stay]
            rfl

theorem ok_none (y : List Bool) (h : prs y = none) : okS y = false := by
  unfold prs at h
  cases h1 : hdrP y with
  | none =>
    unfold okS
    rw [hdr_none y h1]
    show Nat.beq (runV (lead y) (y.length + 1) (stepV (lead y) (0, []))).1 2 = false
    show Nat.beq (runV (lead y) (y.length + 1) (3, [])).1 2 = false
    rw [absorb]
    rfl
  | some p =>
    cases p with
    | mk W r =>
      rw [h1] at h
      have ey := hdrP_sound y W r h1
      have hry : r.length <= y.length := by
        rw [ey, Found.Pnp2398.len_appG]
        exact Nat.le_add_left _ _
      unfold okS
      rw [ey, lead_hdr, dp_hdr, <- ey]
      cases h2 : cnfP W r.length r.length r with
      | none =>
        rw [cnf_none W r.length r.length r (Nat.le_refl _) (Nat.le_refl _) h2 (y.length + 2)
          (Nat.le_trans (Nat.succ_le_succ hry) (Nat.le_succ _))]
        rfl
      | some q =>
        cases q with
        | mk f rest =>
          cases rest with
          | nil =>
            have h' : (match cnfP W r.length r.length r with
              | none => none
              | some (f, []) => some (W, f)
              | some (_, _ :: _) => none) = none := h
            rw [h2] at h'
            cases h'
          | cons b xs =>
            have hs := stF_le W r.length r.length r f (b :: xs) h2
            have hle : stF f + 1 <= y.length + 2 := by
              refine Nat.le_trans ?_ (Nat.le_trans hry (Nat.le_add_right y.length 2))
              refine Nat.le_trans ?_ hs
              exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _
            have ⟨d, hd⟩ := Nat.le.dest hle
            rw [<- hd, run_add, run_add, cnf_some W r.length r.length r f (b :: xs) (Nat.le_refl _) h2]
            show Nat.beq (runV W d (3, [])).1 2 = false
            rw [absorb]
            rfl

end Found.Pnp2458

#print axioms Found.Pnp2458.dpA
#print axioms Found.Pnp2458.dp_ge
#print axioms Found.Pnp2458.takeN_ok
#print axioms Found.Pnp2458.lenLit
#print axioms Found.Pnp2458.lit_step
#print axioms Found.Pnp2458.lit_none
#print axioms Found.Pnp2458.run_add
#print axioms Found.Pnp2458.absorb
#print axioms Found.Pnp2458.two_stay
#print axioms Found.Pnp2458.cl_some
#print axioms Found.Pnp2458.cl_none
#print axioms Found.Pnp2458.cl_len
#print axioms Found.Pnp2458.stF_le
#print axioms Found.Pnp2458.cnf_some
#print axioms Found.Pnp2458.cnf_none
#print axioms Found.Pnp2458.lead_hdr
#print axioms Found.Pnp2458.dp_hdr
#print axioms Found.Pnp2458.hdr_none
#print axioms Found.Pnp2458.ok_some
#print axioms Found.Pnp2458.ok_none
