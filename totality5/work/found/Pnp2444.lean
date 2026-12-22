/-
  T330 piece 2444. found/Pnp2444 -- one step of the formula evaluator on encoded states (M8, evaluator step 1).

  The stack machine of Pnp2316 reads a formula code from the front. Here a state St.mk md code stk with input x is
  encoded as the list encS x st = enc (tr k) (enc v (enc code (enc S (enc x [])))): k is the mode number (F 0, L 1,
  D 2, done 3, err 4), v the value in unary (0 or 1), S the stack (frames enc (tr kind) (enc a (enc c [])) over a
  bottom frame of kind 4). The step gE is written with tk, dp, enc, lead and the selector selE only, so that it is
  polynomial-time computable (next piece); gE_ok: gE (encS x st) = encS x (stepE x st).
    * b2u, frE, botS, stkE, mdK, mdV, mkS, encS, kO vO cO sO xO, tO kdO faO fcO popO, pjS, pjF, pjB, decU_lead,
      beq_eq, beq_ne, gF, gL, gD, gE, gF_ok, gL_ok, gD_ok, gE_ok.
  CIC dependence: none.
-/
import found.Pnp2316
import found.Pnp241
import found.Pnp2442
import lib.Semi

namespace Found.Pnp2444

set_option autoImplicit false

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Pnp191 (asg)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp760 (decU)
open Found.Pnp2316 (St Md Fr LK stepE stepF stepL stepD varSt mdSt inc feedK closeK)

def b2u : Bool -> List Bool
  | true => [true]
  | false => []

def frE : Fr -> List Bool
  | .ng => enc (tr 0) (enc [] (enc [] []))
  | .lst (.an b) => enc (tr 1) (enc (b2u b) (enc [] []))
  | .lst (.orr b) => enc (tr 2) (enc (b2u b) (enc [] []))
  | .lst (.md m c) => enc (tr 3) (enc (tr m) (enc (tr c) []))

def botS : List Bool := enc (enc (tr 4) (enc [] (enc [] []))) []

def stkE : List Fr -> List Bool
  | [] => botS
  | f :: s => enc (frE f) (stkE s)

def mdK : Md -> Nat
  | .F => 0
  | .L => 1
  | .D _ => 2
  | .done _ => 3
  | .err => 4

def mdV : Md -> List Bool
  | .D v => b2u v
  | .done v => b2u v
  | .F => []
  | .L => []
  | .err => []

def mkS (k v c s x : List Bool) : List Bool := enc k (enc v (enc c (enc s (enc x []))))

def encS (x : List Bool) (st : St) : List Bool := mkS (tr (mdK st.md)) (mdV st.md) st.code (stkE st.stk) x

def kO (z : List Bool) : List Bool := fE z
def vO (z : List Bool) : List Bool := fE (sE z)
def cO (z : List Bool) : List Bool := fE (sE (sE z))
def sO (z : List Bool) : List Bool := fE (sE (sE (sE z)))
def xO (z : List Bool) : List Bool := fE (sE (sE (sE (sE z))))

def tO (S : List Bool) : List Bool := fE S
def kdO (S : List Bool) : List Bool := fE (tO S)
def faO (S : List Bool) : List Bool := fE (sE (tO S))
def fcO (S : List Bool) : List Bool := fE (sE (sE (tO S)))
def popO (S : List Bool) : List Bool := sE S

theorem pjS (k v c s x : List Bool) : kO (mkS k v c s x) = k /\ vO (mkS k v c s x) = v /\ cO (mkS k v c s x) = c /\
    sO (mkS k v c s x) = s /\ xO (mkS k v c s x) = x := by
  refine ⟨fE_enc _ _, ?_, ?_, ?_, ?_⟩
  · show fE (sE (enc k _)) = v
    rw [sE_enc, fE_enc]
  · show fE (sE (sE (enc k (enc v _)))) = c
    rw [sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE (enc k (enc v (enc c _)))))) = s
    rw [sE_enc, sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE (sE (enc k (enc v (enc c (enc s _)))))))) = x
    rw [sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]

theorem pjF (K A C rest : List Bool) : kdO (enc (enc K (enc A (enc C []))) rest) = K /\
    faO (enc (enc K (enc A (enc C []))) rest) = A /\ fcO (enc (enc K (enc A (enc C []))) rest) = C /\
    popO (enc (enc K (enc A (enc C []))) rest) = rest := by
  refine ⟨?_, ?_, ?_, sE_enc _ _⟩
  · show fE (fE (enc _ rest)) = K
    rw [fE_enc, fE_enc]
  · show fE (sE (fE (enc _ rest))) = A
    rw [fE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (fE (enc _ rest)))) = C
    rw [fE_enc, sE_enc, sE_enc, fE_enc]

theorem decU_lead : forall r : List Bool, (lead r < r.length -> decU r = some (lead r, dp (lead r + 1) r)) /\
    (r.length <= lead r -> decU r = none)
  | [] => ⟨fun h => absurd h (Nat.lt_irrefl 0), fun _ => rfl⟩
  | false :: r => ⟨fun _ => by
      show some (0, r) = some (0, dp 0 r)
      rw [Found.Pnp2437.dp0], fun h => absurd h (Nat.not_succ_le_zero _)⟩
  | true :: r => by
    have ih := decU_lead r
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show (match decU r with | none => none | some (i, r') => some (i + 1, r')) = some (lead r + 1, dp (lead r + 1) r)
      rw [ih.1 (Nat.lt_of_succ_lt_succ h)]
    · show (match decU r with | none => none | some (i, r') => some (i + 1, r')) = none
      rw [ih.2 (Nat.le_of_succ_le_succ h)]

theorem beq_eq : forall a b : Nat, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

theorem beq_ne : forall a b : Nat, Nat.beq a b = false -> a <= b -> a + 1 <= b
  | 0, 0, h, _ => Bool.noConfusion h
  | 0, _ + 1, _, _ => Nat.succ_le_succ (Nat.zero_le _)
  | _ + 1, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h, hl => Nat.succ_le_succ (beq_ne a b h (Nat.le_of_succ_le_succ hl))

/-! The step. -/

def gF (z : List Bool) : List Bool :=
  selE (mkS (tr 4) [] (xO z) (sO z) (xO z))
    (selE
      (selE
        (selE (mkS (tr 2) (tr (lead (tk 1 (dp (lead (dp 2 (cO z))) (xO z))))) (dp (lead (dp 2 (cO z)) + 1) (dp 2 (cO z)))
            (sO z) (xO z))
          (mkS (tr 4) [] (dp 2 (cO z)) (sO z) (xO z)) (lead (dp 2 (cO z)) + 1) (dp 2 (cO z)).length)
        (mkS (tr 0) [] (dp 2 (cO z)) (enc (frE .ng) (sO z)) (xO z)) (lead (tk 1 (dp 1 (cO z)))) 0)
      (selE
        (selE (mkS (tr 4) [] (xO z) (sO z) (xO z))
          (selE (mkS (tr 1) [] (dp 3 (cO z)) (enc (frE (.lst (.an true))) (sO z)) (xO z))
            (mkS (tr 1) [] (dp 3 (cO z)) (enc (frE (.lst (.orr false))) (sO z)) (xO z)) (lead (tk 1 (dp 2 (cO z)))) 0)
          (tk 3 (cO z)).length 2)
        (selE (mkS (tr 1) [] (dp (lead (dp 2 (cO z)) + 1) (dp 2 (cO z)))
            (enc (enc (tr 3) (enc (tr (lead (dp 2 (cO z)))) (enc (tr 0) []))) (sO z)) (xO z))
          (mkS (tr 4) [] (dp 2 (cO z)) (sO z) (xO z)) (lead (dp 2 (cO z)) + 1) (dp 2 (cO z)).length)
        (lead (tk 1 (dp 1 (cO z)))) 0)
      (lead (tk 1 (cO z))) 0)
    (tk 3 (cO z)).length 1

def gL (z : List Bool) : List Bool :=
  selE (mkS (tr 4) [] [] (sO z) (xO z))
    (selE
      (selE (mkS (tr 4) [] (dp 1 (cO z)) (popO (sO z)) (xO z))
        (selE (mkS (tr 2) (selE (faO (sO z)) (tk 1 (fcO (sO z))) (kdO (sO z)).length 2) (dp 1 (cO z)) (popO (sO z)) (xO z))
          (mkS (tr 4) [] (dp 1 (cO z)) (sO z) (xO z)) (kdO (sO z)).length 3)
        (kdO (sO z)).length 0)
      (mkS (tr 0) [] (dp 1 (cO z)) (sO z) (xO z)) (lead (tk 1 (cO z))) 0)
    (tk 1 (cO z)).length 0

def incC (S : List Bool) : List Bool :=
  selE (selE [] (true :: fcO S) (faO S).length ((fcO S).length + 1)) (true :: fcO S) ((fcO S).length + 1) (faO S).length

def gD (z : List Bool) : List Bool :=
  selE (mkS (tr 2) (dp (vO z).length [true]) (cO z) (popO (sO z)) (xO z))
    (selE (mkS (tr 1) [] (cO z) (enc (enc (tr 1) (enc (tk (vO z).length (faO (sO z))) (enc [] []))) (popO (sO z))) (xO z))
      (selE (mkS (tr 1) [] (cO z) (enc (enc (tr 2) (enc (tk 1 (faO (sO z) ++ vO z)) (enc [] []))) (popO (sO z))) (xO z))
        (selE (mkS (tr 1) [] (cO z) (enc (enc (tr 3) (enc (faO (sO z)) (enc (selE (incC (sO z)) (fcO (sO z)) 1 (vO z).length) [])))
            (popO (sO z))) (xO z))
          (mkS (tr 3) (vO z) (cO z) (sO z) (xO z)) (kdO (sO z)).length 3)
        (kdO (sO z)).length 2)
      (kdO (sO z)).length 1)
    (kdO (sO z)).length 0

def gE (z : List Bool) : List Bool :=
  selE (gF z) (selE (gL z) (selE (gD z) z (kO z).length 2) (kO z).length 1) (kO z).length 0

/-! Projections of stacks. -/

theorem pjBot : kdO (stkE []) = tr 4 /\ faO (stkE []) = [] /\ fcO (stkE []) = [] /\ popO (stkE []) = [] := pjF (tr 4) [] [] []
theorem pjNg (s : List Fr) : kdO (stkE (.ng :: s)) = tr 0 /\ faO (stkE (.ng :: s)) = [] /\
    fcO (stkE (.ng :: s)) = [] /\ popO (stkE (.ng :: s)) = stkE s := pjF (tr 0) [] [] (stkE s)
theorem pjAn (b : Bool) (s : List Fr) : kdO (stkE (.lst (.an b) :: s)) = tr 1 /\ faO (stkE (.lst (.an b) :: s)) = b2u b /\
    fcO (stkE (.lst (.an b) :: s)) = [] /\ popO (stkE (.lst (.an b) :: s)) = stkE s := pjF (tr 1) (b2u b) [] (stkE s)
theorem pjOr (b : Bool) (s : List Fr) : kdO (stkE (.lst (.orr b) :: s)) = tr 2 /\ faO (stkE (.lst (.orr b) :: s)) = b2u b /\
    fcO (stkE (.lst (.orr b) :: s)) = [] /\ popO (stkE (.lst (.orr b) :: s)) = stkE s := pjF (tr 2) (b2u b) [] (stkE s)
theorem pjMd (m c : Nat) (s : List Fr) : kdO (stkE (.lst (.md m c) :: s)) = tr 3 /\ faO (stkE (.lst (.md m c) :: s)) = tr m /\
    fcO (stkE (.lst (.md m c) :: s)) = tr c /\ popO (stkE (.lst (.md m c) :: s)) = stkE s := pjF (tr 3) (tr m) (tr c) (stkE s)

theorem inc_tr (m c : Nat) : selE (selE [] (true :: tr c) (tr m).length ((tr c).length + 1)) (true :: tr c)
    ((tr c).length + 1) (tr m).length = tr (inc m c) := by
  rw [Found.Owf147.tr_len, Found.Owf147.tr_len]
  cases h : Nat.beq (c + 1) m with
  | true =>
    have e := beq_eq _ _ h
    have v : inc m c = 0 := by
      show (match Nat.beq (c + 1) m with | true => 0 | false => c + 1) = 0
      rw [h]
    rw [v, sel_le _ _ (c + 1) m (Nat.le_of_eq e), sel_le _ _ m (c + 1) (Nat.le_of_eq e.symm)]
    rfl
  | false =>
    have v : inc m c = c + 1 := by
      show (match Nat.beq (c + 1) m with | true => 0 | false => c + 1) = c + 1
      rw [h]
    rw [v]
    cases Nat.lt_or_ge m (c + 1) with
    | inl hl =>
      rw [sel_gt _ _ (c + 1) m hl]
      rfl
    | inr hg =>
      rw [sel_le _ _ (c + 1) m hg, sel_gt _ _ m (c + 1) (beq_ne _ _ h hg)]
      rfl

theorem gD_ok (x : List Bool) (v : Bool) (code : List Bool) (stk : List Fr) :
    gD (encS x (St.mk (.D v) code stk)) = encS x (stepD v code stk) := by
  show gD (mkS (tr 2) (b2u v) code (stkE stk) x) = _
  have ⟨_, p2, p3, p4, p5⟩ := pjS (tr 2) (b2u v) code (stkE stk) x
  unfold gD
  rw [p2, p3, p4, p5]
  cases stk with
  | nil =>
    have ⟨q1, _, _, _⟩ := pjBot
    rw [q1, sel_gt _ _ (tr 4).length 0 (Nat.zero_lt_succ _), sel_gt _ _ (tr 4).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)),
      sel_gt _ _ (tr 4).length 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))),
      sel_gt _ _ (tr 4).length 3 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))]
    rfl
  | cons f s =>
    cases f with
    | ng =>
      have ⟨q1, _, _, q4⟩ := pjNg s
      rw [q1, q4, sel_le _ _ (tr 0).length 0 (Nat.le_refl 0)]
      cases v <;> rfl
    | lst k =>
      cases k with
      | an b =>
        have ⟨q1, q2, _, q4⟩ := pjAn b s
        rw [q1, q2, q4, sel_gt _ _ (tr 1).length 0 (Nat.zero_lt_succ _), sel_le _ _ (tr 1).length 1 (Nat.le_refl 1)]
        cases b <;> cases v <;> rfl
      | orr b =>
        have ⟨q1, q2, _, q4⟩ := pjOr b s
        rw [q1, q2, q4, sel_gt _ _ (tr 2).length 0 (Nat.zero_lt_succ _),
          sel_gt _ _ (tr 2).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)), sel_le _ _ (tr 2).length 2 (Nat.le_refl 2)]
        cases b <;> cases v <;> rfl
      | md m c =>
        have ⟨q1, q2, q3, q4⟩ := pjMd m c s
        unfold incC
        rw [q1, q2, q3, q4, sel_gt _ _ (tr 3).length 0 (Nat.zero_lt_succ _),
          sel_gt _ _ (tr 3).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)),
          sel_gt _ _ (tr 3).length 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))),
          sel_le _ _ (tr 3).length 3 (Nat.le_refl 3)]
        cases v with
        | false =>
          rw [sel_gt _ _ 1 (b2u false).length (Nat.zero_lt_succ 0)]
          rfl
        | true =>
          rw [sel_le _ _ 1 (b2u true).length (Nat.le_refl 1), inc_tr]
          rfl

theorem dp1c (b : Bool) (r : List Bool) : dp 1 (b :: r) = r := Found.Pnp2437.dp0 r
theorem dp2c (a b : Bool) (r : List Bool) : dp 2 (a :: b :: r) = r := Found.Pnp2437.dp0 r
theorem dp3c (a b c : Bool) (r : List Bool) : dp 3 (a :: b :: c :: r) = r := Found.Pnp2437.dp0 r

theorem gL_ok (x : List Bool) (code : List Bool) (stk : List Fr) :
    gL (encS x (St.mk .L code stk)) = encS x (stepL code stk) := by
  show gL (mkS (tr 1) [] code (stkE stk) x) = _
  have ⟨_, _, p3, p4, p5⟩ := pjS (tr 1) [] code (stkE stk) x
  unfold gL
  rw [p3, p4, p5]
  cases code with
  | nil =>
    rw [sel_le _ _ (tk 1 []).length 0 (Nat.le_refl 0)]
    cases stk <;> rfl
  | cons b r =>
    rw [sel_gt _ _ (tk 1 (b :: r)).length 0 (Nat.zero_lt_succ _), dp1c]
    cases b with
    | true =>
      rw [sel_gt _ _ (lead (tk 1 (true :: r))) 0 (Nat.zero_lt_succ _)]
      cases stk <;> rfl
    | false =>
      rw [sel_le _ _ (lead (tk 1 (false :: r))) 0 (Nat.le_refl 0)]
      cases stk with
      | nil =>
        have ⟨q1, _, _, _⟩ := pjBot
        rw [q1, sel_gt _ _ (tr 4).length 0 (Nat.zero_lt_succ _),
          sel_gt _ _ (tr 4).length 3 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))]
        rfl
      | cons f s =>
        cases f with
        | ng =>
          have ⟨q1, _, _, q4⟩ := pjNg s
          rw [q1, q4, sel_le _ _ (tr 0).length 0 (Nat.le_refl 0)]
          rfl
        | lst k =>
          cases k with
          | an c =>
            have ⟨q1, q2, _, q4⟩ := pjAn c s
            rw [q1, q2, q4, sel_gt _ _ (tr 1).length 0 (Nat.zero_lt_succ _),
              sel_le _ _ (tr 1).length 3 (Nat.succ_le_succ (Nat.zero_le _)),
              sel_le _ _ (tr 1).length 2 (Nat.succ_le_succ (Nat.zero_le _))]
            cases c <;> rfl
          | orr c =>
            have ⟨q1, q2, _, q4⟩ := pjOr c s
            rw [q1, q2, q4, sel_gt _ _ (tr 2).length 0 (Nat.zero_lt_succ _),
              sel_le _ _ (tr 2).length 3 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))),
              sel_le _ _ (tr 2).length 2 (Nat.le_refl 2)]
            cases c <;> rfl
          | md m c =>
            have ⟨q1, q2, q3, q4⟩ := pjMd m c s
            rw [q1, q2, q3, q4, sel_gt _ _ (tr 3).length 0 (Nat.zero_lt_succ _),
              sel_le _ _ (tr 3).length 3 (Nat.le_refl 3),
              sel_gt _ _ (tr 3).length 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))]
            cases c with
            | zero => rfl
            | succ c =>
              show mkS (tr 2) (true :: tk 0 (tr c)) r (stkE s) x = _
              rw [Found.Pnp2439.tk0]
              rfl

theorem asg_u : forall (x : List Bool) (i : Nat), tr (lead (tk 1 (dp i x))) = b2u (asg x i)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | false :: _, 0 => rfl
  | true :: x, 0 => by
    show tr (lead (tk 0 x) + 1) = [true]
    rw [Found.Pnp2439.tk0]
    rfl
  | _ :: x, i + 1 => asg_u x i

theorem gF_ok (x : List Bool) (code : List Bool) (stk : List Fr) :
    gF (encS x (St.mk .F code stk)) = encS x (stepF x stk code) := by
  show gF (mkS (tr 0) [] code (stkE stk) x) = _
  have ⟨_, _, p3, p4, p5⟩ := pjS (tr 0) [] code (stkE stk) x
  unfold gF
  rw [p3, p4, p5]
  match code with
  | [] =>
    rw [sel_le _ _ (tk 3 []).length 1 (Nat.zero_le 1)]
    rfl
  | [b] =>
    rw [sel_le _ _ (tk 3 [b]).length 1 (Nat.le_refl 1)]
    rfl
  | false :: false :: r =>
    rw [sel_gt _ _ (tk 3 (false :: false :: r)).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)),
      sel_le _ _ (lead (tk 1 (false :: false :: r))) 0 (Nat.le_refl 0),
      sel_le _ _ (lead (tk 1 (dp 1 (false :: false :: r)))) 0 (Nat.le_refl 0), dp2c]
    have hd := decU_lead r
    cases Nat.lt_or_ge (lead r) r.length with
    | inl hl =>
      rw [sel_le _ _ (lead r + 1) r.length hl, asg_u]
      show _ = encS x (varSt x stk r (decU r))
      rw [hd.1 hl]
      rfl
    | inr hg =>
      rw [sel_gt _ _ (lead r + 1) r.length (Nat.lt_succ_of_le hg)]
      show _ = encS x (varSt x stk r (decU r))
      rw [hd.2 hg]
      rfl
  | false :: true :: r =>
    rw [sel_gt _ _ (tk 3 (false :: true :: r)).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)),
      sel_le _ _ (lead (tk 1 (false :: true :: r))) 0 (Nat.le_refl 0),
      sel_gt _ _ (lead (tk 1 (dp 1 (false :: true :: r)))) 0 (Nat.zero_lt_succ _), dp2c]
    rfl
  | [true, false] =>
    rw [sel_gt _ _ (tk 3 [true, false]).length 1 (Nat.lt_succ_self 1),
      sel_gt _ _ (lead (tk 1 [true, false])) 0 (Nat.zero_lt_succ _),
      sel_le _ _ (lead (tk 1 (dp 1 [true, false]))) 0 (Nat.le_refl 0),
      sel_le _ _ (tk 3 [true, false]).length 2 (Nat.le_refl 2)]
    rfl
  | true :: false :: false :: r =>
    rw [sel_gt _ _ (tk 3 (true :: false :: false :: r)).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)),
      sel_gt _ _ (lead (tk 1 (true :: false :: false :: r))) 0 (Nat.zero_lt_succ _),
      sel_le _ _ (lead (tk 1 (dp 1 (true :: false :: false :: r)))) 0 (Nat.le_refl 0),
      sel_gt _ _ (tk 3 (true :: false :: false :: r)).length 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))),
      sel_le _ _ (lead (tk 1 (dp 2 (true :: false :: false :: r)))) 0 (Nat.le_refl 0), dp3c]
    rfl
  | true :: false :: true :: r =>
    rw [sel_gt _ _ (tk 3 (true :: false :: true :: r)).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)),
      sel_gt _ _ (lead (tk 1 (true :: false :: true :: r))) 0 (Nat.zero_lt_succ _),
      sel_le _ _ (lead (tk 1 (dp 1 (true :: false :: true :: r)))) 0 (Nat.le_refl 0),
      sel_gt _ _ (tk 3 (true :: false :: true :: r)).length 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))),
      sel_gt _ _ (lead (tk 1 (dp 2 (true :: false :: true :: r)))) 0 (Nat.zero_lt_succ _), dp3c]
    rfl
  | true :: true :: r =>
    rw [sel_gt _ _ (tk 3 (true :: true :: r)).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)),
      sel_gt _ _ (lead (tk 1 (true :: true :: r))) 0 (Nat.zero_lt_succ _),
      sel_gt _ _ (lead (tk 1 (dp 1 (true :: true :: r)))) 0 (Nat.zero_lt_succ _), dp2c]
    have hd := decU_lead r
    cases Nat.lt_or_ge (lead r) r.length with
    | inl hl =>
      rw [sel_le _ _ (lead r + 1) r.length hl]
      show _ = encS x (mdSt stk r (decU r))
      rw [hd.1 hl]
      rfl
    | inr hg =>
      rw [sel_gt _ _ (lead r + 1) r.length (Nat.lt_succ_of_le hg)]
      show _ = encS x (mdSt stk r (decU r))
      rw [hd.2 hg]
      rfl

theorem gE_ok (x : List Bool) (st : St) : gE (encS x st) = encS x (stepE x st) := by
  cases st with
  | mk md code stk =>
    cases md with
    | F =>
      unfold gE
      rw [show kO (encS x (St.mk .F code stk)) = tr 0 from (pjS (tr 0) [] code (stkE stk) x).1, sel_le _ _ (tr 0).length 0 (Nat.le_refl 0)]
      exact gF_ok x code stk
    | L =>
      unfold gE
      rw [show kO (encS x (St.mk .L code stk)) = tr 1 from (pjS (tr 1) [] code (stkE stk) x).1, sel_gt _ _ (tr 1).length 0 (Nat.zero_lt_succ _),
        sel_le _ _ (tr 1).length 1 (Nat.le_refl 1)]
      exact gL_ok x code stk
    | D v =>
      unfold gE
      rw [show kO (encS x (St.mk (.D v) code stk)) = tr 2 from (pjS (tr 2) (b2u v) code (stkE stk) x).1, sel_gt _ _ (tr 2).length 0 (Nat.zero_lt_succ _),
        sel_gt _ _ (tr 2).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)), sel_le _ _ (tr 2).length 2 (Nat.le_refl 2)]
      exact gD_ok x v code stk
    | done v =>
      unfold gE
      rw [show kO (encS x (St.mk (.done v) code stk)) = tr 3 from (pjS (tr 3) (b2u v) code (stkE stk) x).1, sel_gt _ _ (tr 3).length 0 (Nat.zero_lt_succ _),
        sel_gt _ _ (tr 3).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)),
        sel_gt _ _ (tr 3).length 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))]
      rfl
    | err =>
      unfold gE
      rw [show kO (encS x (St.mk .err code stk)) = tr 4 from (pjS (tr 4) [] code (stkE stk) x).1, sel_gt _ _ (tr 4).length 0 (Nat.zero_lt_succ _),
        sel_gt _ _ (tr 4).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)),
        sel_gt _ _ (tr 4).length 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))]
      rfl

end Found.Pnp2444

#print axioms Found.Pnp2444.pjS
#print axioms Found.Pnp2444.pjF
#print axioms Found.Pnp2444.decU_lead
#print axioms Found.Pnp2444.beq_eq
#print axioms Found.Pnp2444.beq_ne
#print axioms Found.Pnp2444.pjBot
#print axioms Found.Pnp2444.pjNg
#print axioms Found.Pnp2444.pjAn
#print axioms Found.Pnp2444.pjOr
#print axioms Found.Pnp2444.pjMd
#print axioms Found.Pnp2444.inc_tr
#print axioms Found.Pnp2444.gD_ok
#print axioms Found.Pnp2444.dp1c
#print axioms Found.Pnp2444.dp2c
#print axioms Found.Pnp2444.dp3c
#print axioms Found.Pnp2444.gL_ok
#print axioms Found.Pnp2444.asg_u
#print axioms Found.Pnp2444.gF_ok
#print axioms Found.Pnp2444.gE_ok
