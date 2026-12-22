/-
  T330 piece 2453. found/Pnp2453 -- parsing the Sigma_3-SAT encoding (M8, Sig3Lang bridge step 1).

  The instances of LibAccSig3Bin.Sig3Lang are encSig3 W f = 1^W 0 ++ encCnfB W f with literals s :: binT W t ++
  binT W i (t, i < 2^W). prs y reads the unary header, then clauses and literals (W-bit fields read back by valB),
  and succeeds exactly on these strings: prs_enc (WF W f gives prs (encSig3 W f) = some (W, f)) and prs_sound
  (prs y = some (W, f) gives y = encSig3 W f and WF W f). The fields are read with fuel |y|, which is enough since
  every literal and every clause takes at least one bit.
    * bv, valB, bitN_bv, binT_val, valB_lt, valB_binT, takeN, takeN_app, takeN_some, litP, litP_enc, litP_sound,
      clP, clP_enc, clP_sound, cnfP, cnfP_enc, cnfP_sound, hdrP, hdrP_enc, hdrP_sound, app_nil, len_cl, len_cnf, prs,
      prs_enc, prs_sound.
  CIC dependence: none.
-/
import lib.acc.AccSig3Bin
import found.Pnp2436

namespace Found.Pnp2453

set_option autoImplicit false

open LibAccCoEdCnf (Lit)
open LibAccBinCnf (encLitB encClB encCnfB)
open LibAccSig3Bin (hdr encSig3 WF WFc)
open LibAccHadAgree (binT bitN len_binT binT_inj)
open LibAccMcsp (Mem)

def bv : Bool -> Nat
  | false => 0
  | true => 1

/-- LSB-first value of a bit list. -/
def valB : List Bool -> Nat
  | [] => 0
  | b :: r => 2 * valB r + bv b

theorem bitN_bv : forall b : Bool, bitN (bv b) = b
  | false => rfl
  | true => rfl

theorem bv_lt : forall b : Bool, bv b < 2
  | false => Nat.zero_lt_succ _
  | true => Nat.lt_succ_self _

theorem binT_val : forall u : List Bool, binT u.length (valB u) = u
  | [] => rfl
  | b :: r => by
    have ⟨h1, h2⟩ := LibMod.md_unique (bv_lt b) (rfl : 2 * valB r + bv b = 2 * valB r + bv b)
    show bitN (LibMod.md 2 (2 * valB r + bv b)) :: binT r.length (LibMod.dv 2 (2 * valB r + bv b)) = b :: r
    rw [h1, h2, bitN_bv, binT_val r]

theorem valB_lt : forall u : List Bool, valB u < 2 ^ u.length
  | [] => Nat.zero_lt_succ 0
  | b :: r => by
    have ih := valB_lt r
    show 2 * valB r + bv b < 2 ^ r.length * 2
    have h1 : 2 * valB r + bv b + 1 <= 2 * valB r + 2 := Nat.add_le_add_left (bv_lt b) _
    have h2 : 2 * valB r + 2 = 2 * (valB r + 1) := rfl
    have h3 : 2 * (valB r + 1) <= 2 * 2 ^ r.length := Nat.mul_le_mul_left 2 ih
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h2) (Nat.le_trans h3 (Nat.le_of_eq (Nat.mul_comm 2 _))))

theorem valB_binT (W v : Nat) (h : v < 2 ^ W) : valB (binT W v) = v := by
  have e := binT_val (binT W v)
  rw [len_binT] at e
  have hl : valB (binT W v) < 2 ^ W := by
    have := valB_lt (binT W v)
    rw [len_binT] at this
    exact this
  exact binT_inj W _ _ hl h e

def takeN : Nat -> List Bool -> Option (Prod (List Bool) (List Bool))
  | 0, r => some ([], r)
  | _ + 1, [] => none
  | n + 1, b :: r => match takeN n r with
    | none => none
    | some (u, v) => some (b :: u, v)

theorem takeN_app : forall (u r : List Bool), takeN u.length (u ++ r) = some (u, r)
  | [], _ => rfl
  | b :: u, r => by
    show (match takeN u.length (u ++ r) with | none => none | some (u', v) => some (b :: u', v)) = _
    rw [takeN_app u r]

theorem takeN_some : forall (n : Nat) (r u v : List Bool), takeN n r = some (u, v) -> r = u ++ v /\ u.length = n
  | 0, r, u, v, h => by
    cases h
    exact ⟨rfl, rfl⟩
  | _ + 1, [], _, _, h => by cases h
  | n + 1, b :: r, u, v, h => by
    cases ht : takeN n r with
    | none =>
      have h' : (match takeN n r with | none => none | some (u', v') => some (b :: u', v')) = some (u, v) := h
      rw [ht] at h'
      cases h'
    | some p =>
      have h' : (match takeN n r with | none => none | some (u', v') => some (b :: u', v')) = some (u, v) := h
      rw [ht] at h'
      cases p with
      | mk u' v' =>
        have ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj h')
        have ⟨e1, e2⟩ := takeN_some n r u' v' ht
        rw [<- q1, <- q2, e1]
        exact ⟨rfl, congrArg (· + 1) e2⟩

def litP (W : Nat) : List Bool -> Option (Prod Lit (List Bool))
  | [] => none
  | s :: r => match takeN W r with
    | none => none
    | some (u, r1) => match takeN W r1 with
      | none => none
      | some (v, r2) => some ((s, (valB u, valB v)), r2)

theorem app3 (a b c : List Bool) : (a ++ b) ++ c = a ++ (b ++ c) := Found.Pnp2436.bassoc a b c

theorem litP_enc (W : Nat) (l : Lit) (h : l.2.1 < 2 ^ W /\ l.2.2 < 2 ^ W) (r : List Bool) :
    litP W (encLitB W l ++ r) = some (l, r) := by
  cases l with
  | mk s q =>
    cases q with
    | mk t i =>
      show litP W (s :: ((binT W t ++ binT W i) ++ r)) = _
      rw [app3]
      have e1 := takeN_app (binT W t) (binT W i ++ r)
      have e2 := takeN_app (binT W i) r
      rw [len_binT] at e1 e2
      show (match takeN W (binT W t ++ (binT W i ++ r)) with
        | none => none
        | some (u, r1) => match takeN W r1 with
          | none => none
          | some (v, r2) => some ((s, (valB u, valB v)), r2)) = _
      rw [e1]
      show (match takeN W (binT W i ++ r) with
          | none => none
          | some (v, r2) => some ((s, (valB (binT W t), valB v)), r2)) = _
      rw [e2]
      show some ((s, (valB (binT W t), valB (binT W i))), r) = _
      rw [valB_binT W t h.1, valB_binT W i h.2]

theorem litP_sound (W : Nat) (r : List Bool) (l : Lit) (r2 : List Bool) (h : litP W r = some (l, r2)) :
    r = encLitB W l ++ r2 /\ l.2.1 < 2 ^ W /\ l.2.2 < 2 ^ W := by
  match r with
  | [] => cases h
  | s :: r0 =>
    have h' : (match takeN W r0 with
      | none => none
      | some (u, r1) => match takeN W r1 with
        | none => none
        | some (v, r2) => some ((s, (valB u, valB v)), r2)) = some (l, r2) := h
    cases h1 : takeN W r0 with
    | none => rw [h1] at h'; cases h'
    | some p =>
      cases p with
      | mk u r1 =>
        rw [h1] at h'
        have h'' : (match takeN W r1 with
          | none => none
          | some (v, r2) => some ((s, (valB u, valB v)), r2)) = some (l, r2) := h'
        cases h2 : takeN W r1 with
        | none => rw [h2] at h''; cases h''
        | some q =>
          cases q with
          | mk v r3 =>
            rw [h2] at h''
            have ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj h'')
            rw [<- q1, <- q2]
            have ⟨a1, a2⟩ := takeN_some W r0 u r1 h1
            have ⟨b1, b2⟩ := takeN_some W r1 v r3 h2
            have hu : binT W (valB u) = u := by
              have := binT_val u
              rw [a2] at this
              exact this
            have hv : binT W (valB v) = v := by
              have := binT_val v
              rw [b2] at this
              exact this
            have lu : valB u < 2 ^ W := by
              have := valB_lt u
              rw [a2] at this
              exact this
            have lv : valB v < 2 ^ W := by
              have := valB_lt v
              rw [b2] at this
              exact this
            refine ⟨?_, lu, lv⟩
            show s :: r0 = s :: ((binT W (valB u) ++ binT W (valB v)) ++ r3)
            rw [hu, hv, a1, b1, app3]

def clP (W : Nat) : Nat -> List Bool -> Option (Prod (List Lit) (List Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: r => some ([], r)
  | k + 1, true :: r => match litP W r with
    | none => none
    | some (l, r1) => match clP W k r1 with
      | none => none
      | some (c, r2) => some (l :: c, r2)

theorem wfc_tail (W : Nat) (l : Lit) (c : List Lit) (h : WFc W (l :: c)) : WFc W c :=
  fun l' hm => h l' (Or.inr hm)

theorem wfc_head (W : Nat) (l : Lit) (c : List Lit) (h : WFc W (l :: c)) : l.2.1 < 2 ^ W /\ l.2.2 < 2 ^ W :=
  h l (Or.inl rfl)

theorem clP_enc (W : Nat) : forall (c : List Lit) (r : List Bool) (k : Nat), WFc W c -> c.length < k ->
    clP W k (encClB W c ++ r) = some (c, r)
  | [], _, 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _ + 1, _, _ => rfl
  | _ :: _, _, 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | l :: c, r, k + 1, hw, hk => by
    show clP W (k + 1) (true :: ((encLitB W l ++ encClB W c) ++ r)) = _
    rw [app3]
    show (match litP W (encLitB W l ++ (encClB W c ++ r)) with
      | none => none
      | some (l', r1) => match clP W k r1 with
        | none => none
        | some (c', r2) => some (l' :: c', r2)) = _
    rw [litP_enc W l (wfc_head W l c hw)]
    show (match clP W k (encClB W c ++ r) with
        | none => none
        | some (c', r2) => some (l :: c', r2)) = _
    rw [clP_enc W c r k (wfc_tail W l c hw) (Nat.lt_of_succ_lt_succ hk)]

theorem clP_sound (W : Nat) : forall (k : Nat) (r : List Bool) (c : List Lit) (r2 : List Bool),
    clP W k r = some (c, r2) -> r = encClB W c ++ r2 /\ WFc W c
  | 0, _, _, _, h => by cases h
  | _ + 1, [], _, _, h => by cases h
  | _ + 1, false :: r, c, r2, h => by
    cases h
    exact ⟨rfl, fun _ hm => False.elim hm⟩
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
            have ⟨a1, a2, a3⟩ := litP_sound W r l r1 h1
            have ⟨b1, b2⟩ := clP_sound W k r1 c' r3 h2
            refine ⟨?_, fun l' hm => ?_⟩
            · show true :: r = true :: ((encLitB W l ++ encClB W c') ++ r3)
              rw [a1, b1, app3]
            · cases hm with
              | inl e => rw [e]; exact ⟨a2, a3⟩
              | inr hm' => exact b2 l' hm'

def cnfP (W N : Nat) : Nat -> List Bool -> Option (Prod (List (List Lit)) (List Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: r => some ([], r)
  | k + 1, true :: r => match clP W N r with
    | none => none
    | some (c, r1) => match cnfP W N k r1 with
      | none => none
      | some (f, r2) => some (c :: f, r2)

theorem cnfP_enc (W N : Nat) : forall (f : List (List Lit)) (r : List Bool) (k : Nat), WF W f ->
    (forall c, Mem c f -> c.length < N) -> f.length < k -> cnfP W N k (encCnfB W f ++ r) = some (f, r)
  | [], _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _ + 1, _, _, _ => rfl
  | _ :: _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | c :: f, r, k + 1, hw, hN, hk => by
    show cnfP W N (k + 1) (true :: ((encClB W c ++ encCnfB W f) ++ r)) = _
    rw [app3]
    show (match clP W N (encClB W c ++ (encCnfB W f ++ r)) with
      | none => none
      | some (c', r1) => match cnfP W N k r1 with
        | none => none
        | some (f', r2) => some (c' :: f', r2)) = _
    rw [clP_enc W c _ N (hw c (Or.inl rfl)) (hN c (Or.inl rfl))]
    show (match cnfP W N k (encCnfB W f ++ r) with
        | none => none
        | some (f', r2) => some (c :: f', r2)) = _
    rw [cnfP_enc W N f r k (fun c' hm => hw c' (Or.inr hm)) (fun c' hm => hN c' (Or.inr hm)) (Nat.lt_of_succ_lt_succ hk)]

theorem cnfP_sound (W N : Nat) : forall (k : Nat) (r : List Bool) (f : List (List Lit)) (r2 : List Bool),
    cnfP W N k r = some (f, r2) -> r = encCnfB W f ++ r2 /\ WF W f
  | 0, _, _, _, h => by cases h
  | _ + 1, [], _, _, h => by cases h
  | _ + 1, false :: r, f, r2, h => by
    cases h
    exact ⟨rfl, fun _ hm => False.elim hm⟩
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
            have ⟨a1, a2⟩ := clP_sound W N r c r1 h1
            have ⟨b1, b2⟩ := cnfP_sound W N k r1 f' r3 h2
            refine ⟨?_, fun c' hm => ?_⟩
            · show true :: r = true :: ((encClB W c ++ encCnfB W f') ++ r3)
              rw [a1, b1, app3]
            · cases hm with
              | inl e => rw [e]; exact a2
              | inr hm' => exact b2 c' hm'

def hdrP : List Bool -> Option (Prod Nat (List Bool))
  | [] => none
  | false :: r => some (0, r)
  | true :: r => match hdrP r with
    | none => none
    | some (w, r') => some (w + 1, r')

theorem hdrP_enc : forall (W : Nat) (r : List Bool), hdrP (hdr W ++ r) = some (W, r)
  | 0, _ => rfl
  | W + 1, r => by
    show (match hdrP (hdr W ++ r) with | none => none | some (w, r') => some (w + 1, r')) = _
    rw [hdrP_enc W r]

theorem hdrP_sound : forall (y : List Bool) (W : Nat) (r : List Bool), hdrP y = some (W, r) -> y = hdr W ++ r
  | [], _, _, h => by cases h
  | false :: _, _, _, h => by cases h; rfl
  | true :: y, W, r, h => by
    have h' : (match hdrP y with | none => none | some (w, r') => some (w + 1, r')) = some (W, r) := h
    cases h1 : hdrP y with
    | none => rw [h1] at h'; cases h'
    | some p =>
      cases p with
      | mk w r' =>
        rw [h1] at h'
        have ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj h')
        rw [<- q1, <- q2, hdrP_sound y w r' h1]
        rfl

theorem app_nil : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (app_nil l)

theorem len_cl (W : Nat) : forall c : List Lit, c.length < (encClB W c).length
  | [] => Nat.zero_lt_succ 0
  | l :: c => by
    show c.length + 1 < (encLitB W l ++ encClB W c).length + 1
    rw [Found.Pnp2398.len_appG]
    exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le (len_cl W c) (Nat.le_add_left _ _))

theorem len_cnf (W : Nat) : forall f : List (List Lit), f.length < (encCnfB W f).length /\
    forall c, Mem c f -> c.length < (encCnfB W f).length
  | [] => ⟨Nat.zero_lt_succ 0, fun _ hm => False.elim hm⟩
  | c :: f => by
    have ⟨i1, i2⟩ := len_cnf W f
    have e : (encCnfB W (c :: f)).length = (encClB W c).length + (encCnfB W f).length + 1 := by
      show (encClB W c ++ encCnfB W f).length + 1 = _
      rw [Found.Pnp2398.len_appG]
    rw [e]
    refine ⟨Nat.succ_lt_succ (Nat.lt_of_lt_of_le i1 (Nat.le_add_left _ _)), fun c' hm => ?_⟩
    cases hm with
    | inl h => rw [h]; exact Nat.lt_of_lt_of_le (len_cl W c) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
    | inr h => exact Nat.lt_of_lt_of_le (i2 c' h) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))

def prs (y : List Bool) : Option (Prod Nat (List (List Lit))) :=
  match hdrP y with
  | none => none
  | some (W, r) => match cnfP W r.length r.length r with
    | none => none
    | some (f, []) => some (W, f)
    | some (_, _ :: _) => none

theorem prs_enc (W : Nat) (f : List (List Lit)) (h : WF W f) : prs (encSig3 W f) = some (W, f) := by
  unfold prs encSig3
  rw [hdrP_enc]
  have ⟨i1, i2⟩ := len_cnf W f
  have e := cnfP_enc W (encCnfB W f).length f [] (encCnfB W f).length h i2 i1
  rw [app_nil] at e
  show (match cnfP W (encCnfB W f).length (encCnfB W f).length (encCnfB W f) with
    | none => none
    | some (f, []) => some (W, f)
    | some (_, _ :: _) => none) = _
  rw [e]

theorem prs_sound (y : List Bool) (W : Nat) (f : List (List Lit)) (h : prs y = some (W, f)) :
    y = encSig3 W f /\ WF W f := by
  unfold prs at h
  cases h1 : hdrP y with
  | none => rw [h1] at h; cases h
  | some p =>
    cases p with
    | mk W' r =>
      rw [h1] at h
      have h' : (match cnfP W' r.length r.length r with
        | none => none
        | some (f, []) => some (W', f)
        | some (_, _ :: _) => none) = some (W, f) := h
      cases h2 : cnfP W' r.length r.length r with
      | none => rw [h2] at h'; cases h'
      | some q =>
        cases q with
        | mk f' rest =>
          rw [h2] at h'
          cases rest with
          | cons _ _ => cases h'
          | nil =>
            have ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj h')
            rw [<- q1, <- q2]
            have ⟨a1, a2⟩ := cnfP_sound W' r.length r.length r f' [] h2
            rw [app_nil] at a1
            refine ⟨?_, a2⟩
            rw [hdrP_sound y W' r h1, a1]
            rfl

end Found.Pnp2453

#print axioms Found.Pnp2453.bitN_bv
#print axioms Found.Pnp2453.bv_lt
#print axioms Found.Pnp2453.binT_val
#print axioms Found.Pnp2453.valB_lt
#print axioms Found.Pnp2453.valB_binT
#print axioms Found.Pnp2453.takeN_app
#print axioms Found.Pnp2453.takeN_some
#print axioms Found.Pnp2453.app3
#print axioms Found.Pnp2453.litP_enc
#print axioms Found.Pnp2453.litP_sound
#print axioms Found.Pnp2453.wfc_tail
#print axioms Found.Pnp2453.wfc_head
#print axioms Found.Pnp2453.clP_enc
#print axioms Found.Pnp2453.clP_sound
#print axioms Found.Pnp2453.cnfP_enc
#print axioms Found.Pnp2453.cnfP_sound
#print axioms Found.Pnp2453.hdrP_enc
#print axioms Found.Pnp2453.hdrP_sound
#print axioms Found.Pnp2453.app_nil
#print axioms Found.Pnp2453.len_cl
#print axioms Found.Pnp2453.len_cnf
#print axioms Found.Pnp2453.prs_enc
#print axioms Found.Pnp2453.prs_sound
