/-
  lib/acc/AccEasyDec.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: deciding, for one instance x,
  whether x has an easy witness, by finite search (no excluded middle). decUP, decAP, decALP are copies of
  Found.Pnp760.decU and Found.Pnp821.decA, decAL; dec_encP is Found.Pnp821.dec_enc for these copies. modLeB is a
  Boolean ModLe (modLeB_sound, modLeB_complete). easyB V x m Mh d Fb B searches all descriptions of length < B,
  decodes each with fuel Fb and checks moduli ≤ Mh, depth ≤ d + 2, nesting < Fb, code length < B and V x (tabA m f).
  easyB_true: easyB = true gives an easy witness; easyB_false: easyB = false gives NoEasyW (the hypothesis of
  no_easy_adv).
    decUP, decAP, decALP, decU_unAP, dec_encP, decL_encLP, modLeB, modLeLB, modLeB_sound, modLeLB_sound,
    modLeB_complete, modLeLB_complete, anyC, anyC_sound, anyC_app, anyC_consL, anyC_cube, anyUpTo, anyUpTo_sound,
    anyUpTo_of, chkF, chkE, chkF_sound, chkE_sound, easyB, easyB_true, easyB_false
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEncU

namespace LibAccEasyDec
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccModelTr LibAccEncLenA LibAccLBit
open LibAccNoEasy

def decUP : List Bool → Option (Prod Nat (List Bool))
  | [] => none
  | false :: r => some (0, r)
  | true :: r => match decUP r with
    | none => none
    | some (i, r') => some (i + 1, r')

mutual
def decAP : Nat → List Bool → Option (Prod AF (List Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [false] => none
  | _ + 1, false :: false :: r => match decUP r with
    | none => none
    | some (i, r') => some (.var i, r')
  | n + 1, false :: true :: r => match decAP n r with
    | none => none
    | some (f, r') => some (.neg f, r')
  | _ + 1, [true] => none
  | _ + 1, [true, false] => none
  | n + 1, true :: false :: false :: r => match decALP n r with
    | none => none
    | some (l, r') => some (.andG l, r')
  | n + 1, true :: false :: true :: r => match decALP n r with
    | none => none
    | some (l, r') => some (.orG l, r')
  | n + 1, true :: true :: r => match decUP r with
    | none => none
    | some (m, r1) => match decALP n r1 with
      | none => none
      | some (l, r') => some (.modG m l, r')
def decALP : Nat → List Bool → Option (Prod AFL (List Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: r => some (.nil, r)
  | n + 1, true :: r => match decAP n r with
    | none => none
    | some (f, r1) => match decALP n r1 with
      | none => none
      | some (l, r2) => some (.cons f l, r2)
end

theorem decU_unAP : ∀ (i : Nat) (r : List Bool), decUP (unAP i r) = some (i, r)
  | 0, _ => rfl
  | i + 1, r => by
    show (match decUP (unAP i r) with | none => none | some (i, r') => some (i + 1, r')) = some (i + 1, r)
    rw [decU_unAP i r]

theorem lt_lP (a b n : Nat) (h : a + b + 1 < n + 1) : a < n :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) (Nat.lt_of_succ_lt_succ h)
theorem lt_rP (a b n : Nat) (h : a + b + 1 < n + 1) : b < n :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) (Nat.lt_of_succ_lt_succ h)

mutual
theorem dec_encP : ∀ (f : AF) (n : Nat) (r : List Bool), mzP f < n → decAP n (encAP f r) = some (f, r)
  | .var i, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, _ => by
      show (match decUP (unAP i r) with | none => none | some (i, r') => some (AF.var i, r')) = _
      rw [decU_unAP]
  | .neg f, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, h => by
      show (match decAP n (encAP f r) with | none => none | some (f, r') => some (AF.neg f, r')) = _
      rw [dec_encP f n r (Nat.lt_of_succ_lt_succ h)]
  | .andG l, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, h => by
      show (match decALP n (encALP l r) with | none => none | some (l, r') => some (AF.andG l, r')) = _
      rw [decL_encLP l n r (Nat.lt_of_succ_lt_succ h)]
  | .orG l, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, h => by
      show (match decALP n (encALP l r) with | none => none | some (l, r') => some (AF.orG l, r')) = _
      rw [decL_encLP l n r (Nat.lt_of_succ_lt_succ h)]
  | .modG m l, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, h => by
      show (match decUP (unAP m (encALP l r)) with
        | none => none
        | some (m, r1) => match decALP n r1 with
          | none => none
          | some (l, r') => some (AF.modG m l, r')) = _
      rw [decU_unAP]
      show (match decALP n (encALP l r) with | none => none | some (l', r') => some (AF.modG m l', r')) = _
      rw [decL_encLP l n r (Nat.lt_of_succ_lt_succ h)]
theorem decL_encLP : ∀ (l : AFL) (n : Nat) (r : List Bool), mzLP l < n → decALP n (encALP l r) = some (l, r)
  | .nil, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, _ => rfl
  | .cons f l, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, h => by
      show (match decAP n (encAP f (encALP l r)) with
        | none => none
        | some (f, r1) => match decALP n r1 with
          | none => none
          | some (l, r2) => some (AFL.cons f l, r2)) = _
      rw [dec_encP f n _ (lt_lP _ _ n h)]
      show (match decALP n (encALP l r) with | none => none | some (l', r2) => some (AFL.cons f l', r2)) = _
      rw [decL_encLP l n r (lt_rP _ _ n h)]
end

mutual
def modLeB (M : Nat) : AF → Bool
  | .var _ => true
  | .neg f => modLeB M f
  | .andG l => modLeLB M l
  | .orG l => modLeLB M l
  | .modG m l => Nat.ble m M && modLeLB M l
def modLeLB (M : Nat) : AFL → Bool
  | .nil => true
  | .cons f l => modLeB M f && modLeLB M l
end

mutual
theorem modLeB_sound (M : Nat) : ∀ f : AF, modLeB M f = true → ModLe M f
  | .var _, _ => trivial
  | .neg f, h => modLeB_sound M f h
  | .andG l, h => modLeLB_sound M l h
  | .orG l, h => modLeLB_sound M l h
  | .modG _ l, h => match andB_true _ _ h with
    | ⟨h1, h2⟩ => ⟨Nat.le_of_ble_eq_true h1, modLeLB_sound M l h2⟩
theorem modLeLB_sound (M : Nat) : ∀ l : AFL, modLeLB M l = true → ModLeL M l
  | .nil, _ => trivial
  | .cons f l, h => match andB_true _ _ h with
    | ⟨h1, h2⟩ => ⟨modLeB_sound M f h1, modLeLB_sound M l h2⟩
end

mutual
theorem modLeB_complete (M : Nat) : ∀ f : AF, ModLe M f → modLeB M f = true
  | .var _, _ => rfl
  | .neg f, h => modLeB_complete M f h
  | .andG l, h => modLeLB_complete M l h
  | .orG l, h => modLeLB_complete M l h
  | .modG m l, h => by
    show (Nat.ble m M && modLeLB M l) = true
    rw [ble_of_le m M h.1, modLeLB_complete M l h.2]; rfl
theorem modLeLB_complete (M : Nat) : ∀ l : AFL, ModLeL M l → modLeLB M l = true
  | .nil, _ => rfl
  | .cons f l, h => by
    show (modLeB M f && modLeLB M l) = true
    rw [modLeB_complete M f h.1, modLeLB_complete M l h.2]; rfl
end

def anyC (c : List Bool → Bool) : List (List Bool) → Bool
  | [] => false
  | w :: ws => c w || anyC c ws

theorem anyC_sound (c : List Bool → Bool) : ∀ ws : List (List Bool), anyC c ws = true → ∃ w, c w = true
  | [], h => nomatch h
  | w :: ws, h => by
    revert h
    show (c w || anyC c ws) = true → _
    cases hw : c w with
    | true => exact fun _ => ⟨w, hw⟩
    | false => exact fun h => anyC_sound c ws h

theorem anyC_app (c : List Bool → Bool) : ∀ a b : List (List Bool), anyC c (a ++ b) = (anyC c a || anyC c b)
  | [], _ => rfl
  | w :: a, b => by
    show (c w || anyC c (a ++ b)) = ((c w || anyC c a) || anyC c b)
    rw [anyC_app c a b]
    cases c w with
    | true => rfl
    | false => rfl

theorem anyC_consL (c : List Bool → Bool) (b : Bool) : ∀ L : List (List Bool),
    anyC c (consL b L) = anyC (fun v => c (b :: v)) L
  | [] => rfl
  | v :: L => by
    show (c (b :: v) || anyC c (consL b L)) = (c (b :: v) || anyC (fun v => c (b :: v)) L)
    rw [anyC_consL c b L]

theorem or_tl {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem or_tr {a b : Bool} (h : b = true) : (a || b) = true := by rw [h]; cases a <;> rfl

theorem anyC_cube : ∀ (w : List Bool) (c : List Bool → Bool), c w = true → anyC c (cube w.length) = true
  | [], _, h => or_tl h
  | b :: w, c, h => by
    show anyC c (consL false (cube w.length) ++ consL true (cube w.length)) = true
    rw [anyC_app, anyC_consL, anyC_consL]
    cases b with
    | false => exact or_tl (anyC_cube w (fun v => c (false :: v)) h)
    | true => exact or_tr (anyC_cube w (fun v => c (true :: v)) h)

def anyUpTo (c : List Bool → Bool) : Nat → Bool
  | 0 => false
  | l + 1 => anyC c (cube l) || anyUpTo c l

theorem anyUpTo_sound (c : List Bool → Bool) : ∀ B : Nat, anyUpTo c B = true → ∃ w, c w = true
  | 0, h => nomatch h
  | l + 1, h => by
    revert h
    show (anyC c (cube l) || anyUpTo c l) = true → _
    cases ha : anyC c (cube l) with
    | true => exact fun _ => anyC_sound c (cube l) ha
    | false => exact fun h => anyUpTo_sound c l h

theorem anyUpTo_of (c : List Bool → Bool) (w : List Bool) (hw : c w = true) :
    ∀ B : Nat, w.length < B → anyUpTo c B = true
  | 0, h => absurd h (Nat.not_lt_zero _)
  | l + 1, h => by
    show (anyC c (cube l) || anyUpTo c l) = true
    cases Nat.decEq w.length l with
    | isTrue e => rw [← e]; exact or_tl (anyC_cube w c hw)
    | isFalse ne =>
      have hl : w.length < l := by
        cases Nat.decLt w.length l with
        | isTrue x => exact x
        | isFalse x => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.ge_of_not_lt x)) ne
      exact or_tr (anyUpTo_of c w hw l hl)

/-- The conditions on a decoded formula. -/
def chkF (V : List Bool → List Bool → Bool) (x : List Bool) (m Mh d Fb B : Nat) (f : AF) : Bool :=
  modLeB Mh f && (Nat.ble (dpA f) (d + 2) && (Nat.ble (mzP f + 1) Fb &&
    (Nat.ble ((encAP f []).length + 1) B && V x (tabA m f))))

def chkE (V : List Bool → List Bool → Bool) (x : List Bool) (m Mh d Fb B : Nat) (dsc : List Bool) : Bool :=
  match decAP Fb dsc with
  | none => false
  | some p => chkF V x m Mh d Fb B p.1

theorem chkF_sound (V : List Bool → List Bool → Bool) (x : List Bool) (m Mh d Fb B : Nat) (f : AF)
    (h : chkF V x m Mh d Fb B f = true) :
    ModLe Mh f ∧ dpA f ≤ d + 2 ∧ mzP f < Fb ∧ (encAP f []).length < B ∧ V x (tabA m f) = true :=
  match andB_true _ _ h with
  | ⟨h1, h2⟩ => match andB_true _ _ h2 with
    | ⟨h3, h4⟩ => match andB_true _ _ h4 with
      | ⟨h5, h6⟩ => match andB_true _ _ h6 with
        | ⟨h7, h8⟩ => ⟨modLeB_sound Mh f h1, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h5,
            Nat.le_of_ble_eq_true h7, h8⟩

theorem chkE_sound (V : List Bool → List Bool → Bool) (x : List Bool) (m Mh d Fb B : Nat) (dsc : List Bool)
    (h : chkE V x m Mh d Fb B dsc = true) : ∃ f : AF, chkF V x m Mh d Fb B f = true := by
  revert h
  unfold chkE
  cases decAP Fb dsc with
  | none => exact fun h => nomatch h
  | some p => exact fun h => ⟨p.1, h⟩

/-- Some description of length < B decodes to an easy witness formula. -/
def easyB (V : List Bool → List Bool → Bool) (x : List Bool) (m Mh d Fb B : Nat) : Bool :=
  anyUpTo (chkE V x m Mh d Fb B) B

/-- **easyB true: an easy witness.** -/
theorem easyB_true (V : List Bool → List Bool → Bool) (x : List Bool) (m Mh d Fb B : Nat)
    (h : easyB V x m Mh d Fb B = true) :
    ∃ f : AF, ModLe Mh f ∧ dpA f ≤ d + 2 ∧ mzP f < Fb ∧ (encAP f []).length < B ∧ V x (tabA m f) = true :=
  match anyUpTo_sound _ B h with
  | ⟨_, hw⟩ => match chkE_sound V x m Mh d Fb B _ hw with
    | ⟨f, hf⟩ => ⟨f, chkF_sound V x m Mh d Fb B f hf⟩

/-- **easyB false: no easy witness.** -/
theorem easyB_false (V : List Bool → List Bool → Bool) (x : List Bool) (m Mh d Fb B : Nat)
    (h : easyB V x m Mh d Fb B = false) : NoEasyW V m Mh d Fb B x := by
  intro f hM hd hmz hen hV
  have hc : chkE V x m Mh d Fb B (encAP f []) = true := by
    unfold chkE
    rw [dec_encP f Fb [] hmz]
    show (modLeB Mh f && (Nat.ble (dpA f) (d + 2) && (Nat.ble (mzP f + 1) Fb &&
      (Nat.ble ((encAP f []).length + 1) B && V x (tabA m f))))) = true
    rw [modLeB_complete Mh f hM, ble_of_le _ _ hd, ble_of_le _ _ hmz, ble_of_le _ _ hen, hV]
    rfl
  have ht := anyUpTo_of _ _ hc B hen
  unfold easyB at h
  rw [ht] at h
  exact nomatch h

end LibAccEasyDec

#print axioms LibAccEasyDec.decU_unAP
#print axioms LibAccEasyDec.lt_lP
#print axioms LibAccEasyDec.lt_rP
#print axioms LibAccEasyDec.dec_encP
#print axioms LibAccEasyDec.decL_encLP
#print axioms LibAccEasyDec.modLeB_sound
#print axioms LibAccEasyDec.modLeLB_sound
#print axioms LibAccEasyDec.modLeB_complete
#print axioms LibAccEasyDec.modLeLB_complete
#print axioms LibAccEasyDec.anyC_sound
#print axioms LibAccEasyDec.anyC_app
#print axioms LibAccEasyDec.anyC_consL
#print axioms LibAccEasyDec.or_tl
#print axioms LibAccEasyDec.or_tr
#print axioms LibAccEasyDec.anyC_cube
#print axioms LibAccEasyDec.anyUpTo_sound
#print axioms LibAccEasyDec.anyUpTo_of
#print axioms LibAccEasyDec.chkF_sound
#print axioms LibAccEasyDec.chkE_sound
#print axioms LibAccEasyDec.easyB_true
#print axioms LibAccEasyDec.easyB_false
