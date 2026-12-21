/-
  lib/acc/AccAFCode.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha, step H2): a prefix
  code for AF formulas. encA writes a formula as a token list (neg 0, and 1, or 2, end of list 3, mod 4 then the
  modulus, variable i as i+5); decA reads it back with fuel. Round trip: decA n (encA F ++ rest) = some (F, rest) for
  n ≥ |encA F|. The code has length ≤ 3·szA F + lvA F and tokens < q + M + 5 when the variables are < q and the moduli
  ≤ M. So every formula of the class is the decoding of a word of fixed length over a fixed alphabet, which bounds the
  number of truth tables of the class by a power without enumerating formulas.
    encA/encL, decA/decL, app_assoc', len_enc_pos, head_enc, decL_head, dec_enc/decL_enc, len_enc/len_encL,
    VarB/VarBL, tok_enc/tok_encL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTailCount

namespace LibAccAFCode
open Found.Pnp815 LibAccAFSubst LibAccModelTr

mutual
def encA : AF → List Nat
  | .var i => [i + 5]
  | .neg f => 0 :: encA f
  | .andG l => 1 :: encL l
  | .orG l => 2 :: encL l
  | .modG m l => 4 :: m :: encL l
def encL : AFL → List Nat
  | .nil => [3]
  | .cons f l => encA f ++ encL l
end

mutual
def decA : Nat → List Nat → Option (AF × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, t :: ts => match t with
    | 0 => match decA n ts with
      | none => none
      | some (f, r) => some (.neg f, r)
    | 1 => match decL n ts with
      | none => none
      | some (l, r) => some (.andG l, r)
    | 2 => match decL n ts with
      | none => none
      | some (l, r) => some (.orG l, r)
    | 3 => none
    | 4 => match ts with
      | [] => none
      | m :: ts' => match decL n ts' with
        | none => none
        | some (l, r) => some (.modG m l, r)
    | k + 5 => some (.var k, ts)
def decL : Nat → List Nat → Option (AFL × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, t :: ts => match t with
    | 3 => some (.nil, ts)
    | 0 | 1 | 2 | 4 | _ + 5 => match decA n (t :: ts) with
      | none => none
      | some (f, r) => match decL n r with
        | none => none
        | some (l, r') => some (.cons f l, r')
end

theorem app_assoc' {A : Type} : ∀ (a b c : List A), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (app_assoc' a b c)

theorem len_enc_pos (F : AF) : 1 ≤ (encA F).length := by
  cases F with
  | var _ => exact Nat.le_refl 1
  | neg _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | andG _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | orG _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | modG _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem len_encL_pos : ∀ l : AFL, 1 ≤ (encL l).length
  | .nil => Nat.le_refl 1
  | .cons f l => by
    show 1 ≤ (encA f ++ encL l).length
    rw [LibAccCodeCost.len_app]
    exact Nat.le_trans (len_enc_pos f) (Nat.le_add_right _ _)

/-- On a token other than the end marker, decL reads one formula and then the rest of the list. -/
theorem decL_head (n : Nat) (F : AF) (Y : List Nat) :
    decL (n + 1) (encA F ++ Y) = (match decA n (encA F ++ Y) with
      | none => none
      | some (f, r) => match decL n r with
        | none => none
        | some (l, r') => some (.cons f l, r')) := by
  cases F <;> rfl

mutual
theorem dec_enc : ∀ (F : AF) (n : Nat) (rest : List Nat), (encA F).length ≤ n → decA n (encA F ++ rest) = some (F, rest)
  | .var i, n, rest, h => by
    match n, h with
    | 0, h => exact absurd (Nat.le_trans (len_enc_pos (AF.var i)) h) (Nat.not_succ_le_zero 0)
    | n' + 1, _ => rfl
  | .neg f, n, rest, h => by
    match n, h with
    | 0, h => exact absurd (Nat.le_trans (len_enc_pos (AF.neg f)) h) (Nat.not_succ_le_zero 0)
    | n' + 1, h =>
      have h' : (encA f).length ≤ n' := Nat.le_of_succ_le_succ h
      show (match decA n' (encA f ++ rest) with
        | none => none
        | some (f, r) => some (AF.neg f, r)) = _
      rw [dec_enc f n' rest h']
  | .andG l, n, rest, h => by
    match n, h with
    | 0, h => exact absurd (Nat.le_trans (len_enc_pos (AF.andG l)) h) (Nat.not_succ_le_zero 0)
    | n' + 1, h =>
      have h' : (encL l).length ≤ n' := Nat.le_of_succ_le_succ h
      show (match decL n' (encL l ++ rest) with
        | none => none
        | some (l, r) => some (AF.andG l, r)) = _
      rw [decL_enc l n' rest h']
  | .orG l, n, rest, h => by
    match n, h with
    | 0, h => exact absurd (Nat.le_trans (len_enc_pos (AF.orG l)) h) (Nat.not_succ_le_zero 0)
    | n' + 1, h =>
      have h' : (encL l).length ≤ n' := Nat.le_of_succ_le_succ h
      show (match decL n' (encL l ++ rest) with
        | none => none
        | some (l, r) => some (AF.orG l, r)) = _
      rw [decL_enc l n' rest h']
  | .modG m l, n, rest, h => by
    match n, h with
    | 0, h => exact absurd (Nat.le_trans (len_enc_pos (AF.modG m l)) h) (Nat.not_succ_le_zero 0)
    | n' + 1, h =>
      have h' : (encL l).length ≤ n' :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ h)
      show (match decL n' (encL l ++ rest) with
        | none => none
        | some (l, r) => some (AF.modG m l, r)) = _
      rw [decL_enc l n' rest h']
theorem decL_enc : ∀ (l : AFL) (n : Nat) (rest : List Nat), (encL l).length ≤ n → decL n (encL l ++ rest) = some (l, rest)
  | .nil, n, rest, h => by
    match n, h with
    | 0, h => exact absurd (Nat.le_trans (len_encL_pos AFL.nil) h) (Nat.not_succ_le_zero 0)
    | n' + 1, _ => rfl
  | .cons f l, n, rest, h => by
    match n, h with
    | 0, h => exact absurd (Nat.le_trans (len_encL_pos (AFL.cons f l)) h) (Nat.not_succ_le_zero 0)
    | n' + 1, h =>
      have hl : (encA f ++ encL l).length = (encA f).length + (encL l).length := LibAccCodeCost.len_app _ _
      have h1 : (encA f).length + (encL l).length ≤ n' + 1 := hl ▸ h
      have hf : (encA f).length ≤ n' :=
        Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left (len_encL_pos l) _) h1)
      have h2 : (encL l).length + 1 ≤ (encA f).length + (encL l).length :=
        Nat.le_trans (Nat.le_of_eq (Nat.add_comm (encL l).length 1)) (Nat.add_le_add_right (len_enc_pos f) _)
      have hl' : (encL l).length ≤ n' := Nat.le_of_succ_le_succ (Nat.le_trans h2 h1)
      show decL (n' + 1) ((encA f ++ encL l) ++ rest) = _
      rw [app_assoc', decL_head, dec_enc f n' (encL l ++ rest) hf]
      show (match decL n' (encL l ++ rest) with
        | none => none
        | some (l', r') => some (AFL.cons f l', r')) = _
      rw [decL_enc l n' rest hl']
end

mutual
theorem len_enc : ∀ F : AF, (encA F).length ≤ 3 * szA F + lvA F
  | .var _ => Nat.le_refl 1
  | .neg f => by
    show (encA f).length + 1 ≤ 3 * (szA f + 1) + lvA f
    have e : 3 * szA f + lvA f + 3 = 3 * (szA f + 1) + lvA f := by lib_nat
    exact Nat.le_trans (Nat.add_le_add_right (len_enc f) 1) (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) (Nat.le_of_eq e))
  | .andG l => by
    show (encL l).length + 1 ≤ 3 * (szL l + 1) + lvL l
    have e : 3 * szL l + lvL l + 1 + 2 = 3 * (szL l + 1) + lvL l := by lib_nat
    exact Nat.le_trans (Nat.add_le_add_right (len_encL l) 1) (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) (Nat.le_of_eq e))
  | .orG l => by
    show (encL l).length + 1 ≤ 3 * (szL l + 1) + lvL l
    have e : 3 * szL l + lvL l + 1 + 2 = 3 * (szL l + 1) + lvL l := by lib_nat
    exact Nat.le_trans (Nat.add_le_add_right (len_encL l) 1) (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) (Nat.le_of_eq e))
  | .modG _ l => by
    show (encL l).length + 1 + 1 ≤ 3 * (szL l + 1) + lvL l
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (len_encL l) 1) 1) (Nat.le_of_eq (by lib_nat))
theorem len_encL : ∀ l : AFL, (encL l).length ≤ 3 * szL l + lvL l + 1
  | .nil => Nat.le_refl 1
  | .cons f l => by
    show (encA f ++ encL l).length ≤ 3 * (szA f + szL l) + (lvA f + lvL l) + 1
    rw [LibAccCodeCost.len_app]
    exact Nat.le_trans (Nat.add_le_add (len_enc f) (len_encL l)) (Nat.le_of_eq (by lib_nat))
end

mutual
def VarB (q : Nat) : AF → Prop
  | .var i => i < q
  | .neg f => VarB q f
  | .andG l => VarBL q l
  | .orG l => VarBL q l
  | .modG _ l => VarBL q l
def VarBL (q : Nat) : AFL → Prop
  | .nil => True
  | .cons f l => VarB q f ∧ VarBL q l
end

def TokLt (T : Nat) (w : List Nat) : Prop := ∀ t, t ∈ w → t < T

theorem mem_appN : ∀ (a b : List Nat) (t : Nat), t ∈ a ++ b → t ∈ a ∨ t ∈ b
  | [], _, _, h => Or.inr h
  | x :: a, b, t, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 =>
      cases mem_appN a b t h2 with
      | inl h3 => exact Or.inl (List.Mem.tail _ h3)
      | inr h3 => exact Or.inr h3

theorem tok_app (T : Nat) (a b : List Nat) (ha : TokLt T a) (hb : TokLt T b) : TokLt T (a ++ b) :=
  fun t ht => match mem_appN a b t ht with
    | Or.inl h => ha t h
    | Or.inr h => hb t h

theorem tok_cons (T x : Nat) (a : List Nat) (hx : x < T) (ha : TokLt T a) : TokLt T (x :: a) :=
  fun t ht => by
    cases ht with
    | head => exact hx
    | tail _ h => exact ha t h

mutual
theorem tok_enc (q M : Nat) : ∀ F : AF, VarB q F → ModLe M F → TokLt (q + M + 5) (encA F)
  | .var i, hv, _ => tok_cons _ _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hv 5)
      (Nat.add_le_add_right (Nat.le_add_right q M) 5)) (fun _ h => nomatch h)
  | .neg f, hv, hm => tok_cons _ _ _ (Nat.lt_of_lt_of_le (by decide : 0 < 5) (Nat.le_add_left 5 _)) (tok_enc q M f hv hm)
  | .andG l, hv, hm => tok_cons _ _ _ (Nat.lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_add_left 5 _)) (tok_encL q M l hv hm)
  | .orG l, hv, hm => tok_cons _ _ _ (Nat.lt_of_lt_of_le (by decide : 2 < 5) (Nat.le_add_left 5 _)) (tok_encL q M l hv hm)
  | .modG m l, hv, hm => tok_cons _ _ _ (Nat.lt_of_lt_of_le (by decide : 4 < 5) (Nat.le_add_left 5 _))
      (tok_cons _ _ _ (Nat.lt_of_le_of_lt hm.1 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 5))
        (Nat.add_le_add_right (Nat.le_add_left M q) 5))) (tok_encL q M l hv hm.2))
theorem tok_encL (q M : Nat) : ∀ l : AFL, VarBL q l → ModLeL M l → TokLt (q + M + 5) (encL l)
  | .nil, _, _ => tok_cons _ _ _ (Nat.lt_of_lt_of_le (by decide : 3 < 5) (Nat.le_add_left 5 _)) (fun _ h => nomatch h)
  | .cons f l, hv, hm => tok_app _ _ _ (tok_enc q M f hv.1 hm.1) (tok_encL q M l hv.2 hm.2)
end

end LibAccAFCode

#print axioms LibAccAFCode.app_assoc'
#print axioms LibAccAFCode.len_enc_pos
#print axioms LibAccAFCode.len_encL_pos
#print axioms LibAccAFCode.decL_head
#print axioms LibAccAFCode.dec_enc
#print axioms LibAccAFCode.decL_enc
#print axioms LibAccAFCode.len_enc
#print axioms LibAccAFCode.len_encL
#print axioms LibAccAFCode.mem_appN
#print axioms LibAccAFCode.tok_app
#print axioms LibAccAFCode.tok_cons
#print axioms LibAccAFCode.tok_enc
#print axioms LibAccAFCode.tok_encL
