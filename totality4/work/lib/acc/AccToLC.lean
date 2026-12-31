/-
  lib/acc/AccToLC.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, statement S1 of window 5, corrected
  form): the formula-to-layered-circuit translation toLC as timed slots, and the value part of layer_form. A formula
  of found/Pnp815 with factor certificates fac (pairs (k, e) meaning (k+1)^e, as in AccModM) is compiled in post-order:
  the variables are slots 0 … n-1 (time 0); an AND/OR gate of height h is one slot at time (r+1)·h; a MOD m gate of
  height h has one piece slot modK (k+1) e per certificate pair at time (r+1)(h-1) + idxOf k ps + 1 and a main slot orK
  of the pieces (the CRT recombination) at time (r+1)·h; neg flips the flag of the wire. Here ps is any list
  containing the certificate primes (AccPrimeList.mods_in_ps) and r ≥ |ps|.
    compF, compL, compVF, compVL     slots and intended values
    toSlots, toLC                    the whole circuit: (r+1)·dpA f layers of timed slots and the output wire
    thmF, thmL                       every slot gives its intended value once all earlier slots do
    layer_value                      evLC n (toLC …) x = evA x f, under the certificate and variable hypotheses
    layer_count, layer_width         exactly (r+1)·dpA f layers, each with n + (compiled slots) gates
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTimedSlots
import lib.acc.AccPrimeList
import lib.acc.AccPnpBridge
import lib.acc.AccModM

namespace LibAccToLC
open Found.Pnp815 LibMod LibAccMultilin LibAccFermatInd LibAccEsymB LibAccLucasB LibAccModM LibAccLayerC
  LibAccTimedSlots LibAccPrimeList LibAccPnpBridge

def tMain (R h : Nat) : Nat := (R + 1) * h
def tPiece (R h i : Nat) : Nat := (R + 1) * (h - 1) + i + 1

/-- one piece slot per certificate pair. -/
def pieces (R : Nat) (ps : List Nat) (h : Nat) (ws : List (Nat × Bool)) : List (Nat × Nat) → List Slot
  | [] => []
  | ke :: ks => (tPiece R h (idxOf ke.1 ps), (GK.modK (ke.1 + 1) ke.2, ws)) :: pieces R ps h ws ks

/-- wires to the slots off, off+1, …, off+c-1. -/
def pwires (off : Nat) : Nat → List (Nat × Bool)
  | 0 => []
  | c + 1 => (off, false) :: pwires (off + 1) c

def nPieces : List (Nat × Nat) → Nat
  | [] => 0
  | _ :: ks => nPieces ks + 1

section
variable (R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat))

mutual
/-- slots of a formula placed from slot off on, and its output wire. -/
def compF : AF → Nat → List Slot × (Nat × Bool)
  | .var i, _ => ([], (i, false))
  | .neg f, off => ((compF f off).1, ((compF f off).2.1, !(compF f off).2.2))
  | .andG l, off => ((compL l off).1 ++ [(tMain R (dpL l + 1), (GK.andK, (compL l off).2))],
      (off + (compL l off).1.length, false))
  | .orG l, off => ((compL l off).1 ++ [(tMain R (dpL l + 1), (GK.orK, (compL l off).2))],
      (off + (compL l off).1.length, false))
  | .modG m l, off => ((compL l off).1 ++ (pieces R ps (dpL l + 1) (compL l off).2 (fac m) ++
      [(tMain R (dpL l + 1), (GK.orK, pwires (off + (compL l off).1.length) (nPieces (fac m))))]),
      (off + (compL l off).1.length + nPieces (fac m), false))
def compL : AFL → Nat → List Slot × List (Nat × Bool)
  | .nil, _ => ([], [])
  | .cons f l, off => ((compF f off).1 ++ (compL l (off + (compF f off).1.length)).1,
      (compF f off).2 :: (compL l (off + (compF f off).1.length)).2)
end

end

/-- the variable slots. -/
def varSlots : Nat → List Slot
  | 0 => []
  | n + 1 => varSlots n ++ [(0, (GK.passK, []))]

/-! ## Generic list facts (own recursion; the core List lemmas bring in propext). -/

theorem lenA {α : Type} : ∀ (A B : List α), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by show (A ++ B).length + 1 = A.length + 1 + B.length; rw [lenA A B, Nat.add_right_comm]

theorem nthS_app_l : ∀ (A B : List Slot) (j : Nat), j < A.length → nthS (A ++ B) j = nthS A j
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, j + 1, h => nthS_app_l A B j (Nat.lt_of_succ_lt_succ h)

theorem nthS_app_r : ∀ (A B : List Slot) (j : Nat), nthS (A ++ B) (A.length + j) = nthS B j
  | [], B, j => by show nthS B (0 + j) = nthS B j; rw [Nat.zero_add]
  | a :: A, B, j => by
    have e : (a :: A).length + j = (A.length + j) + 1 := by
      show A.length + 1 + j = A.length + j + 1; rw [Nat.add_right_comm]
    rw [e]; exact nthS_app_r A B j

theorem nthB_app_l : ∀ (A B : List Bool) (j : Nat), j < A.length → nthB (A ++ B) j = nthB A j
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, j + 1, h => nthB_app_l A B j (Nat.lt_of_succ_lt_succ h)

theorem nthB_app_r : ∀ (A B : List Bool) (j : Nat), nthB (A ++ B) (A.length + j) = nthB B j
  | [], B, j => by show nthB B (0 + j) = nthB B j; rw [Nat.zero_add]
  | a :: A, B, j => by
    have e : (a :: A).length + j = (A.length + j) + 1 := by
      show A.length + 1 + j = A.length + j + 1; rw [Nat.add_right_comm]
    rw [e]; exact nthB_app_r A B j

theorem max_le_l (a b : Nat) : a ≤ Nat.max a b := by
  show a ≤ (if a ≤ b then b else a)
  cases Nat.decLe a b with
  | isTrue h => exact h
  | isFalse _ => exact Nat.le_refl a

theorem max_le_r (a b : Nat) : b ≤ Nat.max a b := by
  show b ≤ (if a ≤ b then b else a)
  cases Nat.decLe a b with
  | isTrue _ => exact Nat.le_refl b
  | isFalse h =>
    match Nat.lt_or_ge b a with
    | Or.inl h1 => exact Nat.le_of_lt h1
    | Or.inr h1 => exact absurd h1 h

theorem pp_pow (p : Nat) : ∀ e, pp p e = p ^ e
  | 0 => rfl
  | e + 1 => by show p * pp p e = p ^ e * p; rw [pp_pow p e, Nat.mul_comm]

theorem pp_pos (k : Nat) : ∀ e, 0 < pp (k + 1) e
  | 0 => Nat.zero_lt_one
  | e + 1 => Nat.mul_pos (Nat.succ_pos k) (pp_pos k e)

theorem qs_pos : ∀ ks : List (Nat × Nat), AllL (fun q => 0 < q) (qsOf ks)
  | [] => trivial
  | ke :: ks => ⟨pp_pos ke.1 ke.2, qs_pos ks⟩

/-! ## Intended values. -/

/-- values of the formulas of a list. -/
def evLs (x : Nat → Bool) : AFL → List Bool
  | .nil => []
  | .cons f l => evA x f :: evLs x l

theorem allA_evLs (x : Nat → Bool) : ∀ l : AFL, allA x l = andL (evLs x l)
  | .nil => rfl
  | .cons f l => by show (evA x f && allA x l) = (evA x f && andL (evLs x l)); rw [allA_evLs x l]

theorem anyA_evLs (x : Nat → Bool) : ∀ l : AFL, anyA x l = orL (evLs x l)
  | .nil => rfl
  | .cons f l => by show (evA x f || anyA x l) = (evA x f || orL (evLs x l)); rw [anyA_evLs x l]

theorem cntT_evLs (x : Nat → Bool) : ∀ l : AFL, cntT x l = cntB (evLs x l)
  | .nil => rfl
  | .cons f l => by
    show (match evA x f with | true => 1 | false => 0) + cntT x l = bv (evA x f) + cntB (evLs x l)
    rw [cntT_evLs x l]; cases evA x f <;> rfl

/-- values of the piece slots. -/
def pieceV (c : Nat) : List (Nat × Nat) → List Bool
  | [] => []
  | ke :: ks => modB (pp (ke.1 + 1) ke.2) c :: pieceV c ks

theorem orL_pieceV (c : Nat) : ∀ ks, orL (pieceV c ks) = anyM c (qsOf ks)
  | [] => rfl
  | ke :: ks => by
    show (modB (pp (ke.1 + 1) ke.2) c || orL (pieceV c ks)) = (modB (pp (ke.1 + 1) ke.2) c || anyM c (qsOf ks))
    rw [orL_pieceV c ks]

theorem len_pieceV (c : Nat) : ∀ ks, (pieceV c ks).length = nPieces ks
  | [] => rfl
  | _ :: ks => by show (pieceV c ks).length + 1 = nPieces ks + 1; rw [len_pieceV c ks]

theorem len_pieces (R : Nat) (ps : List Nat) (h : Nat) (ws : List (Nat × Bool)) :
    ∀ ks, (pieces R ps h ws ks).length = nPieces ks
  | [] => rfl
  | _ :: ks => by show (pieces R ps h ws ks).length + 1 = nPieces ks + 1; rw [len_pieces R ps h ws ks]

section
variable (fac : Nat → List (Nat × Nat)) (x : Nat → Bool)

mutual
def compVF : AF → List Bool
  | .var _ => []
  | .neg f => compVF f
  | .andG l => compVL l ++ [evA x (.andG l)]
  | .orG l => compVL l ++ [evA x (.orG l)]
  | .modG m l => compVL l ++ (pieceV (cntT x l) (fac m) ++ [evA x (.modG m l)])
def compVL : AFL → List Bool
  | .nil => []
  | .cons f l => compVF f ++ compVL l
end

end

section
variable (R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (x : Nat → Bool)

mutual
theorem len_compF : ∀ (f : AF) (off : Nat), (compF R ps fac f off).1.length = (compVF fac x f).length
  | .var _, _ => rfl
  | .neg f, off => len_compF f off
  | .andG l, off => by
    show ((compL R ps fac l off).1 ++ _).length = (compVL fac x l ++ _).length
    rw [lenA, lenA, len_compL l off]; rfl
  | .orG l, off => by
    show ((compL R ps fac l off).1 ++ _).length = (compVL fac x l ++ _).length
    rw [lenA, lenA, len_compL l off]; rfl
  | .modG m l, off => by
    show ((compL R ps fac l off).1 ++ (pieces R ps (dpL l + 1) (compL R ps fac l off).2 (fac m) ++ _)).length =
      (compVL fac x l ++ (pieceV (cntT x l) (fac m) ++ _)).length
    rw [lenA, lenA, lenA, lenA, len_compL l off, len_pieces, len_pieceV]; rfl
theorem len_compL : ∀ (l : AFL) (off : Nat), (compL R ps fac l off).1.length = (compVL fac x l).length
  | .nil, _ => rfl
  | .cons f l, off => by
    show ((compF R ps fac f off).1 ++ (compL R ps fac l (off + (compF R ps fac f off).1.length)).1).length =
      (compVF fac x f ++ compVL fac x l).length
    rw [lenA, lenA, len_compF f off, len_compL l _]
end

end

/-! ## Hypotheses on the formula. -/

mutual
/-- every variable index is < n. -/
def VarsOK (n : Nat) : AF → Prop
  | .var i => i < n
  | .neg f => VarsOK n f
  | .andG l => VarsOKL n l
  | .orG l => VarsOKL n l
  | .modG _ l => VarsOKL n l
def VarsOKL (n : Nat) : AFL → Prop
  | .nil => True
  | .cons f l => VarsOK n f ∧ VarsOKL n l
end

/-- the certificate of a MOD m gate (pairs (k, e) meaning (k+1)^e; every k in ps). -/
def CertOK (ps : List Nat) (fac : Nat → List (Nat × Nat)) (m : Nat) : Prop :=
  SubB ps (facPs (fac m)) ∧ AllPrime (fac m) ∧ PCopL (qsOf (fac m)) ∧ prodL (qsOf (fac m)) = m

/-! ## The embedding of a block of slots into the whole circuit. -/

section
variable (S : List Slot) (V : List Bool)

def Emb (off : Nat) (A : List Slot) (VA : List Bool) : Prop :=
  A.length = VA.length ∧ ∀ j, j < A.length → off + j < S.length ∧ nthS S (off + j) = nthS A j ∧ nthB V (off + j) = nthB VA j

theorem emb_app (off : Nat) (A B : List Slot) (VA VB : List Bool) (hA : A.length = VA.length) (hB : B.length = VB.length)
    (h : Emb S V off (A ++ B) (VA ++ VB)) : Emb S V off A VA ∧ Emb S V (off + A.length) B VB := by
  refine ⟨⟨hA, fun j hj => ?_⟩, ⟨hB, fun j hj => ?_⟩⟩
  · have hj' : j < (A ++ B).length := by rw [lenA]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
    match h.2 j hj' with
    | ⟨h1, h2, h3⟩ =>
      refine ⟨h1, ?_, ?_⟩
      · rw [h2]; exact nthS_app_l A B j hj
      · rw [h3]; exact nthB_app_l VA VB j (by rw [← hA]; exact hj)
  · have hj' : A.length + j < (A ++ B).length := by rw [lenA]; exact Nat.add_lt_add_left hj _
    match h.2 (A.length + j) hj' with
    | ⟨h1, h2, h3⟩ =>
      rw [Nat.add_assoc]
      refine ⟨h1, ?_, ?_⟩
      · rw [h2]; exact nthS_app_r A B j
      · rw [h3, hA]; exact nthB_app_r VA VB j

/-- the gate of slot k gives its intended value once all earlier slots do. -/
def GateOK (k : Nat) : Prop :=
  ∀ vals, 1 ≤ (nthS S k).1 → Good S (nthB V) vals ((nthS S k).1 - 1) → evG vals (nthS S k).2 = nthB V k

def SlotsOK (off : Nat) (A : List Slot) : Prop := ∀ j, j < A.length → GateOK S V (off + j)

theorem slots_app (off : Nat) (A B : List Slot) (hA : SlotsOK S V off A) (hB : SlotsOK S V (off + A.length) B) :
    SlotsOK S V off (A ++ B) := fun j hj => by
  match Nat.lt_or_ge j A.length with
  | Or.inl h => exact hA j h
  | Or.inr h =>
    match Nat.le.dest h with
    | ⟨i, hi⟩ =>
      have hi' : i < B.length := by
        rw [lenA, ← hi] at hj; exact Nat.lt_of_add_lt_add_left hj
      have e : off + j = off + A.length + i := by rw [← hi, Nat.add_assoc]
      rw [e]; exact hB i hi'

end

theorem lt_one_of_lt {j a : Nat} (h : j < a + 1) (h2 : a ≤ j) : j = a :=
  Nat.le_antisymm (Nat.le_of_lt_succ h) h2

theorem tMain_sub (R d : Nat) : tMain R d ≤ tMain R (d + 1) - 1 := by
  show (R + 1) * d ≤ (R + 1) * (d + 1) - 1
  have e : (R + 1) * (d + 1) = (R + 1) * d + R + 1 := rfl
  rw [e]
  show (R + 1) * d ≤ (R + 1) * d + R
  exact Nat.le_add_right _ _

theorem tMain_mono (R : Nat) {a b : Nat} (h : a ≤ b) : tMain R a ≤ tMain R b := Nat.mul_le_mul_left _ h

theorem tMain_pos (R d : Nat) : 1 ≤ tMain R (d + 1) := by
  show 1 ≤ (R + 1) * (d + 1)
  exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le R)) (Nat.succ_le_succ (Nat.zero_le d))

/-! ## Pieces. -/

def nthP : List (Nat × Nat) → Nat → Nat × Nat
  | [], _ => (0, 0)
  | ke :: _, 0 => ke
  | _ :: ks, i + 1 => nthP ks i

theorem nthS_pieces (R : Nat) (ps : List Nat) (h : Nat) (ws : List (Nat × Bool)) : ∀ (ks : List (Nat × Nat)) (i : Nat),
    i < nPieces ks → nthS (pieces R ps h ws ks) i =
      (tPiece R h (idxOf (nthP ks i).1 ps), (GK.modK ((nthP ks i).1 + 1) (nthP ks i).2, ws))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ks, i + 1, hi => nthS_pieces R ps h ws ks i (Nat.lt_of_succ_lt_succ hi)

theorem nthB_pieceV (c : Nat) : ∀ (ks : List (Nat × Nat)) (i : Nat), i < nPieces ks →
    nthB (pieceV c ks) i = modB (pp ((nthP ks i).1 + 1) (nthP ks i).2) c
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ks, i + 1, hi => nthB_pieceV c ks i (Nat.lt_of_succ_lt_succ hi)

theorem subB_nth (ps : List Nat) : ∀ (ks : List (Nat × Nat)) (i : Nat), SubB ps (facPs ks) → i < nPieces ks →
    memB (nthP ks i).1 ps = true
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => h.1
  | _ :: ks, i + 1, h, hi => subB_nth ps ks i h.2 (Nat.lt_of_succ_lt_succ hi)

theorem tPiece_le (R d i : Nat) (h : i + 1 ≤ R) : tPiece R (d + 1) i ≤ tMain R (d + 1) - 1 := by
  show (R + 1) * d + i + 1 ≤ (R + 1) * d + R + 1 - 1
  show (R + 1) * d + (i + 1) ≤ (R + 1) * d + R
  exact Nat.add_le_add_left h _

theorem tPiece_ge (R d i : Nat) : tMain R d ≤ tPiece R (d + 1) i - 1 := by
  show (R + 1) * d ≤ (R + 1) * d + i + 1 - 1
  show (R + 1) * d ≤ (R + 1) * d + i
  exact Nat.le_add_right _ _

theorem wvals_pwires (vals : List Bool) : ∀ (c base : Nat) (PV : List Bool), PV.length = c →
    (∀ i, i < c → nthB vals (base + i) = nthB PV i) → wvals vals (pwires base c) = PV
  | 0, _, [], _, _ => rfl
  | 0, _, _ :: _, h, _ => nomatch h
  | _ + 1, _, [], h, _ => nomatch h
  | c + 1, base, b :: PV, hl, h => by
    show xb (nthB vals base) false :: wvals vals (pwires (base + 1) c) = b :: PV
    have h0 := h 0 (Nat.succ_pos c)
    rw [Nat.add_zero] at h0
    rw [wvals_pwires vals c (base + 1) PV (Nat.succ.inj hl) (fun i hi => by
      have e := h (i + 1) (Nat.succ_lt_succ hi)
      rw [← Nat.add_assoc, Nat.add_right_comm base i 1] at e
      exact e)]
    show nthB vals base :: PV = b :: PV
    rw [h0]; rfl

theorem wvals_cons (vals : List Bool) (w : Nat × Bool) (ws : List (Nat × Bool)) :
    wvals vals (w :: ws) = wireV vals w :: wvals vals ws := rfl

/-! ## Correctness of the slots. -/

theorem emb_single (S : List Slot) (V : List Bool) (k : Nat) (s : Slot) (b : Bool) (h : Emb S V k [s] [b]) :
    k < S.length ∧ nthS S k = s ∧ nthB V k = b :=
  match h.2 0 (Nat.succ_pos 0) with
  | ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩

theorem slots_single (S : List Slot) (V : List Bool) (k : Nat) (s : Slot) (h : GateOK S V k) : SlotsOK S V k [s] :=
  fun j hj => by
    have j0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    rw [j0]; exact h

section
variable (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (x : Nat → Bool) (S : List Slot) (V : List Bool)
  (hR : ps.length ≤ R) (HV : ∀ i, i < n → i < S.length ∧ (nthS S i).1 = 0 ∧ nthB V i = x i)

set_option linter.unusedSectionVars false in
include hR HV in
mutual
theorem thmF : ∀ (f : AF) (off : Nat), VarsOK n f → ModsOK (CertOK ps fac) f →
    Emb S V off (compF R ps fac f off).1 (compVF fac x f) →
    SlotsOK S V off (compF R ps fac f off).1 ∧
    ∀ vals t, Good S (nthB V) vals t → tMain R (dpA f) ≤ t → wireV vals (compF R ps fac f off).2 = evA x f
  | .var i, _, hv, _, _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun vals t hg _ => by
      match HV i hv with
      | ⟨h1, h2, h3⟩ =>
        show nthB vals i = x i
        rw [hg i h1 (by rw [h2]; exact Nat.zero_le t), h3]⟩
  | .neg f, off, hv, hm, he =>
    match thmF f off hv hm he with
    | ⟨h1, h2⟩ => ⟨h1, fun vals t hg ht => by
        show wireV vals ((compF R ps fac f off).2.1, !(compF R ps fac f off).2.2) = !(evA x f)
        rw [wireV_flip]; exact congrArg (fun b => !b) (h2 vals t hg ht)⟩
  | .andG l, off, hv, hm, he => by
    have hlen := len_compL R ps fac x l off
    match emb_app S V off _ _ _ _ hlen rfl he with
    | ⟨heL, heM⟩ =>
    match thmL l off hv hm heL with
    | ⟨hsL, hwL⟩ =>
    match emb_single S V _ _ _ heM with
    | ⟨hk, hs, hvk⟩ =>
    refine ⟨slots_app S V off _ _ hsL (slots_single S V _ _ (fun vals _ hg => ?_)), fun vals t hg ht => ?_⟩
    · rw [hs] at hg; rw [hs, hvk]
      show andL (wvals vals (compL R ps fac l off).2) = allA x l
      rw [hwL vals _ hg (tMain_sub R (dpL l)), allA_evLs]
    · show nthB vals (off + (compL R ps fac l off).1.length) = allA x l
      rw [hg _ hk (by rw [hs]; exact ht), hvk]; rfl
  | .orG l, off, hv, hm, he => by
    have hlen := len_compL R ps fac x l off
    match emb_app S V off _ _ _ _ hlen rfl he with
    | ⟨heL, heM⟩ =>
    match thmL l off hv hm heL with
    | ⟨hsL, hwL⟩ =>
    match emb_single S V _ _ _ heM with
    | ⟨hk, hs, hvk⟩ =>
    refine ⟨slots_app S V off _ _ hsL (slots_single S V _ _ (fun vals _ hg => ?_)), fun vals t hg ht => ?_⟩
    · rw [hs] at hg; rw [hs, hvk]
      show orL (wvals vals (compL R ps fac l off).2) = anyA x l
      rw [hwL vals _ hg (tMain_sub R (dpL l)), anyA_evLs]
    · show nthB vals (off + (compL R ps fac l off).1.length) = anyA x l
      rw [hg _ hk (by rw [hs]; exact ht), hvk]; rfl
  | .modG m l, off, hv, hm, he => by
    have hc : CertOK ps fac m := hm.1
    have hlen := len_compL R ps fac x l off
    have hlP := len_pieces R ps (dpL l + 1) (compL R ps fac l off).2 (fac m)
    have hlV := len_pieceV (cntT x l) (fac m)
    have hlB : (pieces R ps (dpL l + 1) (compL R ps fac l off).2 (fac m) ++
        [(tMain R (dpL l + 1), (GK.orK, pwires (off + (compL R ps fac l off).1.length) (nPieces (fac m))))]).length =
        (pieceV (cntT x l) (fac m) ++ [evA x (.modG m l)]).length := by rw [lenA, lenA, hlP, hlV]; rfl
    match emb_app S V off _ _ _ _ hlen hlB he with
    | ⟨heL, heB⟩ =>
    match emb_app S V _ _ _ _ _ (hlP.trans hlV.symm) rfl heB with
    | ⟨heP, heM⟩ =>
    match thmL l off hv hm.2 heL with
    | ⟨hsL, hwL⟩ =>
    match emb_single S V _ _ _ heM with
    | ⟨hk, hs, hvk⟩ =>
    have hsP : SlotsOK S V (off + (compL R ps fac l off).1.length)
        (pieces R ps (dpL l + 1) (compL R ps fac l off).2 (fac m)) := fun j hj => by
      have hj' : j < nPieces (fac m) := by rw [← hlP]; exact hj
      match heP.2 j hj with
      | ⟨_, h2, h3⟩ =>
        intro vals _ hg
        rw [h2, nthS_pieces R ps _ _ _ j hj'] at hg
        rw [h2, nthS_pieces R ps _ _ _ j hj', h3, nthB_pieceV _ _ j hj']
        show modB (((nthP (fac m) j).1 + 1) ^ (nthP (fac m) j).2) (cntB (wvals vals (compL R ps fac l off).2)) =
          modB (pp ((nthP (fac m) j).1 + 1) (nthP (fac m) j).2) (cntT x l)
        rw [hwL vals _ hg (tPiece_ge R (dpL l) _), pp_pow, cntT_evLs]
    refine ⟨slots_app S V off _ _ hsL (slots_app S V _ _ _ hsP (slots_single S V _ _ (fun vals _ hg => ?_))),
      fun vals t hg ht => ?_⟩
    · rw [hs] at hg; rw [hs, hvk]
      show orL (wvals vals (pwires (off + (compL R ps fac l off).1.length) (nPieces (fac m)))) = evA x (.modG m l)
      have hm1 : 1 ≤ m := by rw [← hc.2.2.2]; exact prodL_pos _ (qs_pos _)
      rw [wvals_pwires vals _ _ (pieceV (cntT x l) (fac m)) hlV (fun i hi => by
          have hi' : i < (pieces R ps (dpL l + 1) (compL R ps fac l off).2 (fac m)).length := by rw [hlP]; exact hi
          match heP.2 i hi' with
          | ⟨h1, h2, h3⟩ =>
            rw [← h3]
            apply hg _ h1
            rw [h2, nthS_pieces R ps _ _ _ i hi]
            have hmem := subB_nth ps (fac m) i hc.1 hi
            have hidx := (nth_idxOf _ ps hmem).2
            exact tPiece_le R (dpL l) _ (Nat.lt_of_lt_of_le hidx hR)),
        orL_pieceV, ← modB_prodL (qsOf (fac m)) (qs_pos _) hc.2.2.1, hc.2.2.2]
      exact (ev_modG x m l hm1).symm
    · have e : off + (compL R ps fac l off).1.length +
          (pieces R ps (dpL l + 1) (compL R ps fac l off).2 (fac m)).length =
          off + (compL R ps fac l off).1.length + nPieces (fac m) := by rw [hlP]
      rw [e] at hk hs hvk
      show nthB vals (off + (compL R ps fac l off).1.length + nPieces (fac m)) = evA x (.modG m l)
      rw [hg _ hk (by rw [hs]; exact ht), hvk]
theorem thmL : ∀ (l : AFL) (off : Nat), VarsOKL n l → ModsOKL (CertOK ps fac) l →
    Emb S V off (compL R ps fac l off).1 (compVL fac x l) →
    SlotsOK S V off (compL R ps fac l off).1 ∧
    ∀ vals t, Good S (nthB V) vals t → tMain R (dpL l) ≤ t → wvals vals (compL R ps fac l off).2 = evLs x l
  | .nil, _, _, _, _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  | .cons f l, off, hv, hm, he => by
    have hlF := len_compF R ps fac x f off
    have hlL := len_compL R ps fac x l (off + (compF R ps fac f off).1.length)
    match emb_app S V off _ _ _ _ hlF hlL he with
    | ⟨heF, heL⟩ =>
    match thmF f off hv.1 hm.1 heF with
    | ⟨hsF, hwF⟩ =>
    match thmL l _ hv.2 hm.2 heL with
    | ⟨hsL, hwL⟩ =>
    refine ⟨slots_app S V off _ _ hsF hsL, fun vals t hg ht => ?_⟩
    show wireV vals (compF R ps fac f off).2 :: wvals vals (compL R ps fac l _).2 = evA x f :: evLs x l
    rw [hwF vals t hg (Nat.le_trans (tMain_mono R (max_le_l _ _)) ht),
      hwL vals t hg (Nat.le_trans (tMain_mono R (max_le_r _ _)) ht)]
end

end

/-! ## Every compiled slot has time ≥ 1. -/

def AllPos (A : List Slot) : Prop := ∀ j, j < A.length → 1 ≤ (nthS A j).1

theorem pos_app (A B : List Slot) (hA : AllPos A) (hB : AllPos B) : AllPos (A ++ B) := fun j hj => by
  match Nat.lt_or_ge j A.length with
  | Or.inl h => rw [nthS_app_l A B j h]; exact hA j h
  | Or.inr h =>
    match Nat.le.dest h with
    | ⟨i, hi⟩ =>
      have hi' : i < B.length := by rw [lenA, ← hi] at hj; exact Nat.lt_of_add_lt_add_left hj
      rw [← hi, nthS_app_r]; exact hB i hi'

theorem pos_single (s : Slot) (h : 1 ≤ s.1) : AllPos [s] := fun j hj => by
  have j0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  rw [j0]; exact h

theorem pos_pieces (R : Nat) (ps : List Nat) (h : Nat) (ws : List (Nat × Bool)) :
    ∀ ks, AllPos (pieces R ps h ws ks)
  | [] => fun j hj => absurd hj (Nat.not_lt_zero _)
  | _ :: ks => fun j hj => by
    match j with
    | 0 => exact Nat.succ_le_succ (Nat.zero_le _)
    | j + 1 => exact pos_pieces R ps h ws ks j (Nat.lt_of_succ_lt_succ hj)

section
variable (R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat))

mutual
theorem posF : ∀ (f : AF) (off : Nat), AllPos (compF R ps fac f off).1
  | .var _, _ => fun _ hj => absurd hj (Nat.not_lt_zero _)
  | .neg f, off => posF f off
  | .andG l, off => pos_app _ _ (posL l off) (pos_single _ (tMain_pos R _))
  | .orG l, off => pos_app _ _ (posL l off) (pos_single _ (tMain_pos R _))
  | .modG _ l, off => pos_app _ _ (posL l off) (pos_app _ _ (pos_pieces R ps _ _ _) (pos_single _ (tMain_pos R _)))
theorem posL : ∀ (l : AFL) (off : Nat), AllPos (compL R ps fac l off).1
  | .nil, _ => fun _ hj => absurd hj (Nat.not_lt_zero _)
  | .cons f l, off => pos_app _ _ (posF f off) (posL l _)
end

end

/-! ## The whole circuit. -/

theorem len_varSlots : ∀ n, (varSlots n).length = n
  | 0 => rfl
  | n + 1 => by show (varSlots n ++ _).length = n + 1; rw [lenA, len_varSlots n]; rfl

theorem time_varSlots : ∀ (n i : Nat), i < n → (nthS (varSlots n) i).1 = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    show (nthS (varSlots n ++ _) i).1 = 0
    match Nat.lt_or_ge i n with
    | Or.inl h1 => rw [nthS_app_l _ _ i (by rw [len_varSlots]; exact h1)]; exact time_varSlots n i h1
    | Or.inr h1 =>
      have e : i = (varSlots n).length + 0 := by rw [len_varSlots]; exact Nat.le_antisymm (Nat.le_of_lt_succ h) h1
      rw [e, nthS_app_r]; rfl

theorem len_varsFrom (x : Nat → Bool) : ∀ (i k : Nat), (varsFrom x i k).length = k
  | _, 0 => rfl
  | i, k + 1 => by show (varsFrom x (i + 1) k).length + 1 = k + 1; rw [len_varsFrom x (i + 1) k]

/-- slots of the whole circuit: the variables, then the compiled formula. -/
def toSlots (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) : List Slot :=
  varSlots n ++ (compF R ps fac f n).1

/-- **toLC**: (r+1)·dpA f layers of timed slots and the output wire. -/
def toLC (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) : LCo :=
  (layersUpTo (toSlots n R ps fac f) (tMain R (dpA f)), (compF R ps fac f n).2)

/-- **layer_form, value part:** the layered circuit computes the formula. -/
theorem layer_value (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (x : Nat → Bool)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hm : ModsOK (CertOK ps fac) f) :
    evLC n (toLC n R ps fac f) x = evA x f := by
  have hlS : (varSlots n).length = n := len_varSlots n
  have hlV : (varL n x).length = n := len_varsFrom x 0 n
  have HV : ∀ i, i < n → i < (toSlots n R ps fac f).length ∧ (nthS (toSlots n R ps fac f) i).1 = 0 ∧
      nthB (varL n x ++ compVF fac x f) i = x i := fun i hi => by
    refine ⟨?_, ?_, ?_⟩
    · show i < (varSlots n ++ _).length
      rw [lenA, hlS]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
    · show (nthS (varSlots n ++ _) i).1 = 0
      rw [nthS_app_l _ _ i (by rw [hlS]; exact hi)]; exact time_varSlots n i hi
    · rw [nthB_app_l _ _ i (by rw [hlV]; exact hi)]; exact nthB_varL n x i hi
  have hE : Emb (toSlots n R ps fac f) (varL n x ++ compVF fac x f) n (compF R ps fac f n).1 (compVF fac x f) :=
    ⟨len_compF R ps fac x f n, fun j hj => by
      refine ⟨?_, ?_, ?_⟩
      · show n + j < (varSlots n ++ _).length
        rw [lenA, hlS]; exact Nat.add_lt_add_left hj n
      · show nthS (varSlots n ++ _) (n + j) = _
        have e := nthS_app_r (varSlots n) (compF R ps fac f n).1 j
        rw [hlS] at e; exact e
      · have e := nthB_app_r (varL n x) (compVF fac x f) j
        rw [hlV] at e; exact e⟩
  match thmF n R ps fac x _ _ hR HV f n hv hm hE with
  | ⟨hs, hw⟩ =>
  have hvar : ∀ j, j < (toSlots n R ps fac f).length → (nthS (toSlots n R ps fac f) j).1 = 0 →
      j < n ∧ nthB (varL n x ++ compVF fac x f) j = x j := fun j hj h0 => by
    match Nat.lt_or_ge j n with
    | Or.inl h => exact ⟨h, (HV j h).2.2⟩
    | Or.inr h =>
      match Nat.le.dest h with
      | ⟨i, hi⟩ =>
        have hi' : i < (compF R ps fac f n).1.length := by
          have hj' : n + i < n + (compF R ps fac f n).1.length := by
            rw [hi]; have := hj; unfold toSlots at this; rw [lenA, hlS] at this; exact this
          exact Nat.lt_of_add_lt_add_left hj'
        have hp := posF R ps fac f n i hi'
        rw [← (hE.2 i hi').2.1, hi, h0] at hp
        exact absurd hp (Nat.not_succ_le_zero 0)
  have hgate : ∀ k vals, k < (toSlots n R ps fac f).length → 1 ≤ (nthS (toSlots n R ps fac f) k).1 →
      Good (toSlots n R ps fac f) (nthB (varL n x ++ compVF fac x f)) vals ((nthS (toSlots n R ps fac f) k).1 - 1) →
      evG vals (nthS (toSlots n R ps fac f) k).2 = nthB (varL n x ++ compVF fac x f) k := fun k vals hk h1 hg => by
    match Nat.lt_or_ge k n with
    | Or.inl h => rw [(HV k h).2.1] at h1; exact absurd h1 (Nat.not_succ_le_zero 0)
    | Or.inr h =>
      match Nat.le.dest h with
      | ⟨i, hi⟩ =>
        have hi' : i < (compF R ps fac f n).1.length := by
          have hj' : n + i < n + (compF R ps fac f n).1.length := by
            rw [hi]; have := hk; unfold toSlots at this; rw [lenA, hlS] at this; exact this
          exact Nat.lt_of_add_lt_add_left hj'
        have := hs i hi' vals
        rw [hi] at this
        exact this h1 hg
  have hG := timed_good n x (toSlots n R ps fac f) (nthB (varL n x ++ compVF fac x f)) hvar hgate (tMain R (dpA f))
  exact hw _ _ hG (Nat.le_refl _)

/-- **layer_form, layer count:** exactly (r+1)·dpA f layers. -/
theorem layer_count (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) :
    (toLC n R ps fac f).1.length = (R + 1) * dpA f :=
  len_layersUpTo _ _

/-- **Every layer has one gate per slot** (n variables plus the compiled slots). -/
theorem layer_width (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (l : Nat) :
    (layerOf (toSlots n R ps fac f) l).length = n + (compF R ps fac f n).1.length := by
  rw [len_layerOf]; show (varSlots n ++ _).length = _; rw [lenA, len_varSlots]

end LibAccToLC

#print axioms LibAccToLC.layer_count
#print axioms LibAccToLC.layer_width
#print axioms LibAccToLC.lenA
#print axioms LibAccToLC.max_le_l
#print axioms LibAccToLC.max_le_r
#print axioms LibAccToLC.pp_pow
#print axioms LibAccToLC.cntT_evLs
#print axioms LibAccToLC.len_compF
#print axioms LibAccToLC.emb_app
#print axioms LibAccToLC.slots_app
#print axioms LibAccToLC.tMain_sub
#print axioms LibAccToLC.wvals_pwires
#print axioms LibAccToLC.thmF
#print axioms LibAccToLC.posF
#print axioms LibAccToLC.layer_value

#print axioms LibAccToLC.nthS_app_l
#print axioms LibAccToLC.nthS_app_r
#print axioms LibAccToLC.nthB_app_l
#print axioms LibAccToLC.nthB_app_r
#print axioms LibAccToLC.pp_pos
#print axioms LibAccToLC.qs_pos
#print axioms LibAccToLC.allA_evLs
#print axioms LibAccToLC.anyA_evLs
#print axioms LibAccToLC.orL_pieceV
#print axioms LibAccToLC.len_pieceV
#print axioms LibAccToLC.len_pieces
#print axioms LibAccToLC.len_compL
#print axioms LibAccToLC.lt_one_of_lt
#print axioms LibAccToLC.tMain_mono
#print axioms LibAccToLC.tMain_pos
#print axioms LibAccToLC.nthS_pieces
#print axioms LibAccToLC.nthB_pieceV
#print axioms LibAccToLC.subB_nth
#print axioms LibAccToLC.tPiece_le
#print axioms LibAccToLC.tPiece_ge
#print axioms LibAccToLC.wvals_cons
#print axioms LibAccToLC.emb_single
#print axioms LibAccToLC.slots_single
#print axioms LibAccToLC.thmL
#print axioms LibAccToLC.pos_app
#print axioms LibAccToLC.pos_single
#print axioms LibAccToLC.pos_pieces
#print axioms LibAccToLC.posL
#print axioms LibAccToLC.len_varSlots
#print axioms LibAccToLC.time_varSlots
#print axioms LibAccToLC.len_varsFrom
