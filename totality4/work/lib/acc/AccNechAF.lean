/-
  lib/acc/AccNechAF.lean — T46 shared library, P vs NP cell 5' (combination C1 of work/PNP_MAG.md 15:45): the
  Nechiporuk subfunction description for ACC0 formulas (AF) that is bounded by the BLOCK leaves. Fix a block (inB)
  and an outside assignment z; mix y z reads block variables from y. Block-free children are summarised by one number
  (AND/OR: one bit, MOD: the count of true block-free children); a gate with exactly one block-dependent child is
  folded into a pair of Booleans (its value when the child's core is true / false).
    dA, nD, fAll, fAny, fCnt, dAll, dAny, dCnt, tCnt, stI, mvB    dependence, splits, counts
    ev_free, sp_all, sp_any, sp_cnt, cnt_st                       block-free parts read only z
    D, DL1, DLc, cV, cL1                                          description and core value
    evD    dA g ⇒ value at mix y z = app (D z g).1 (cV z y g)
    cD     dA g ⇒ equal description lists ⇒ equal core values
    nech_af   D z1 g = D z2 g ⇒ ∀ y, equal values: the subfunction on the block is a function of D z g
    lenB      dA g ⇒ |(D z g).2| + 3 ≤ 3 · (block leaves of g): the description is linear in the block leaves
  (entries: AND/OR bits, MOD counts ≤ fan-in, pair codes; so #subfunctions ≤ 4·(fan-in + 4)^{3·block leaves})
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagReadsAll

namespace LibAccNechAF
open Found.Pnp815

variable (inB : Nat → Bool)

def mix (y z : Nat → Bool) : Nat → Bool := fun i => cond (inB i) (y i) (z i)

mutual
def dA : AF → Bool
  | .var i => inB i
  | .neg f => dA f
  | .andG l => dL l
  | .orG l => dL l
  | .modG _ l => dL l
def dL : AFL → Bool
  | .nil => false
  | .cons f l => dA f || dL l
end

def nD : AFL → Nat
  | .nil => 0
  | .cons f l => nD l + cond (dA inB f) 1 0

def fAll (z : Nat → Bool) : AFL → Bool
  | .nil => true
  | .cons f l => cond (dA inB f) (fAll z l) (evA z f && fAll z l)
def fAny (z : Nat → Bool) : AFL → Bool
  | .nil => false
  | .cons f l => cond (dA inB f) (fAny z l) (evA z f || fAny z l)
def fCnt (z : Nat → Bool) : AFL → Nat
  | .nil => 0
  | .cons f l => cond (dA inB f) (fCnt z l) (fCnt z l + cond (evA z f) 1 0)
def dAll (x : Nat → Bool) : AFL → Bool
  | .nil => true
  | .cons f l => cond (dA inB f) (evA x f && dAll x l) (dAll x l)
def dAny (x : Nat → Bool) : AFL → Bool
  | .nil => false
  | .cons f l => cond (dA inB f) (evA x f || dAny x l) (dAny x l)
def dCnt (x : Nat → Bool) : AFL → Nat
  | .nil => 0
  | .cons f l => cond (dA inB f) (dCnt x l + cond (evA x f) 1 0) (dCnt x l)

def tCnt (x : Nat → Bool) : AFL → Nat
  | .nil => 0
  | .cons f l => tCnt x l + cond (evA x f) 1 0

def stI (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => wrapM m (stI m k + 1)

def mvB (m k : Nat) : Bool := match stI m k with
  | 0 => false
  | _ + 1 => true

theorem cnt_st (x : Nat → Bool) (m : Nat) : ∀ l : AFL, cntM x m l = stI m (tCnt x l)
  | .nil => rfl
  | .cons f l => by
    show (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l) =
      stI m (tCnt x l + cond (evA x f) 1 0)
    cases evA x f with
    | true => show wrapM m (cntM x m l + 1) = wrapM m (stI m (tCnt x l) + 1); rw [cnt_st x m l]
    | false => exact cnt_st x m l

theorem ev_modG (x : Nat → Bool) (m : Nat) (l : AFL) : evA x (.modG m l) = mvB m (tCnt x l) := by
  show (match cntM x m l with | 0 => false | _ + 1 => true) = mvB m (tCnt x l)
  rw [cnt_st]; rfl

theorem or_false_l (a b : Bool) (h : (a || b) = false) : a = false ∧ b = false := by
  cases a with
  | true => exact nomatch h
  | false => exact ⟨rfl, h⟩

mutual
theorem ev_free (y z : Nat → Bool) : ∀ f : AF, dA inB f = false → evA (mix inB y z) f = evA z f
  | .var i, h => by show cond (inB i) (y i) (z i) = z i; rw [show inB i = false from h]; rfl
  | .neg f, h => by show (!evA (mix inB y z) f) = !evA z f; rw [ev_free y z f h]
  | .andG l, h => (evL_free y z l h).1
  | .orG l, h => (evL_free y z l h).2.1
  | .modG m l, h => by
    show (match cntM (mix inB y z) m l with | 0 => false | _ + 1 => true) = (match cntM z m l with | 0 => false | _ + 1 => true)
    rw [(evL_free y z l h).2.2 m]
theorem evL_free (y z : Nat → Bool) : ∀ l : AFL, dL inB l = false →
    allA (mix inB y z) l = allA z l ∧ anyA (mix inB y z) l = anyA z l ∧ ∀ m, cntM (mix inB y z) m l = cntM z m l
  | .nil, _ => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l, h => by
    have hh := or_false_l _ _ h
    have ih := evL_free y z l hh.2
    have hf := ev_free y z f hh.1
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evA (mix inB y z) f && allA (mix inB y z) l) = (evA z f && allA z l); rw [hf, ih.1]
    · show (evA (mix inB y z) f || anyA (mix inB y z) l) = (evA z f || anyA z l); rw [hf, ih.2.1]
    · show (match evA (mix inB y z) f with | true => wrapM m (cntM (mix inB y z) m l + 1) | false => cntM (mix inB y z) m l) =
        (match evA z f with | true => wrapM m (cntM z m l + 1) | false => cntM z m l)
      rw [hf, ih.2.2 m]
end

theorem sp_all (y z : Nat → Bool) : ∀ l : AFL, allA (mix inB y z) l = (fAll inB z l && dAll inB (mix inB y z) l)
  | .nil => rfl
  | .cons f l => by
    show (evA (mix inB y z) f && allA (mix inB y z) l) =
      (cond (dA inB f) (fAll inB z l) (evA z f && fAll inB z l) &&
        cond (dA inB f) (evA (mix inB y z) f && dAll inB (mix inB y z) l) (dAll inB (mix inB y z) l))
    rw [sp_all y z l]
    cases hd : dA inB f with
    | true =>
      show (evA (mix inB y z) f && (fAll inB z l && dAll inB (mix inB y z) l)) =
        (fAll inB z l && (evA (mix inB y z) f && dAll inB (mix inB y z) l))
      cases evA (mix inB y z) f <;> cases fAll inB z l <;> rfl
    | false =>
      show (evA (mix inB y z) f && (fAll inB z l && dAll inB (mix inB y z) l)) =
        ((evA z f && fAll inB z l) && dAll inB (mix inB y z) l)
      rw [ev_free inB y z f hd]
      cases evA z f <;> rfl

theorem sp_any (y z : Nat → Bool) : ∀ l : AFL, anyA (mix inB y z) l = (fAny inB z l || dAny inB (mix inB y z) l)
  | .nil => rfl
  | .cons f l => by
    show (evA (mix inB y z) f || anyA (mix inB y z) l) =
      (cond (dA inB f) (fAny inB z l) (evA z f || fAny inB z l) ||
        cond (dA inB f) (evA (mix inB y z) f || dAny inB (mix inB y z) l) (dAny inB (mix inB y z) l))
    rw [sp_any y z l]
    cases hd : dA inB f with
    | true =>
      show (evA (mix inB y z) f || (fAny inB z l || dAny inB (mix inB y z) l)) =
        (fAny inB z l || (evA (mix inB y z) f || dAny inB (mix inB y z) l))
      cases evA (mix inB y z) f <;> cases fAny inB z l <;> rfl
    | false =>
      show (evA (mix inB y z) f || (fAny inB z l || dAny inB (mix inB y z) l)) =
        ((evA z f || fAny inB z l) || dAny inB (mix inB y z) l)
      rw [ev_free inB y z f hd]
      cases evA z f <;> rfl

theorem sp_cnt (y z : Nat → Bool) : ∀ l : AFL, tCnt (mix inB y z) l = fCnt inB z l + dCnt inB (mix inB y z) l
  | .nil => rfl
  | .cons f l => by
    show tCnt (mix inB y z) l + cond (evA (mix inB y z) f) 1 0 =
      cond (dA inB f) (fCnt inB z l) (fCnt inB z l + cond (evA z f) 1 0) +
        cond (dA inB f) (dCnt inB (mix inB y z) l + cond (evA (mix inB y z) f) 1 0) (dCnt inB (mix inB y z) l)
    rw [sp_cnt y z l]
    cases hd : dA inB f with
    | true =>
      show fCnt inB z l + dCnt inB (mix inB y z) l + cond (evA (mix inB y z) f) 1 0 =
        fCnt inB z l + (dCnt inB (mix inB y z) l + cond (evA (mix inB y z) f) 1 0)
      generalize fCnt inB z l = a; generalize dCnt inB (mix inB y z) l = b; generalize cond (evA (mix inB y z) f) 1 0 = c
      lib_nat
    | false =>
      show fCnt inB z l + dCnt inB (mix inB y z) l + cond (evA (mix inB y z) f) 1 0 =
        fCnt inB z l + cond (evA z f) 1 0 + dCnt inB (mix inB y z) l
      rw [ev_free inB y z f hd]
      generalize fCnt inB z l = a; generalize dCnt inB (mix inB y z) l = b; generalize cond (evA z f) 1 0 = c
      lib_nat

def app (c : Bool × Bool) (w : Bool) : Bool := cond w c.1 c.2
def enc (c : Bool × Bool) : Nat := cond c.1 2 0 + cond c.2 1 0

mutual
def D (z : Nat → Bool) : AF → (Bool × Bool) × List Nat
  | .var _ => ((true, false), [])
  | .neg f => ((!(D z f).1.1, !(D z f).1.2), (D z f).2)
  | .andG l => cond (Nat.beq (nD inB l) 1)
      (((fAll inB z l && (DL1 z l).1.1), (fAll inB z l && (DL1 z l).1.2)), (DL1 z l).2)
      ((true, false), cond (fAll inB z l) 1 0 :: DLc z l)
  | .orG l => cond (Nat.beq (nD inB l) 1)
      (((fAny inB z l || (DL1 z l).1.1), (fAny inB z l || (DL1 z l).1.2)), (DL1 z l).2)
      ((true, false), cond (fAny inB z l) 1 0 :: DLc z l)
  | .modG m l => cond (Nat.beq (nD inB l) 1)
      ((mvB m (fCnt inB z l + cond (DL1 z l).1.1 1 0), mvB m (fCnt inB z l + cond (DL1 z l).1.2 1 0)), (DL1 z l).2)
      ((true, false), fCnt inB z l :: DLc z l)
def DL1 (z : Nat → Bool) : AFL → (Bool × Bool) × List Nat
  | .nil => ((true, false), [])
  | .cons f l => cond (dA inB f) (D z f) (DL1 z l)
def DLc (z : Nat → Bool) : AFL → List Nat
  | .nil => []
  | .cons f l => cond (dA inB f) (enc (D z f).1 :: ((D z f).2 ++ DLc z l)) (DLc z l)
end

mutual
def cV (z y : Nat → Bool) : AF → Bool
  | .var i => mix inB y z i
  | .neg f => cV z y f
  | .andG l => cond (Nat.beq (nD inB l) 1) (cL1 z y l) (allA (mix inB y z) l)
  | .orG l => cond (Nat.beq (nD inB l) 1) (cL1 z y l) (anyA (mix inB y z) l)
  | .modG m l => cond (Nat.beq (nD inB l) 1) (cL1 z y l) (mvB m (tCnt (mix inB y z) l))
def cL1 (z y : Nat → Bool) : AFL → Bool
  | .nil => false
  | .cons f l => cond (dA inB f) (cV z y f) (cL1 z y l)
end

theorem d_zero (x : Nat → Bool) : ∀ l : AFL, nD inB l = 0 →
    dAll inB x l = true ∧ dAny inB x l = false ∧ dCnt inB x l = 0
  | .nil, _ => ⟨rfl, rfl, rfl⟩
  | .cons f l, h => by
    cases hd : dA inB f with
    | true =>
      have h' : nD inB l + cond (dA inB f) 1 0 = 0 := h
      rw [hd] at h'; exact Nat.noConfusion h'
    | false =>
      have h' : nD inB l = 0 := by have := h; rw [show nD inB (.cons f l) = nD inB l + cond (dA inB f) 1 0 from rfl, hd] at this; exact this
      have ih := d_zero x l h'
      exact ⟨by show cond (dA inB f) _ _ = _; rw [hd]; exact ih.1,
             by show cond (dA inB f) _ _ = _; rw [hd]; exact ih.2.1,
             by show cond (dA inB f) _ _ = _; rw [hd]; exact ih.2.2⟩

theorem nd_split (f : AF) (l : AFL) (h : nD inB (.cons f l) = 1) :
    (dA inB f = true ∧ nD inB l = 0) ∨ (dA inB f = false ∧ nD inB l = 1) := by
  have h0 : nD inB l + cond (dA inB f) 1 0 = 1 := h
  cases hd : dA inB f with
  | true => rw [hd] at h0; exact Or.inl ⟨rfl, Nat.succ.inj h0⟩
  | false => rw [hd] at h0; exact Or.inr ⟨rfl, h0⟩

mutual
theorem evD (z y : Nat → Bool) : ∀ g : AF, dA inB g = true → evA (mix inB y z) g = app (D inB z g).1 (cV inB z y g)
  | .var i, h => by
    show cond (inB i) (y i) (z i) = cond (cond (inB i) (y i) (z i)) true false
    cases cond (inB i) (y i) (z i) <;> rfl
  | .neg f, h => by
    show (!evA (mix inB y z) f) = cond (cV inB z y f) (!(D inB z f).1.1) (!(D inB z f).1.2)
    rw [evD z y f h]
    show (!cond (cV inB z y f) (D inB z f).1.1 (D inB z f).1.2) = _
    cases cV inB z y f <;> rfl
  | .andG l, h => by
    show allA (mix inB y z) l = app (cond (Nat.beq (nD inB l) 1)
      (((fAll inB z l && (DL1 inB z l).1.1), (fAll inB z l && (DL1 inB z l).1.2)), (DL1 inB z l).2)
      ((true, false), cond (fAll inB z l) 1 0 :: DLc inB z l)).1
      (cond (Nat.beq (nD inB l) 1) (cL1 inB z y l) (allA (mix inB y z) l))
    cases hb : Nat.beq (nD inB l) 1 with
    | false => show allA (mix inB y z) l = cond (allA (mix inB y z) l) true false; cases allA (mix inB y z) l <;> rfl
    | true =>
      have hd := (evDL z y l (Nat.eq_of_beq_eq_true hb)).1
      rw [sp_all inB y z l, hd]
      show (fAll inB z l && cond (cL1 inB z y l) (DL1 inB z l).1.1 (DL1 inB z l).1.2) =
        cond (cL1 inB z y l) (fAll inB z l && (DL1 inB z l).1.1) (fAll inB z l && (DL1 inB z l).1.2)
      cases cL1 inB z y l <;> rfl
  | .orG l, h => by
    show anyA (mix inB y z) l = app (cond (Nat.beq (nD inB l) 1)
      (((fAny inB z l || (DL1 inB z l).1.1), (fAny inB z l || (DL1 inB z l).1.2)), (DL1 inB z l).2)
      ((true, false), cond (fAny inB z l) 1 0 :: DLc inB z l)).1
      (cond (Nat.beq (nD inB l) 1) (cL1 inB z y l) (anyA (mix inB y z) l))
    cases hb : Nat.beq (nD inB l) 1 with
    | false => show anyA (mix inB y z) l = cond (anyA (mix inB y z) l) true false; cases anyA (mix inB y z) l <;> rfl
    | true =>
      have hd := (evDL z y l (Nat.eq_of_beq_eq_true hb)).2.1
      rw [sp_any inB y z l, hd]
      show (fAny inB z l || cond (cL1 inB z y l) (DL1 inB z l).1.1 (DL1 inB z l).1.2) =
        cond (cL1 inB z y l) (fAny inB z l || (DL1 inB z l).1.1) (fAny inB z l || (DL1 inB z l).1.2)
      cases cL1 inB z y l <;> rfl
  | .modG m l, h => by
    rw [ev_modG]
    show mvB m (tCnt (mix inB y z) l) = app (cond (Nat.beq (nD inB l) 1)
      ((mvB m (fCnt inB z l + cond (DL1 inB z l).1.1 1 0), mvB m (fCnt inB z l + cond (DL1 inB z l).1.2 1 0)), (DL1 inB z l).2)
      ((true, false), fCnt inB z l :: DLc inB z l)).1
      (cond (Nat.beq (nD inB l) 1) (cL1 inB z y l) (mvB m (tCnt (mix inB y z) l)))
    cases hb : Nat.beq (nD inB l) 1 with
    | false => show mvB m (tCnt (mix inB y z) l) = cond (mvB m (tCnt (mix inB y z) l)) true false
               cases mvB m (tCnt (mix inB y z) l) <;> rfl
    | true =>
      have hd := (evDL z y l (Nat.eq_of_beq_eq_true hb)).2.2
      rw [sp_cnt inB y z l, hd]
      show mvB m (fCnt inB z l + cond (cond (cL1 inB z y l) (DL1 inB z l).1.1 (DL1 inB z l).1.2) 1 0) =
        cond (cL1 inB z y l) (mvB m (fCnt inB z l + cond (DL1 inB z l).1.1 1 0)) (mvB m (fCnt inB z l + cond (DL1 inB z l).1.2 1 0))
      cases cL1 inB z y l <;> rfl
theorem evDL (z y : Nat → Bool) : ∀ l : AFL, nD inB l = 1 →
    dAll inB (mix inB y z) l = app (DL1 inB z l).1 (cL1 inB z y l) ∧
    dAny inB (mix inB y z) l = app (DL1 inB z l).1 (cL1 inB z y l) ∧
    dCnt inB (mix inB y z) l = cond (app (DL1 inB z l).1 (cL1 inB z y l)) 1 0
  | .nil, h => Nat.noConfusion h
  | .cons f l, h => by
    match nd_split inB f l h with
    | .inl ⟨hd, h0⟩ =>
      have hz := d_zero inB (mix inB y z) l h0
      have he := evD z y f hd
      refine ⟨?_, ?_, ?_⟩
      · show cond (dA inB f) (evA (mix inB y z) f && dAll inB (mix inB y z) l) (dAll inB (mix inB y z) l) =
          app (cond (dA inB f) (D inB z f) (DL1 inB z l)).1 (cond (dA inB f) (cV inB z y f) (cL1 inB z y l))
        rw [hd, hz.1, he]; show (app (D inB z f).1 (cV inB z y f) && true) = app (D inB z f).1 (cV inB z y f); cases app (D inB z f).1 (cV inB z y f) <;> rfl
      · show cond (dA inB f) (evA (mix inB y z) f || dAny inB (mix inB y z) l) (dAny inB (mix inB y z) l) =
          app (cond (dA inB f) (D inB z f) (DL1 inB z l)).1 (cond (dA inB f) (cV inB z y f) (cL1 inB z y l))
        rw [hd, hz.2.1, he]; show (app (D inB z f).1 (cV inB z y f) || false) = app (D inB z f).1 (cV inB z y f); cases app (D inB z f).1 (cV inB z y f) <;> rfl
      · show cond (dA inB f) (dCnt inB (mix inB y z) l + cond (evA (mix inB y z) f) 1 0) (dCnt inB (mix inB y z) l) =
          cond (app (cond (dA inB f) (D inB z f) (DL1 inB z l)).1 (cond (dA inB f) (cV inB z y f) (cL1 inB z y l))) 1 0
        rw [hd, hz.2.2, he]; exact Nat.zero_add _
    | .inr ⟨hd, h1⟩ =>
      have ih := evDL z y l h1
      refine ⟨?_, ?_, ?_⟩
      · show cond (dA inB f) _ (dAll inB (mix inB y z) l) =
          app (cond (dA inB f) (D inB z f) (DL1 inB z l)).1 (cond (dA inB f) (cV inB z y f) (cL1 inB z y l))
        rw [hd]; exact ih.1
      · show cond (dA inB f) _ (dAny inB (mix inB y z) l) =
          app (cond (dA inB f) (D inB z f) (DL1 inB z l)).1 (cond (dA inB f) (cV inB z y f) (cL1 inB z y l))
        rw [hd]; exact ih.2.1
      · show cond (dA inB f) _ (dCnt inB (mix inB y z) l) =
          cond (app (cond (dA inB f) (D inB z f) (DL1 inB z l)).1 (cond (dA inB f) (cV inB z y f) (cL1 inB z y l))) 1 0
        rw [hd]; exact ih.2.2
end

theorem len_app : ∀ (a b : List Nat), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | x :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app a b]
    generalize a.length = p; generalize b.length = q; lib_nat

theorem app_split : ∀ (a1 a2 b1 b2 : List Nat), a1.length = a2.length → a1 ++ b1 = a2 ++ b2 → a1 = a2 ∧ b1 = b2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _ => Nat.noConfusion hl
  | _ :: _, [], _, _, hl, _ => Nat.noConfusion hl
  | x :: a1, y :: a2, b1, b2, hl, h => by
    have hc := List.cons.inj h
    have ih := app_split a1 a2 b1 b2 (Nat.succ.inj hl) hc.2
    rw [hc.1, ih.1]; exact ⟨rfl, ih.2⟩

theorem enc_inj (c1 c2 : Bool × Bool) (h : enc c1 = enc c2) : c1 = c2 := by
  cases c1 with
  | mk a b => cases c2 with
    | mk a' b' =>
      cases a <;> cases b <;> cases a' <;> cases b' <;> first | rfl | exact absurd h (by decide)

theorem cond10_inj (a b : Bool) (h : cond a 1 0 = cond b 1 0) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

mutual
theorem lenD (z1 z2 : Nat → Bool) : ∀ g : AF, (D inB z1 g).2.length = (D inB z2 g).2.length
  | .var _ => rfl
  | .neg f => lenD z1 z2 f
  | .andG l => by
    show (cond (Nat.beq (nD inB l) 1) (((fAll inB z1 l && (DL1 inB z1 l).1.1), (fAll inB z1 l && (DL1 inB z1 l).1.2)), (DL1 inB z1 l).2)
      ((true, false), cond (fAll inB z1 l) 1 0 :: DLc inB z1 l)).2.length =
      (cond (Nat.beq (nD inB l) 1) (((fAll inB z2 l && (DL1 inB z2 l).1.1), (fAll inB z2 l && (DL1 inB z2 l).1.2)), (DL1 inB z2 l).2)
      ((true, false), cond (fAll inB z2 l) 1 0 :: DLc inB z2 l)).2.length
    cases Nat.beq (nD inB l) 1 with
    | true => exact (lenDL z1 z2 l).1
    | false => show (DLc inB z1 l).length + 1 = (DLc inB z2 l).length + 1; rw [(lenDL z1 z2 l).2]
  | .orG l => by
    show (cond (Nat.beq (nD inB l) 1) (((fAny inB z1 l || (DL1 inB z1 l).1.1), (fAny inB z1 l || (DL1 inB z1 l).1.2)), (DL1 inB z1 l).2)
      ((true, false), cond (fAny inB z1 l) 1 0 :: DLc inB z1 l)).2.length =
      (cond (Nat.beq (nD inB l) 1) (((fAny inB z2 l || (DL1 inB z2 l).1.1), (fAny inB z2 l || (DL1 inB z2 l).1.2)), (DL1 inB z2 l).2)
      ((true, false), cond (fAny inB z2 l) 1 0 :: DLc inB z2 l)).2.length
    cases Nat.beq (nD inB l) 1 with
    | true => exact (lenDL z1 z2 l).1
    | false => show (DLc inB z1 l).length + 1 = (DLc inB z2 l).length + 1; rw [(lenDL z1 z2 l).2]
  | .modG m l => by
    show (cond (Nat.beq (nD inB l) 1)
      ((mvB m (fCnt inB z1 l + cond (DL1 inB z1 l).1.1 1 0), mvB m (fCnt inB z1 l + cond (DL1 inB z1 l).1.2 1 0)), (DL1 inB z1 l).2)
      ((true, false), fCnt inB z1 l :: DLc inB z1 l)).2.length =
      (cond (Nat.beq (nD inB l) 1)
      ((mvB m (fCnt inB z2 l + cond (DL1 inB z2 l).1.1 1 0), mvB m (fCnt inB z2 l + cond (DL1 inB z2 l).1.2 1 0)), (DL1 inB z2 l).2)
      ((true, false), fCnt inB z2 l :: DLc inB z2 l)).2.length
    cases Nat.beq (nD inB l) 1 with
    | true => exact (lenDL z1 z2 l).1
    | false => show (DLc inB z1 l).length + 1 = (DLc inB z2 l).length + 1; rw [(lenDL z1 z2 l).2]
theorem lenDL (z1 z2 : Nat → Bool) : ∀ l : AFL,
    (DL1 inB z1 l).2.length = (DL1 inB z2 l).2.length ∧ (DLc inB z1 l).length = (DLc inB z2 l).length
  | .nil => ⟨rfl, rfl⟩
  | .cons f l => by
    have ih := lenDL z1 z2 l
    have hf := lenD z1 z2 f
    show (cond (dA inB f) (D inB z1 f) (DL1 inB z1 l)).2.length = (cond (dA inB f) (D inB z2 f) (DL1 inB z2 l)).2.length ∧
      (cond (dA inB f) (enc (D inB z1 f).1 :: ((D inB z1 f).2 ++ DLc inB z1 l)) (DLc inB z1 l)).length =
      (cond (dA inB f) (enc (D inB z2 f).1 :: ((D inB z2 f).2 ++ DLc inB z2 l)) (DLc inB z2 l)).length
    cases dA inB f with
    | true =>
      refine ⟨hf, ?_⟩
      show ((D inB z1 f).2 ++ DLc inB z1 l).length + 1 = ((D inB z2 f).2 ++ DLc inB z2 l).length + 1
      rw [len_app, len_app, hf, ih.2]
    | false => exact ih
end

mutual
theorem cD (y z1 z2 : Nat → Bool) : ∀ g : AF, dA inB g = true → (D inB z1 g).2 = (D inB z2 g).2 →
    cV inB z1 y g = cV inB z2 y g
  | .var i, h, _ => by
    show cond (inB i) (y i) (z1 i) = cond (inB i) (y i) (z2 i)
    rw [show inB i = true from h]; rfl
  | .neg f, h, he => cD y z1 z2 f h he
  | .andG l, _, he => by
    revert he
    show (cond (Nat.beq (nD inB l) 1) (((fAll inB z1 l && (DL1 inB z1 l).1.1), (fAll inB z1 l && (DL1 inB z1 l).1.2)), (DL1 inB z1 l).2)
      ((true, false), cond (fAll inB z1 l) 1 0 :: DLc inB z1 l)).2 =
      (cond (Nat.beq (nD inB l) 1) (((fAll inB z2 l && (DL1 inB z2 l).1.1), (fAll inB z2 l && (DL1 inB z2 l).1.2)), (DL1 inB z2 l).2)
      ((true, false), cond (fAll inB z2 l) 1 0 :: DLc inB z2 l)).2 →
      cond (Nat.beq (nD inB l) 1) (cL1 inB z1 y l) (allA (mix inB y z1) l) =
      cond (Nat.beq (nD inB l) 1) (cL1 inB z2 y l) (allA (mix inB y z2) l)
    cases hb : Nat.beq (nD inB l) 1 with
    | true => intro he; exact (cDL y z1 z2 l).1 (Nat.eq_of_beq_eq_true hb) he
    | false =>
      intro he
      have hc := List.cons.inj (he : cond (fAll inB z1 l) 1 0 :: DLc inB z1 l = cond (fAll inB z2 l) 1 0 :: DLc inB z2 l)
      have hd := ((cDL y z1 z2 l).2 hc.2).1
      show allA (mix inB y z1) l = allA (mix inB y z2) l
      rw [sp_all inB y z1 l, sp_all inB y z2 l, cond10_inj _ _ hc.1, hd]
  | .orG l, _, he => by
    revert he
    show (cond (Nat.beq (nD inB l) 1) (((fAny inB z1 l || (DL1 inB z1 l).1.1), (fAny inB z1 l || (DL1 inB z1 l).1.2)), (DL1 inB z1 l).2)
      ((true, false), cond (fAny inB z1 l) 1 0 :: DLc inB z1 l)).2 =
      (cond (Nat.beq (nD inB l) 1) (((fAny inB z2 l || (DL1 inB z2 l).1.1), (fAny inB z2 l || (DL1 inB z2 l).1.2)), (DL1 inB z2 l).2)
      ((true, false), cond (fAny inB z2 l) 1 0 :: DLc inB z2 l)).2 →
      cond (Nat.beq (nD inB l) 1) (cL1 inB z1 y l) (anyA (mix inB y z1) l) =
      cond (Nat.beq (nD inB l) 1) (cL1 inB z2 y l) (anyA (mix inB y z2) l)
    cases hb : Nat.beq (nD inB l) 1 with
    | true => intro he; exact (cDL y z1 z2 l).1 (Nat.eq_of_beq_eq_true hb) he
    | false =>
      intro he
      have hc := List.cons.inj (he : cond (fAny inB z1 l) 1 0 :: DLc inB z1 l = cond (fAny inB z2 l) 1 0 :: DLc inB z2 l)
      have hd := ((cDL y z1 z2 l).2 hc.2).2.1
      show anyA (mix inB y z1) l = anyA (mix inB y z2) l
      rw [sp_any inB y z1 l, sp_any inB y z2 l, cond10_inj _ _ hc.1, hd]
  | .modG m l, _, he => by
    revert he
    show (cond (Nat.beq (nD inB l) 1)
      ((mvB m (fCnt inB z1 l + cond (DL1 inB z1 l).1.1 1 0), mvB m (fCnt inB z1 l + cond (DL1 inB z1 l).1.2 1 0)), (DL1 inB z1 l).2)
      ((true, false), fCnt inB z1 l :: DLc inB z1 l)).2 =
      (cond (Nat.beq (nD inB l) 1)
      ((mvB m (fCnt inB z2 l + cond (DL1 inB z2 l).1.1 1 0), mvB m (fCnt inB z2 l + cond (DL1 inB z2 l).1.2 1 0)), (DL1 inB z2 l).2)
      ((true, false), fCnt inB z2 l :: DLc inB z2 l)).2 →
      cond (Nat.beq (nD inB l) 1) (cL1 inB z1 y l) (mvB m (tCnt (mix inB y z1) l)) =
      cond (Nat.beq (nD inB l) 1) (cL1 inB z2 y l) (mvB m (tCnt (mix inB y z2) l))
    cases hb : Nat.beq (nD inB l) 1 with
    | true => intro he; exact (cDL y z1 z2 l).1 (Nat.eq_of_beq_eq_true hb) he
    | false =>
      intro he
      have hc := List.cons.inj (he : fCnt inB z1 l :: DLc inB z1 l = fCnt inB z2 l :: DLc inB z2 l)
      have hd := ((cDL y z1 z2 l).2 hc.2).2.2
      show mvB m (tCnt (mix inB y z1) l) = mvB m (tCnt (mix inB y z2) l)
      rw [sp_cnt inB y z1 l, sp_cnt inB y z2 l, hc.1, hd]
theorem cDL (y z1 z2 : Nat → Bool) : ∀ l : AFL,
    (nD inB l = 1 → (DL1 inB z1 l).2 = (DL1 inB z2 l).2 → cL1 inB z1 y l = cL1 inB z2 y l) ∧
    (DLc inB z1 l = DLc inB z2 l → dAll inB (mix inB y z1) l = dAll inB (mix inB y z2) l ∧
      dAny inB (mix inB y z1) l = dAny inB (mix inB y z2) l ∧ dCnt inB (mix inB y z1) l = dCnt inB (mix inB y z2) l)
  | .nil => ⟨fun h => Nat.noConfusion h, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | .cons f l => by
    have ih := cDL y z1 z2 l
    refine ⟨fun h1 he => ?_, fun he => ?_⟩
    · revert he
      show (cond (dA inB f) (D inB z1 f) (DL1 inB z1 l)).2 = (cond (dA inB f) (D inB z2 f) (DL1 inB z2 l)).2 →
        cond (dA inB f) (cV inB z1 y f) (cL1 inB z1 y l) = cond (dA inB f) (cV inB z2 y f) (cL1 inB z2 y l)
      match nd_split inB f l h1 with
      | .inl ⟨hd, _⟩ => rw [hd]; intro he; exact cD y z1 z2 f hd he
      | .inr ⟨hd, h1'⟩ => rw [hd]; intro he; exact ih.1 h1' he
    · revert he
      show cond (dA inB f) (enc (D inB z1 f).1 :: ((D inB z1 f).2 ++ DLc inB z1 l)) (DLc inB z1 l) =
          cond (dA inB f) (enc (D inB z2 f).1 :: ((D inB z2 f).2 ++ DLc inB z2 l)) (DLc inB z2 l) →
        cond (dA inB f) (evA (mix inB y z1) f && dAll inB (mix inB y z1) l) (dAll inB (mix inB y z1) l) =
          cond (dA inB f) (evA (mix inB y z2) f && dAll inB (mix inB y z2) l) (dAll inB (mix inB y z2) l) ∧
        cond (dA inB f) (evA (mix inB y z1) f || dAny inB (mix inB y z1) l) (dAny inB (mix inB y z1) l) =
          cond (dA inB f) (evA (mix inB y z2) f || dAny inB (mix inB y z2) l) (dAny inB (mix inB y z2) l) ∧
        cond (dA inB f) (dCnt inB (mix inB y z1) l + cond (evA (mix inB y z1) f) 1 0) (dCnt inB (mix inB y z1) l) =
          cond (dA inB f) (dCnt inB (mix inB y z2) l + cond (evA (mix inB y z2) f) 1 0) (dCnt inB (mix inB y z2) l)
      cases hd : dA inB f with
      | false => intro he; exact ih.2 he
      | true =>
        intro he
        have hc := List.cons.inj he
        have hs := app_split _ _ _ _ (lenD inB z1 z2 f) hc.2
        have hl := ih.2 hs.2
        have hev : evA (mix inB y z1) f = evA (mix inB y z2) f := by
          rw [evD inB z1 y f hd, evD inB z2 y f hd, enc_inj _ _ hc.1, cD y z1 z2 f hd hs.1]
        show (evA (mix inB y z1) f && dAll inB (mix inB y z1) l) = (evA (mix inB y z2) f && dAll inB (mix inB y z2) l) ∧
          (evA (mix inB y z1) f || dAny inB (mix inB y z1) l) = (evA (mix inB y z2) f || dAny inB (mix inB y z2) l) ∧
          dCnt inB (mix inB y z1) l + cond (evA (mix inB y z1) f) 1 0 = dCnt inB (mix inB y z2) l + cond (evA (mix inB y z2) f) 1 0
        rw [hev, hl.1, hl.2.1, hl.2.2]; exact ⟨rfl, rfl, rfl⟩
end

mutual
def blA : AF → Nat
  | .var i => cond (inB i) 1 0
  | .neg f => blA f
  | .andG l => blL l
  | .orG l => blL l
  | .modG _ l => blL l
def blL : AFL → Nat
  | .nil => 0
  | .cons f l => blA f + blL l
end

theorem one_le_nD : ∀ l : AFL, dL inB l = true → 1 ≤ nD inB l
  | .nil, h => nomatch h
  | .cons f l, h => by
    show 1 ≤ nD inB l + cond (dA inB f) 1 0
    cases hd : dA inB f with
    | true => exact Nat.succ_le_succ (Nat.zero_le _)
    | false =>
      have h' : (dA inB f || dL inB l) = true := h
      rw [hd] at h'
      exact one_le_nD l h'

theorem two_le (n : Nat) (h1 : 1 ≤ n) (hb : Nat.beq n 1 = false) : 2 ≤ n :=
  match n, h1 with
  | 0, h => absurd h (by decide)
  | 1, _ => absurd hb (by decide)
  | k + 2, _ => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))

theorem ar1 (a b p q n : Nat) (ha : a + 3 ≤ 3 * p) (hb : b + 2 * n ≤ 3 * q) : (a + b + 1) + 2 * (n + 1) ≤ 3 * (p + q) := by
  have e : (a + b + 1) + 2 * (n + 1) = (a + 3) + (b + 2 * n) := by lib_nat
  rw [e]; exact Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_eq (by lib_nat))

theorem ar2 (b n p q : Nat) (hb : b + 2 * n ≤ 3 * q) : b + 2 * n ≤ 3 * (p + q) :=
  Nat.le_trans hb (Nat.mul_le_mul_left 3 (Nat.le_add_left q p))

theorem ar3 (b n q : Nat) (hb : b + 2 * n ≤ 3 * q) (h2 : 2 ≤ n) : b + 1 + 3 ≤ 3 * q :=
  Nat.le_trans (Nat.le_trans (Nat.le_of_eq (by show b + 1 + 3 = b + 2 * 2; lib_nat)) (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h2) b)) hb

mutual
theorem lenB (z : Nat → Bool) : ∀ g : AF, dA inB g = true → (D inB z g).2.length + 3 ≤ 3 * blA inB g
  | .var i, h => by show 0 + 3 ≤ 3 * cond (inB i) 1 0; rw [show inB i = true from h]; exact Nat.le_refl 3
  | .neg f, h => lenB z f h
  | .andG l, h => by
    show (cond (Nat.beq (nD inB l) 1) _ ((true, false), cond (fAll inB z l) 1 0 :: DLc inB z l)).2.length + 3 ≤ 3 * blL inB l
    cases hb : Nat.beq (nD inB l) 1 with
    | true => exact (lenBL z l).1 (Nat.eq_of_beq_eq_true hb)
    | false => exact ar3 _ _ _ (lenBL z l).2 (two_le _ (one_le_nD inB l h) hb)
  | .orG l, h => by
    show (cond (Nat.beq (nD inB l) 1) _ ((true, false), cond (fAny inB z l) 1 0 :: DLc inB z l)).2.length + 3 ≤ 3 * blL inB l
    cases hb : Nat.beq (nD inB l) 1 with
    | true => exact (lenBL z l).1 (Nat.eq_of_beq_eq_true hb)
    | false => exact ar3 _ _ _ (lenBL z l).2 (two_le _ (one_le_nD inB l h) hb)
  | .modG m l, h => by
    show (cond (Nat.beq (nD inB l) 1) _ ((true, false), fCnt inB z l :: DLc inB z l)).2.length + 3 ≤ 3 * blL inB l
    cases hb : Nat.beq (nD inB l) 1 with
    | true => exact (lenBL z l).1 (Nat.eq_of_beq_eq_true hb)
    | false => exact ar3 _ _ _ (lenBL z l).2 (two_le _ (one_le_nD inB l h) hb)
theorem lenBL (z : Nat → Bool) : ∀ l : AFL,
    (nD inB l = 1 → (DL1 inB z l).2.length + 3 ≤ 3 * blL inB l) ∧ (DLc inB z l).length + 2 * nD inB l ≤ 3 * blL inB l
  | .nil => ⟨fun h => Nat.noConfusion h, Nat.le_refl 0⟩
  | .cons f l => by
    have ih := lenBL z l
    refine ⟨fun h1 => ?_, ?_⟩
    · show (cond (dA inB f) (D inB z f) (DL1 inB z l)).2.length + 3 ≤ 3 * (blA inB f + blL inB l)
      match nd_split inB f l h1 with
      | .inl ⟨hd, _⟩ =>
        rw [hd]
        exact Nat.le_trans (lenB z f hd) (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _))
      | .inr ⟨hd, h1'⟩ =>
        rw [hd]
        exact Nat.le_trans (ih.1 h1') (Nat.mul_le_mul_left 3 (Nat.le_add_left _ _))
    · show (cond (dA inB f) (enc (D inB z f).1 :: ((D inB z f).2 ++ DLc inB z l)) (DLc inB z l)).length +
        2 * (nD inB l + cond (dA inB f) 1 0) ≤ 3 * (blA inB f + blL inB l)
      cases hd : dA inB f with
      | true =>
        show ((D inB z f).2 ++ DLc inB z l).length + 1 + 2 * (nD inB l + 1) ≤ 3 * (blA inB f + blL inB l)
        rw [len_app]
        exact ar1 _ _ _ _ _ (lenB z f hd) ih.2
      | false => exact ar2 _ _ _ _ ih.2
end

/-- **Nechiporuk for ACC0 formulas**: the subfunction on the block is determined by D z g. -/
theorem nech_af (y z1 z2 : Nat → Bool) (g : AF) (h : dA inB g = true) (he : D inB z1 g = D inB z2 g) :
    evA (mix inB y z1) g = evA (mix inB y z2) g := by
  rw [evD inB z1 y g h, evD inB z2 y g h, show (D inB z1 g).1 = (D inB z2 g).1 from congrArg Prod.fst he,
    cD inB y z1 z2 g h (congrArg Prod.snd he)]

end LibAccNechAF

#print axioms LibAccNechAF.cnt_st
#print axioms LibAccNechAF.ev_modG
#print axioms LibAccNechAF.or_false_l
#print axioms LibAccNechAF.ev_free
#print axioms LibAccNechAF.evL_free
#print axioms LibAccNechAF.sp_all
#print axioms LibAccNechAF.sp_any
#print axioms LibAccNechAF.sp_cnt
#print axioms LibAccNechAF.d_zero
#print axioms LibAccNechAF.nd_split
#print axioms LibAccNechAF.evD
#print axioms LibAccNechAF.evDL
#print axioms LibAccNechAF.len_app
#print axioms LibAccNechAF.app_split
#print axioms LibAccNechAF.enc_inj
#print axioms LibAccNechAF.cond10_inj
#print axioms LibAccNechAF.lenD
#print axioms LibAccNechAF.lenDL
#print axioms LibAccNechAF.cD
#print axioms LibAccNechAF.cDL
#print axioms LibAccNechAF.one_le_nD
#print axioms LibAccNechAF.two_le
#print axioms LibAccNechAF.ar1
#print axioms LibAccNechAF.ar2
#print axioms LibAccNechAF.ar3
#print axioms LibAccNechAF.lenB
#print axioms LibAccNechAF.lenBL
#print axioms LibAccNechAF.nech_af
