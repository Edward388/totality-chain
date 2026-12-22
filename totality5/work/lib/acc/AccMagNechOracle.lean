/-
  lib/acc/AccMagNechOracle.lean — T46 shared library, P vs NP cell 5' (S5, GoodW; NechCeilOracle in work/PNP_MAG.md 15:10):
  the Nechiporuk subfunction count for oracle formulas (OF of AccMagLocal). Fix a block of variables (inB) and an outside
  assignment z; mix y z reads block variables from y and the others from z. The description desc z g records, along the
  block-dependent part of g, only what the outside assignment contributes: for AND / OR one bit (the AND / OR of the
  block-free children), for MOD and oracle gates one bit per block-free child, and the value of an outside variable.
    len_desc     |desc z g| = lenD g, independent of z
    desc_det     equal descriptions ⇒ equal subfunctions: desc z1 g = desc z2 g → ∀ y, evO O (mix y z1) g = evO O (mix y z2) g
    nech_count   hence the subfunctions of g on the block are a function of a bit list of length lenD g: at most 2^{lenD g}
  The block cost lenD g is at most Σ over block-dependent gates of (1 for AND/OR, number of children for MOD / oracle
  gates), so for an AND of oracle gates of fan-in ℓ it is at most (1 + ℓ·#oracle gates touching the block) — the ceiling
  N·ℓ² of the gap-MCSP local formula used in AccMagNechCeil.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagLocal

namespace LibAccMagNechOracle
open Found.Pnp815 LibAccMagLocal

variable (inB : Nat → Bool)

def mix (y z : Nat → Bool) : Nat → Bool := fun i => match inB i with
  | true => y i
  | false => z i

mutual
/-- does g read a block variable? -/
def dep : OF → Bool
  | .var i => inB i
  | .neg f => dep f
  | .andG l => depL l
  | .orG l => depL l
  | .modG _ l => depL l
  | .orc l => depL l
def depL : OFL → Bool
  | .nil => false
  | .cons f l => dep f || depL l
end

/-- AND / OR of the block-free children, bits of the block-free children (one per child). -/
def andF (O : List Bool → Bool) (z : Nat → Bool) : OFL → Bool
  | .nil => true
  | .cons f l => match dep inB f with
    | true => andF O z l
    | false => evO O z f && andF O z l
def orF (O : List Bool → Bool) (z : Nat → Bool) : OFL → Bool
  | .nil => false
  | .cons f l => match dep inB f with
    | true => orF O z l
    | false => evO O z f || orF O z l
def bitsF (O : List Bool → Bool) (z : Nat → Bool) : OFL → List Bool
  | .nil => []
  | .cons f l => match dep inB f with
    | true => bitsF O z l
    | false => evO O z f :: bitsF O z l
def nFree : OFL → Nat
  | .nil => 0
  | .cons f l => match dep inB f with
    | true => nFree l
    | false => nFree l + 1

mutual
def desc (O : List Bool → Bool) (z : Nat → Bool) : OF → List Bool
  | .var i => match inB i with
    | true => []
    | false => [z i]
  | .neg f => desc O z f
  | .andG l => andF inB O z l :: descL O z l
  | .orG l => orF inB O z l :: descL O z l
  | .modG _ l => bitsF inB O z l ++ descL O z l
  | .orc l => bitsF inB O z l ++ descL O z l
def descL (O : List Bool → Bool) (z : Nat → Bool) : OFL → List Bool
  | .nil => []
  | .cons f l => match dep inB f with
    | true => desc O z f ++ descL O z l
    | false => descL O z l
end

mutual
def lenD : OF → Nat
  | .var i => match inB i with
    | true => 0
    | false => 1
  | .neg f => lenD f
  | .andG l => lenDL l + 1
  | .orG l => lenDL l + 1
  | .modG _ l => nFree inB l + lenDL l
  | .orc l => nFree inB l + lenDL l
def lenDL : OFL → Nat
  | .nil => 0
  | .cons f l => match dep inB f with
    | true => lenD f + lenDL l
    | false => lenDL l
end

theorem len_app (a b : List Bool) : (a ++ b).length = a.length + b.length := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x a ih => show (a ++ b).length + 1 = (a.length + 1) + b.length; rw [ih]; lib_nat

theorem len_bitsF (O : List Bool → Bool) (z : Nat → Bool) : ∀ l, (bitsF inB O z l).length = nFree inB l
  | .nil => rfl
  | .cons f l => by
    show (match dep inB f with | true => bitsF inB O z l | false => evO O z f :: bitsF inB O z l).length =
      (match dep inB f with | true => nFree inB l | false => nFree inB l + 1)
    cases dep inB f with
    | true => exact len_bitsF O z l
    | false => exact congrArg (· + 1) (len_bitsF O z l)

mutual
/-- **The description length depends only on g.** -/
theorem len_desc (O : List Bool → Bool) (z : Nat → Bool) : ∀ g, (desc inB O z g).length = lenD inB g
  | .var i => by
    show (match inB i with | true => ([] : List Bool) | false => [z i]).length = (match inB i with | true => 0 | false => 1)
    cases inB i <;> rfl
  | .neg f => len_desc O z f
  | .andG l => congrArg (· + 1) (len_descL O z l)
  | .orG l => congrArg (· + 1) (len_descL O z l)
  | .modG _ l => by show (bitsF inB O z l ++ descL inB O z l).length = _; rw [len_app, len_bitsF, len_descL O z l]; rfl
  | .orc l => by show (bitsF inB O z l ++ descL inB O z l).length = _; rw [len_app, len_bitsF, len_descL O z l]; rfl
theorem len_descL (O : List Bool → Bool) (z : Nat → Bool) : ∀ l, (descL inB O z l).length = lenDL inB l
  | .nil => rfl
  | .cons f l => by
    show (match dep inB f with | true => desc inB O z f ++ descL inB O z l | false => descL inB O z l).length =
      (match dep inB f with | true => lenD inB f + lenDL inB l | false => lenDL inB l)
    cases dep inB f with
    | true => rw [len_app, len_desc O z f, len_descL O z l]
    | false => exact len_descL O z l
end

/-- split an equality of appends with equal first lengths. -/
theorem app_split : ∀ (a1 a2 b1 b2 : List Bool), a1.length = a2.length → a1 ++ b1 = a2 ++ b2 → a1 = a2 ∧ b1 = b2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _ => Nat.noConfusion hl
  | _ :: _, [], _, _, hl, _ => Nat.noConfusion hl
  | x :: a1, y :: a2, b1, b2, hl, h =>
    have hc : x :: (a1 ++ b1) = y :: (a2 ++ b2) := h
    have hx : x = y := List.head_eq_of_cons_eq hc
    have ht : a1 ++ b1 = a2 ++ b2 := List.tail_eq_of_cons_eq hc
    match app_split a1 a2 b1 b2 (Nat.succ.inj hl) ht with
    | ⟨e1, e2⟩ => ⟨by rw [hx, e1], e2⟩

mutual
/-- a block-free formula reads only the outside assignment. -/
theorem ev_free (O : List Bool → Bool) (y z : Nat → Bool) : ∀ g, dep inB g = false → evO O (mix inB y z) g = evO O z g
  | .var i, h => by
    show (match inB i with | true => y i | false => z i) = z i
    have h' : inB i = false := h
    rw [h']
  | .neg f, h => by show (!evO O _ f) = !evO O z f; rw [ev_free O y z f h]
  | .andG l, h => by show allO O _ l = allO O z l; rw [all_free O y z l h]
  | .orG l, h => by show anyO O _ l = anyO O z l; rw [any_free O y z l h]
  | .modG m l, h => by
    show (match cntO O _ m l with | 0 => false | _ + 1 => true) = (match cntO O z m l with | 0 => false | _ + 1 => true)
    rw [cnt_free O y z m l h]
  | .orc l, h => by show O (valO O _ l) = O (valO O z l); rw [val_free O y z l h]
theorem all_free (O : List Bool → Bool) (y z : Nat → Bool) : ∀ l, depL inB l = false → allO O (mix inB y z) l = allO O z l
  | .nil, _ => rfl
  | .cons f l, h => by
    have h' : (dep inB f || depL inB l) = false := h
    cases hf : dep inB f with
    | true => rw [hf] at h'; exact nomatch h'
    | false =>
      rw [hf] at h'
      show (evO O _ f && allO O _ l) = (evO O z f && allO O z l)
      rw [ev_free O y z f hf, all_free O y z l h']
theorem any_free (O : List Bool → Bool) (y z : Nat → Bool) : ∀ l, depL inB l = false → anyO O (mix inB y z) l = anyO O z l
  | .nil, _ => rfl
  | .cons f l, h => by
    have h' : (dep inB f || depL inB l) = false := h
    cases hf : dep inB f with
    | true => rw [hf] at h'; exact nomatch h'
    | false =>
      rw [hf] at h'
      show (evO O _ f || anyO O _ l) = (evO O z f || anyO O z l)
      rw [ev_free O y z f hf, any_free O y z l h']
theorem cnt_free (O : List Bool → Bool) (y z : Nat → Bool) (m : Nat) : ∀ l, depL inB l = false →
    cntO O (mix inB y z) m l = cntO O z m l
  | .nil, _ => rfl
  | .cons f l, h => by
    have h' : (dep inB f || depL inB l) = false := h
    cases hf : dep inB f with
    | true => rw [hf] at h'; exact nomatch h'
    | false =>
      rw [hf] at h'
      show (match evO O _ f with | true => wrapM m (cntO O _ m l + 1) | false => cntO O _ m l) =
        (match evO O z f with | true => wrapM m (cntO O z m l + 1) | false => cntO O z m l)
      rw [ev_free O y z f hf, cnt_free O y z m l h']
theorem val_free (O : List Bool → Bool) (y z : Nat → Bool) : ∀ l, depL inB l = false → valO O (mix inB y z) l = valO O z l
  | .nil, _ => rfl
  | .cons f l, h => by
    have h' : (dep inB f || depL inB l) = false := h
    cases hf : dep inB f with
    | true => rw [hf] at h'; exact nomatch h'
    | false =>
      rw [hf] at h'
      show evO O _ f :: valO O _ l = evO O z f :: valO O z l
      rw [ev_free O y z f hf, val_free O y z l h']
end

/-- children agree: every block-free child has the same value under z1, z2, every dependent child the same subfunction. -/
def Agree (O : List Bool → Bool) (z1 z2 : Nat → Bool) : OFL → Prop
  | .nil => True
  | .cons f l => (∀ y, evO O (mix inB y z1) f = evO O (mix inB y z2) f) ∧ Agree O z1 z2 l

theorem all_agree (O : List Bool → Bool) (z1 z2 y : Nat → Bool) : ∀ l, Agree inB O z1 z2 l →
    allO O (mix inB y z1) l = allO O (mix inB y z2) l
  | .nil, _ => rfl
  | .cons f l, h => by
    show (evO O _ f && allO O _ l) = (evO O _ f && allO O _ l); rw [h.1 y, all_agree O z1 z2 y l h.2]
theorem any_agree (O : List Bool → Bool) (z1 z2 y : Nat → Bool) : ∀ l, Agree inB O z1 z2 l →
    anyO O (mix inB y z1) l = anyO O (mix inB y z2) l
  | .nil, _ => rfl
  | .cons f l, h => by
    show (evO O _ f || anyO O _ l) = (evO O _ f || anyO O _ l); rw [h.1 y, any_agree O z1 z2 y l h.2]
theorem cnt_agree (O : List Bool → Bool) (z1 z2 y : Nat → Bool) (m : Nat) : ∀ l, Agree inB O z1 z2 l →
    cntO O (mix inB y z1) m l = cntO O (mix inB y z2) m l
  | .nil, _ => rfl
  | .cons f l, h => by
    show (match evO O _ f with | true => wrapM m (cntO O _ m l + 1) | false => cntO O _ m l) =
      (match evO O _ f with | true => wrapM m (cntO O _ m l + 1) | false => cntO O _ m l)
    rw [h.1 y, cnt_agree O z1 z2 y m l h.2]
theorem val_agree (O : List Bool → Bool) (z1 z2 y : Nat → Bool) : ∀ l, Agree inB O z1 z2 l →
    valO O (mix inB y z1) l = valO O (mix inB y z2) l
  | .nil, _ => rfl
  | .cons f l, h => by
    show evO O _ f :: valO O _ l = evO O _ f :: valO O _ l; rw [h.1 y, val_agree O z1 z2 y l h.2]

/-- AND splits into the block-free part and the dependent part. -/
def allD (O : List Bool → Bool) (x : Nat → Bool) : OFL → Bool
  | .nil => true
  | .cons f l => match dep inB f with
    | true => evO O x f && allD O x l
    | false => allD O x l
def anyD (O : List Bool → Bool) (x : Nat → Bool) : OFL → Bool
  | .nil => false
  | .cons f l => match dep inB f with
    | true => evO O x f || anyD O x l
    | false => anyD O x l

theorem all_split (O : List Bool → Bool) (y z : Nat → Bool) : ∀ l,
    allO O (mix inB y z) l = (andF inB O z l && allD inB O (mix inB y z) l)
  | .nil => rfl
  | .cons f l => by
    show (evO O _ f && allO O _ l) = ((match dep inB f with | true => andF inB O z l | false => evO O z f && andF inB O z l) &&
      (match dep inB f with | true => evO O _ f && allD inB O _ l | false => allD inB O _ l))
    rw [all_split O y z l]
    cases hf : dep inB f with
    | true => cases evO O (mix inB y z) f <;> cases andF inB O z l <;> rfl
    | false => rw [ev_free inB O y z f hf]; cases evO O z f <;> rfl

theorem any_split (O : List Bool → Bool) (y z : Nat → Bool) : ∀ l,
    anyO O (mix inB y z) l = (orF inB O z l || anyD inB O (mix inB y z) l)
  | .nil => rfl
  | .cons f l => by
    show (evO O _ f || anyO O _ l) = ((match dep inB f with | true => orF inB O z l | false => evO O z f || orF inB O z l) ||
      (match dep inB f with | true => evO O _ f || anyD inB O _ l | false => anyD inB O _ l))
    rw [any_split O y z l]
    cases hf : dep inB f with
    | true => cases evO O (mix inB y z) f <;> cases orF inB O z l <;> rfl
    | false => rw [ev_free inB O y z f hf]; cases evO O z f <;> rfl

/-- dependent children agree (as subfunctions). -/
def AgreeD (O : List Bool → Bool) (z1 z2 : Nat → Bool) : OFL → Prop
  | .nil => True
  | .cons f l => (dep inB f = true → ∀ y, evO O (mix inB y z1) f = evO O (mix inB y z2) f) ∧ AgreeD O z1 z2 l

theorem allD_agree (O : List Bool → Bool) (z1 z2 y : Nat → Bool) : ∀ l, AgreeD inB O z1 z2 l →
    allD inB O (mix inB y z1) l = allD inB O (mix inB y z2) l
  | .nil, _ => rfl
  | .cons f l, h => by
    show (match dep inB f with | true => evO O _ f && allD inB O _ l | false => allD inB O _ l) =
      (match dep inB f with | true => evO O _ f && allD inB O _ l | false => allD inB O _ l)
    cases hf : dep inB f with
    | true => rw [h.1 hf y, allD_agree O z1 z2 y l h.2]
    | false => exact allD_agree O z1 z2 y l h.2

theorem anyD_agree (O : List Bool → Bool) (z1 z2 y : Nat → Bool) : ∀ l, AgreeD inB O z1 z2 l →
    anyD inB O (mix inB y z1) l = anyD inB O (mix inB y z2) l
  | .nil, _ => rfl
  | .cons f l, h => by
    show (match dep inB f with | true => evO O _ f || anyD inB O _ l | false => anyD inB O _ l) =
      (match dep inB f with | true => evO O _ f || anyD inB O _ l | false => anyD inB O _ l)
    cases hf : dep inB f with
    | true => rw [h.1 hf y, anyD_agree O z1 z2 y l h.2]
    | false => exact anyD_agree O z1 z2 y l h.2

mutual
/-- **Equal descriptions give equal subfunctions.** -/
theorem desc_det (O : List Bool → Bool) (z1 z2 : Nat → Bool) : ∀ g, desc inB O z1 g = desc inB O z2 g →
    ∀ y, evO O (mix inB y z1) g = evO O (mix inB y z2) g
  | .var i, h, y => by
    show (match inB i with | true => y i | false => z1 i) = (match inB i with | true => y i | false => z2 i)
    have h' : (match inB i with | true => ([] : List Bool) | false => [z1 i]) =
      (match inB i with | true => [] | false => [z2 i]) := h
    cases hi : inB i with
    | true => rfl
    | false => rw [hi] at h'; exact List.head_eq_of_cons_eq h'
  | .neg f, h, y => by show (!evO O _ f) = !evO O _ f; rw [desc_det O z1 z2 f h y]
  | .andG l, h, y => by
    have hc : andF inB O z1 l :: descL inB O z1 l = andF inB O z2 l :: descL inB O z2 l := h
    show allO O _ l = allO O _ l
    rw [all_split, all_split, List.head_eq_of_cons_eq hc, allD_agree inB O z1 z2 y l (descL_agreeD O z1 z2 l (List.tail_eq_of_cons_eq hc))]
  | .orG l, h, y => by
    have hc : orF inB O z1 l :: descL inB O z1 l = orF inB O z2 l :: descL inB O z2 l := h
    show anyO O _ l = anyO O _ l
    rw [any_split, any_split, List.head_eq_of_cons_eq hc, anyD_agree inB O z1 z2 y l (descL_agreeD O z1 z2 l (List.tail_eq_of_cons_eq hc))]
  | .modG m l, h, y => by
    have hc : bitsF inB O z1 l ++ descL inB O z1 l = bitsF inB O z2 l ++ descL inB O z2 l := h
    have hs := app_split _ _ _ _ (by rw [len_bitsF, len_bitsF]) hc
    show (match cntO O _ m l with | 0 => false | _ + 1 => true) = (match cntO O _ m l with | 0 => false | _ + 1 => true)
    rw [cnt_agree inB O z1 z2 y m l (bits_agree O z1 z2 l hs.1 hs.2)]
  | .orc l, h, y => by
    have hc : bitsF inB O z1 l ++ descL inB O z1 l = bitsF inB O z2 l ++ descL inB O z2 l := h
    have hs := app_split _ _ _ _ (by rw [len_bitsF, len_bitsF]) hc
    show O (valO O _ l) = O (valO O _ l)
    rw [val_agree inB O z1 z2 y l (bits_agree O z1 z2 l hs.1 hs.2)]
theorem descL_agreeD (O : List Bool → Bool) (z1 z2 : Nat → Bool) : ∀ l, descL inB O z1 l = descL inB O z2 l →
    AgreeD inB O z1 z2 l
  | .nil, _ => trivial
  | .cons f l, h => by
    have h' : (match dep inB f with | true => desc inB O z1 f ++ descL inB O z1 l | false => descL inB O z1 l) =
      (match dep inB f with | true => desc inB O z2 f ++ descL inB O z2 l | false => descL inB O z2 l) := h
    cases hf : dep inB f with
    | true =>
      rw [hf] at h'
      have hs := app_split _ _ _ _ (by rw [len_desc, len_desc]) h'
      exact ⟨fun _ => desc_det O z1 z2 f hs.1, descL_agreeD O z1 z2 l hs.2⟩
    | false =>
      rw [hf] at h'
      exact ⟨fun e => (by rw [hf] at e; exact nomatch e), descL_agreeD O z1 z2 l h'⟩
theorem bits_agree (O : List Bool → Bool) (z1 z2 : Nat → Bool) : ∀ l, bitsF inB O z1 l = bitsF inB O z2 l →
    descL inB O z1 l = descL inB O z2 l → Agree inB O z1 z2 l
  | .nil, _, _ => trivial
  | .cons f l, hb, hd => by
    have hb' : (match dep inB f with | true => bitsF inB O z1 l | false => evO O z1 f :: bitsF inB O z1 l) =
      (match dep inB f with | true => bitsF inB O z2 l | false => evO O z2 f :: bitsF inB O z2 l) := hb
    have hd' : (match dep inB f with | true => desc inB O z1 f ++ descL inB O z1 l | false => descL inB O z1 l) =
      (match dep inB f with | true => desc inB O z2 f ++ descL inB O z2 l | false => descL inB O z2 l) := hd
    cases hf : dep inB f with
    | true =>
      rw [hf] at hb' hd'
      have hs := app_split _ _ _ _ (by rw [len_desc, len_desc]) hd'
      exact ⟨desc_det O z1 z2 f hs.1, bits_agree O z1 z2 l hb' hs.2⟩
    | false =>
      rw [hf] at hb' hd'
      have e : evO O z1 f = evO O z2 f := List.head_eq_of_cons_eq hb'
      exact ⟨fun y => by rw [ev_free inB O y z1 f hf, ev_free inB O y z2 f hf, e],
        bits_agree O z1 z2 l (List.tail_eq_of_cons_eq hb') hd'⟩
end

/-- **Nechiporuk count for oracle formulas**: the subfunction of g on the block is determined by a bit list of length
lenD g (so g has at most 2^{lenD g} subfunctions on the block). -/
theorem nech_count (O : List Bool → Bool) (g : OF) :
    ∀ z, (desc inB O z g).length = lenD inB g ∧
      ∀ z', desc inB O z g = desc inB O z' g → ∀ y, evO O (mix inB y z) g = evO O (mix inB y z') g :=
  fun z => ⟨len_desc inB O z g, fun z' h => desc_det inB O z z' g h⟩

def IsVar : OF → Prop
  | .var _ => True
  | .neg _ => False
  | .andG _ => False
  | .orG _ => False
  | .modG _ _ => False
  | .orc _ => False

/-- oracle gates over variables only. -/
def VarsOnly : OFL → Prop
  | .nil => True
  | .cons f l => IsVar f ∧ VarsOnly l

theorem nFree_le : ∀ l : OFL, nFree inB l ≤ lenOL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show (match dep inB f with | true => nFree inB l | false => nFree inB l + 1) ≤ lenOL l + 1
    cases dep inB f with
    | true => exact Nat.le_succ_of_le (nFree_le l)
    | false => exact Nat.succ_le_succ (nFree_le l)

theorem lenD_var (f : OF) (h : IsVar f) : lenD inB f ≤ 1 ∧ (dep inB f = true → lenD inB f = 0) := by
  cases f with
  | var i =>
    show (match inB i with | true => 0 | false => 1) ≤ 1 ∧ (inB i = true → (match inB i with | true => 0 | false => 1) = 0)
    cases inB i with
    | true => exact ⟨Nat.zero_le 1, fun _ => rfl⟩
    | false => exact ⟨Nat.le_refl 1, fun e => nomatch e⟩
  | neg _ => exact h.elim
  | andG _ => exact h.elim
  | orG _ => exact h.elim
  | modG _ _ => exact h.elim
  | orc _ => exact h.elim

theorem lenDL_vars : ∀ l : OFL, VarsOnly l → lenDL inB l = 0
  | .nil, _ => rfl
  | .cons f l, h => by
    show (match dep inB f with | true => lenD inB f + lenDL inB l | false => lenDL inB l) = 0
    cases hd : dep inB f with
    | true => show lenD inB f + lenDL inB l = 0; rw [(lenD_var inB f h.1).2 hd, lenDL_vars l h.2]
    | false => exact lenDL_vars l h.2

def OrcOk (ℓ : Nat) : OF → Prop
  | .var _ => False
  | .neg _ => False
  | .andG _ => False
  | .orG _ => False
  | .modG _ _ => False
  | .orc vs => VarsOnly vs ∧ lenOL vs ≤ ℓ

/-- an AND of oracle gates, each over at most ℓ variables. -/
def AndOrc (ℓ : Nat) : OFL → Prop
  | .nil => True
  | .cons f l => OrcOk ℓ f ∧ AndOrc ℓ l

def nDep : OFL → Nat
  | .nil => 0
  | .cons f l => match dep inB f with
    | true => nDep l + 1
    | false => nDep l

theorem lenD_orc (ℓ : Nat) (f : OF) (h : OrcOk ℓ f) : lenD inB f ≤ ℓ := by
  cases f with
  | orc vs =>
    show nFree inB vs + lenDL inB vs ≤ ℓ
    rw [lenDL_vars inB vs h.1, Nat.add_zero]; exact Nat.le_trans (nFree_le inB vs) h.2
  | var _ => exact h.elim
  | neg _ => exact h.elim
  | andG _ => exact h.elim
  | orG _ => exact h.elim
  | modG _ _ => exact h.elim

theorem lenDL_andOrc (ℓ : Nat) : ∀ l : OFL, AndOrc ℓ l → lenDL inB l ≤ ℓ * nDep inB l
  | .nil, _ => Nat.zero_le _
  | .cons f l, h => by
    show (match dep inB f with | true => lenD inB f + lenDL inB l | false => lenDL inB l) ≤
      ℓ * (match dep inB f with | true => nDep inB l + 1 | false => nDep inB l)
    cases dep inB f with
    | true =>
      show lenD inB f + lenDL inB l ≤ ℓ * (nDep inB l + 1)
      have e : ℓ * (nDep inB l + 1) = ℓ + ℓ * nDep inB l := by generalize nDep inB l = t; lib_nat
      rw [e]
      exact Nat.add_le_add (lenD_orc inB ℓ f h.1) (lenDL_andOrc ℓ l h.2)
    | false => exact lenDL_andOrc ℓ l h.2

/-- **NechCeilOracle for an AND of oracle gates** (the shape of the gap-MCSP local formula, AccMcspGapLocal): on any block,
at most 2^{1 + ℓ·t} subfunctions, t = number of oracle gates reading the block, ℓ = oracle fan-in. -/
theorem nech_and_orc (ℓ : Nat) (l : OFL) (h : AndOrc ℓ l) : lenD inB (OF.andG l) ≤ ℓ * nDep inB l + 1 :=
  Nat.succ_le_succ (lenDL_andOrc inB ℓ l h)

end LibAccMagNechOracle

#print axioms LibAccMagNechOracle.len_app
#print axioms LibAccMagNechOracle.len_bitsF
#print axioms LibAccMagNechOracle.len_desc
#print axioms LibAccMagNechOracle.len_descL
#print axioms LibAccMagNechOracle.app_split
#print axioms LibAccMagNechOracle.ev_free
#print axioms LibAccMagNechOracle.all_free
#print axioms LibAccMagNechOracle.any_free
#print axioms LibAccMagNechOracle.cnt_free
#print axioms LibAccMagNechOracle.val_free
#print axioms LibAccMagNechOracle.all_agree
#print axioms LibAccMagNechOracle.any_agree
#print axioms LibAccMagNechOracle.cnt_agree
#print axioms LibAccMagNechOracle.val_agree
#print axioms LibAccMagNechOracle.all_split
#print axioms LibAccMagNechOracle.any_split
#print axioms LibAccMagNechOracle.allD_agree
#print axioms LibAccMagNechOracle.anyD_agree
#print axioms LibAccMagNechOracle.desc_det
#print axioms LibAccMagNechOracle.descL_agreeD
#print axioms LibAccMagNechOracle.bits_agree
#print axioms LibAccMagNechOracle.nech_count
#print axioms LibAccMagNechOracle.nFree_le
#print axioms LibAccMagNechOracle.lenD_var
#print axioms LibAccMagNechOracle.lenDL_vars
#print axioms LibAccMagNechOracle.lenD_orc
#print axioms LibAccMagNechOracle.lenDL_andOrc
#print axioms LibAccMagNechOracle.nech_and_orc
