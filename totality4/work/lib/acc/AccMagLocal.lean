/-
  lib/acc/AccMagLocal.lean — T46 shared library, P vs NP cell 5' (hardness magnification), first module: the locality
  barrier of Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam (ITCS 2020) as exact statements.
  OF: the formulas of found/Pnp815 (variables, negation, unbounded AND, OR, MOD m) with one more gate kind, an oracle
  gate orc l whose value is O (the values of l) for an oracle O : List Bool → Bool. szO counts gates, fiO is the
  largest oracle fan-in. emb : AF → OF keeps value and size and has oracle fan-in 0 (ev_emb, sz_emb, fi_emb).
    LB L s          no formula of size ≤ s computes L
    LBloc L s l     no oracle formula of size ≤ s and oracle fan-in ≤ l computes L, whatever the oracle
    UpLoc L s l     some oracle formula of size ≤ s and fan-in ≤ l computes L with some oracle
    lb_of_loc       LBloc L s l → LB L s           (a localized lower bound is a lower bound)
    barrier         UpLoc L s l → ¬ LBloc L s l     (the barrier: a lower-bound proof that localizes cannot reach
                                                     a target that has small local oracle formulas)
    blk_up          concrete upper bound: L x = OR over b blocks of length l of a test g on the block has an oracle
                    formula of size b + 1 and oracle fan-in l (blkF), so UpLoc L (b + 1) l
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCompose

namespace LibAccMagLocal
open Found.Pnp815

mutual
inductive OF where
  | var : Nat → OF
  | neg : OF → OF
  | andG : OFL → OF
  | orG : OFL → OF
  | modG : Nat → OFL → OF
  | orc : OFL → OF
inductive OFL where
  | nil : OFL
  | cons : OF → OFL → OFL
end

mutual
def evO (O : List Bool → Bool) (x : Nat → Bool) : OF → Bool
  | .var i => x i
  | .neg f => !(evO O x f)
  | .andG l => allO O x l
  | .orG l => anyO O x l
  | .modG m l => match cntO O x m l with
    | 0 => false
    | _ + 1 => true
  | .orc l => O (valO O x l)
def allO (O : List Bool → Bool) (x : Nat → Bool) : OFL → Bool
  | .nil => true
  | .cons f l => evO O x f && allO O x l
def anyO (O : List Bool → Bool) (x : Nat → Bool) : OFL → Bool
  | .nil => false
  | .cons f l => evO O x f || anyO O x l
def cntO (O : List Bool → Bool) (x : Nat → Bool) (m : Nat) : OFL → Nat
  | .nil => 0
  | .cons f l => match evO O x f with
    | true => wrapM m (cntO O x m l + 1)
    | false => cntO O x m l
def valO (O : List Bool → Bool) (x : Nat → Bool) : OFL → List Bool
  | .nil => []
  | .cons f l => evO O x f :: valO O x l
end

mutual
def szO : OF → Nat
  | .var _ => 0
  | .neg f => szO f + 1
  | .andG l => szOL l + 1
  | .orG l => szOL l + 1
  | .modG _ l => szOL l + 1
  | .orc l => szOL l + 1
def szOL : OFL → Nat
  | .nil => 0
  | .cons f l => szO f + szOL l
end

def lenOL : OFL → Nat
  | .nil => 0
  | .cons _ l => lenOL l + 1

mutual
def fiO : OF → Nat
  | .var _ => 0
  | .neg f => fiO f
  | .andG l => fiOL l
  | .orG l => fiOL l
  | .modG _ l => fiOL l
  | .orc l => Nat.max (lenOL l) (fiOL l)
def fiOL : OFL → Nat
  | .nil => 0
  | .cons f l => Nat.max (fiO f) (fiOL l)
end

mutual
def emb : AF → OF
  | .var i => .var i
  | .neg f => .neg (emb f)
  | .andG l => .andG (embL l)
  | .orG l => .orG (embL l)
  | .modG m l => .modG m (embL l)
def embL : AFL → OFL
  | .nil => .nil
  | .cons f l => .cons (emb f) (embL l)
end

mutual
theorem ev_emb (O : List Bool → Bool) (x : Nat → Bool) : ∀ f : AF, evO O x (emb f) = evA x f
  | .var _ => rfl
  | .neg f => by show (!evO O x (emb f)) = !evA x f; rw [ev_emb O x f]
  | .andG l => (evL_emb O x l).1
  | .orG l => (evL_emb O x l).2.1
  | .modG m l => by
    show (match cntO O x m (embL l) with | 0 => false | _ + 1 => true) =
      (match cntM x m l with | 0 => false | _ + 1 => true)
    rw [(evL_emb O x l).2.2 m]
theorem evL_emb (O : List Bool → Bool) (x : Nat → Bool) : ∀ l : AFL,
    allO O x (embL l) = allA x l ∧ anyO O x (embL l) = anyA x l ∧ ∀ m, cntO O x m (embL l) = cntM x m l
  | .nil => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l => by
    have ih := evL_emb O x l
    have hf := ev_emb O x f
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evO O x (emb f) && allO O x (embL l)) = (evA x f && allA x l); rw [hf, ih.1]
    · show (evO O x (emb f) || anyO O x (embL l)) = (evA x f || anyA x l); rw [hf, ih.2.1]
    · show (match evO O x (emb f) with | true => wrapM m (cntO O x m (embL l) + 1) | false => cntO O x m (embL l)) =
        (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l)
      rw [hf, ih.2.2 m]
end

mutual
theorem sz_emb : ∀ f : AF, szO (emb f) = szA f
  | .var _ => rfl
  | .neg f => congrArg (· + 1) (sz_emb f)
  | .andG l => congrArg (· + 1) (szL_emb l)
  | .orG l => congrArg (· + 1) (szL_emb l)
  | .modG _ l => congrArg (· + 1) (szL_emb l)
theorem szL_emb : ∀ l : AFL, szOL (embL l) = szL l
  | .nil => rfl
  | .cons f l => by
    show szO (emb f) + szOL (embL l) = szA f + szL l
    rw [sz_emb f, szL_emb l]
end

theorem max00 : Nat.max 0 0 = 0 := rfl

mutual
theorem fi_emb : ∀ f : AF, fiO (emb f) = 0
  | .var _ => rfl
  | .neg f => fi_emb f
  | .andG l => fiL_emb l
  | .orG l => fiL_emb l
  | .modG _ l => fiL_emb l
theorem fiL_emb : ∀ l : AFL, fiOL (embL l) = 0
  | .nil => rfl
  | .cons f l => by
    show Nat.max (fiO (emb f)) (fiOL (embL l)) = 0
    rw [fi_emb f, fiL_emb l]; rfl
end

/-- no formula of size ≤ s computes L. -/
def LB (L : (Nat → Bool) → Bool) (s : Nat) : Prop :=
  ∀ f : AF, szA f ≤ s → ∃ x, evA x f ≠ L x

/-- no oracle formula of size ≤ s and oracle fan-in ≤ l computes L, for any oracle. -/
def LBloc (L : (Nat → Bool) → Bool) (s l : Nat) : Prop :=
  ∀ O : List Bool → Bool, ∀ g : OF, szO g ≤ s → fiO g ≤ l → ∃ x, evO O x g ≠ L x

/-- some oracle formula of size ≤ s and oracle fan-in ≤ l computes L with some oracle. -/
def UpLoc (L : (Nat → Bool) → Bool) (s l : Nat) : Prop :=
  ∃ O : List Bool → Bool, ∃ g : OF, szO g ≤ s ∧ fiO g ≤ l ∧ ∀ x, evO O x g = L x

/-- **A localized lower bound is a lower bound.** -/
theorem lb_of_loc (L : (Nat → Bool) → Bool) (s l : Nat) (h : LBloc L s l) : LB L s := fun f hf =>
  match h (fun _ => false) (emb f) (by rw [sz_emb]; exact hf) (by rw [fi_emb]; exact Nat.zero_le l) with
  | ⟨x, hx⟩ => ⟨x, fun e => hx ((ev_emb _ x f).trans e)⟩

/-- **The locality barrier.** -/
theorem barrier (L : (Nat → Bool) → Bool) (s l : Nat) (hU : UpLoc L s l) : ¬ LBloc L s l := fun hB =>
  match hU with
  | ⟨O, g, hs, hl, hg⟩ => match hB O g hs hl with
    | ⟨x, hx⟩ => hx (hg x)

/-! ## A concrete local upper bound: OR over blocks of a local test -/

/-- the variables o, o + 1, …, o + l − 1. -/
def varsF (o : Nat) : Nat → OFL
  | 0 => .nil
  | l + 1 => .cons (.var o) (varsF (o + 1) l)

/-- the block of x of length l at offset o. -/
def blk (x : Nat → Bool) (o : Nat) : Nat → List Bool
  | 0 => []
  | l + 1 => x o :: blk x (o + 1) l

theorem val_vars (O : List Bool → Bool) (x : Nat → Bool) : ∀ l o, valO O x (varsF o l) = blk x o l
  | 0, _ => rfl
  | l + 1, o => congrArg (x o :: ·) (val_vars O x l (o + 1))

theorem sz_vars : ∀ l o, szOL (varsF o l) = 0
  | 0, _ => rfl
  | l + 1, o => by show 0 + szOL (varsF (o + 1) l) = 0; rw [sz_vars l (o + 1)]

theorem len_vars : ∀ l o, lenOL (varsF o l) = l
  | 0, _ => rfl
  | l + 1, o => congrArg (· + 1) (len_vars l (o + 1))

theorem fi_vars : ∀ l o, fiOL (varsF o l) = 0
  | 0, _ => rfl
  | l + 1, o => by show Nat.max 0 (fiOL (varsF (o + 1) l)) = 0; rw [fi_vars l (o + 1)]; rfl

/-- the oracle gates for blocks o, o + l, …, b blocks. -/
def gatesF (l : Nat) : Nat → Nat → OFL
  | 0, _ => .nil
  | b + 1, o => .cons (.orc (varsF o l)) (gatesF l b (o + l))

/-- OR over b blocks of g. -/
def anyBlk (g : List Bool → Bool) (x : Nat → Bool) (l : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | b + 1, o => g (blk x o l) || anyBlk g x l b (o + l)

def blkF (l b : Nat) : OF := .orG (gatesF l b 0)

theorem any_gates (g : List Bool → Bool) (x : Nat → Bool) (l : Nat) : ∀ b o, anyO g x (gatesF l b o) = anyBlk g x l b o
  | 0, _ => rfl
  | b + 1, o => by
    show (g (valO g x (varsF o l)) || anyO g x (gatesF l b (o + l))) = (g (blk x o l) || anyBlk g x l b (o + l))
    rw [val_vars, any_gates g x l b (o + l)]

theorem sz_gates (l : Nat) : ∀ b o, szOL (gatesF l b o) = b
  | 0, _ => rfl
  | b + 1, o => by
    show (szOL (varsF o l) + 1) + szOL (gatesF l b (o + l)) = b + 1
    rw [sz_vars, sz_gates l b (o + l)]; exact Nat.add_comm 1 b

theorem fi_gates (l : Nat) : ∀ b o, fiOL (gatesF l b o) ≤ l
  | 0, _ => Nat.zero_le l
  | b + 1, o => by
    show Nat.max (Nat.max (lenOL (varsF o l)) (fiOL (varsF o l))) (fiOL (gatesF l b (o + l))) ≤ l
    rw [len_vars, fi_vars]
    exact LibAccModelTr.max_le' (LibAccModelTr.max_le' (Nat.le_refl l) (Nat.zero_le l)) (fi_gates l b (o + l))

/-- **The block OR has a local oracle formula** of size b + 1 and oracle fan-in l. -/
theorem blk_up (g : List Bool → Bool) (l b : Nat) : UpLoc (fun x => anyBlk g x l b 0) (b + 1) l :=
  ⟨g, blkF l b, Nat.le_of_eq (congrArg (· + 1) (sz_gates l b 0)), fi_gates l b 0, fun x => any_gates g x l b 0⟩

/-- **So no localized lower bound of size b + 1 holds for the block OR.** -/
theorem blk_barrier (g : List Bool → Bool) (l b : Nat) : ¬ LBloc (fun x => anyBlk g x l b 0) (b + 1) l :=
  barrier _ _ _ (blk_up g l b)

end LibAccMagLocal

#print axioms LibAccMagLocal.ev_emb
#print axioms LibAccMagLocal.evL_emb
#print axioms LibAccMagLocal.sz_emb
#print axioms LibAccMagLocal.szL_emb
#print axioms LibAccMagLocal.max00
#print axioms LibAccMagLocal.fi_emb
#print axioms LibAccMagLocal.fiL_emb
#print axioms LibAccMagLocal.lb_of_loc
#print axioms LibAccMagLocal.barrier
#print axioms LibAccMagLocal.val_vars
#print axioms LibAccMagLocal.sz_vars
#print axioms LibAccMagLocal.len_vars
#print axioms LibAccMagLocal.fi_vars
#print axioms LibAccMagLocal.any_gates
#print axioms LibAccMagLocal.sz_gates
#print axioms LibAccMagLocal.fi_gates
#print axioms LibAccMagLocal.blk_up
#print axioms LibAccMagLocal.blk_barrier
