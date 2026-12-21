/-
  lib/acc/AccMcspPad.lean — T46 shared library, P vs NP cell 5' (S5, GoodW candidate k6 in work/PNP_MAG.md): the padding
  self-reduction of MCSP. Adding one ignored variable (at index 0, the bit lists of AccMcsp put the new bit in front)
  keeps MCSP: the truth table padT T on n + 1 bits (padT T (b :: a) = T a) has a De Morgan formula of size ≤ s exactly
  when T has one (n ≥ 1). The reduction copies the truth table twice, a local (projection) reduction.
    shiftB, sz_shift, vars_shift, ev_shift          var i ↦ var (i + 1)
    unB, sz_un, vars_un, ev_un                       var 0 ↦ var 0, var (i + 1) ↦ var i, read on a as on (a_0 :: a)
    mem_bits_cons, mem_bits_inv                      the (n+1)-bit lists are b :: a with a an n-bit list
    mcsp_pad                                         mcspB (n + 1) s (padT T) = mcspB n s T   (1 ≤ n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMcsp

namespace LibAccMcspPad
open LibAccMcsp

def padT (T : List Bool → Bool) : List Bool → Bool
  | [] => T []
  | _ :: a => T a

def shiftB : BF → BF
  | .var i => .var (i + 1)
  | .neg f => .neg (shiftB f)
  | .and2 f g => .and2 (shiftB f) (shiftB g)
  | .or2 f g => .or2 (shiftB f) (shiftB g)

theorem sz_shift : ∀ f, szB (shiftB f) = szB f
  | .var _ => rfl
  | .neg f => congrArg (· + 1) (sz_shift f)
  | .and2 f g => by show szB (shiftB f) + szB (shiftB g) + 1 = _; rw [sz_shift f, sz_shift g]; rfl
  | .or2 f g => by show szB (shiftB f) + szB (shiftB g) + 1 = _; rw [sz_shift f, sz_shift g]; rfl

theorem vars_shift (n : Nat) : ∀ f, VarsB n f → VarsB (n + 1) (shiftB f)
  | .var _, h => Nat.succ_lt_succ h
  | .neg f, h => vars_shift n f h
  | .and2 f g, h => ⟨vars_shift n f h.1, vars_shift n g h.2⟩
  | .or2 f g, h => ⟨vars_shift n f h.1, vars_shift n g h.2⟩

theorem ev_shift (b : Bool) (a : List Bool) : ∀ f, evB (b :: a) (shiftB f) = evB a f
  | .var _ => rfl
  | .neg f => by show (!evB (b :: a) (shiftB f)) = !evB a f; rw [ev_shift b a f]
  | .and2 f g => by show (evB (b :: a) (shiftB f) && evB (b :: a) (shiftB g)) = _; rw [ev_shift b a f, ev_shift b a g]; rfl
  | .or2 f g => by show (evB (b :: a) (shiftB f) || evB (b :: a) (shiftB g)) = _; rw [ev_shift b a f, ev_shift b a g]; rfl

def unB : BF → BF
  | .var 0 => .var 0
  | .var (i + 1) => .var i
  | .neg f => .neg (unB f)
  | .and2 f g => .and2 (unB f) (unB g)
  | .or2 f g => .or2 (unB f) (unB g)

theorem sz_un : ∀ f, szB (unB f) = szB f
  | .var 0 => rfl
  | .var (_ + 1) => rfl
  | .neg f => congrArg (· + 1) (sz_un f)
  | .and2 f g => by show szB (unB f) + szB (unB g) + 1 = _; rw [sz_un f, sz_un g]; rfl
  | .or2 f g => by show szB (unB f) + szB (unB g) + 1 = _; rw [sz_un f, sz_un g]; rfl

theorem vars_un (n : Nat) (hn : 1 ≤ n) : ∀ f, VarsB (n + 1) f → VarsB n (unB f)
  | .var 0, _ => hn
  | .var (_ + 1), h => Nat.lt_of_succ_lt_succ h
  | .neg f, h => vars_un n hn f h
  | .and2 f g, h => ⟨vars_un n hn f h.1, vars_un n hn g h.2⟩
  | .or2 f g, h => ⟨vars_un n hn f h.1, vars_un n hn g h.2⟩

theorem ev_un (a : List Bool) : ∀ f, evB a (unB f) = evB (getB a 0 :: a) f
  | .var 0 => rfl
  | .var (_ + 1) => rfl
  | .neg f => by show (!evB a (unB f)) = !evB (getB a 0 :: a) f; rw [ev_un a f]
  | .and2 f g => by show (evB a (unB f) && evB a (unB g)) = _; rw [ev_un a f, ev_un a g]; rfl
  | .or2 f g => by show (evB a (unB f) || evB a (unB g)) = _; rw [ev_un a f, ev_un a g]; rfl

theorem mem_bits_cons (n : Nat) (a : List Bool) (h : Mem a (bitsL n)) : ∀ b : Bool, Mem (b :: a) (bitsL (n + 1))
  | false => mem_app_l _ _ _ (mem_map (List.cons false) a _ h)
  | true => mem_app_r _ _ _ (mem_map (List.cons true) a _ h)

theorem mem_bits_inv (n : Nat) (a' : List Bool) (h : Mem a' (bitsL (n + 1))) :
    ∃ b a, Mem a (bitsL n) ∧ a' = b :: a :=
  match mem_app a' _ _ h with
  | Or.inl h1 => match mem_map_inv (List.cons false) a' _ h1 with
    | ⟨a, ha, e⟩ => ⟨false, a, ha, e⟩
  | Or.inr h1 => match mem_map_inv (List.cons true) a' _ h1 with
    | ⟨a, ha, e⟩ => ⟨true, a, ha, e⟩

/-- **Padding self-reduction of MCSP.** -/
theorem mcsp_pad_true (n s : Nat) (hn : 1 ≤ n) (T : List Bool → Bool) :
    mcspB (n + 1) s (padT T) = true ↔ mcspB n s T = true := by
  refine Iff.trans (mcsp_true (n + 1) s (padT T)) (Iff.trans ?_ (mcsp_true n s T).symm)
  constructor
  · intro ⟨g, hs, hv, hT⟩
    refine ⟨unB g, (sz_un g).symm ▸ hs, vars_un n hn g hv, fun a ha => ?_⟩
    rw [ev_un]
    exact hT _ (mem_bits_cons n a ha _)
  · intro ⟨f, hs, hv, hT⟩
    refine ⟨shiftB f, (sz_shift f).symm ▸ hs, vars_shift n f hv, fun a' ha' => ?_⟩
    match mem_bits_inv n a' ha' with
    | ⟨b, a, ha, e⟩ =>
      rw [e, ev_shift]
      exact hT a ha

theorem mcsp_pad (n s : Nat) (hn : 1 ≤ n) (T : List Bool → Bool) :
    mcspB (n + 1) s (padT T) = mcspB n s T := by
  cases h : mcspB n s T with
  | true => exact (mcsp_pad_true n s hn T).2 h
  | false =>
    cases h2 : mcspB (n + 1) s (padT T) with
    | false => rfl
    | true => exact absurd ((mcsp_pad_true n s hn T).1 h2) (fun e => Bool.noConfusion (h.symm.trans e))

end LibAccMcspPad

#print axioms LibAccMcspPad.sz_shift
#print axioms LibAccMcspPad.vars_shift
#print axioms LibAccMcspPad.ev_shift
#print axioms LibAccMcspPad.sz_un
#print axioms LibAccMcspPad.vars_un
#print axioms LibAccMcspPad.ev_un
#print axioms LibAccMcspPad.mem_bits_cons
#print axioms LibAccMcspPad.mem_bits_inv
#print axioms LibAccMcspPad.mcsp_pad_true
#print axioms LibAccMcspPad.mcsp_pad
