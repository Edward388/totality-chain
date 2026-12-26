/-
  T330 piece 3031. found/Pnp3031 -- chain 3, step C3-7 s4 (TLA5): a formula size computed from its bit code by TL terms.
  The pipeline bits -> tokens -> stack fold is closed for the size: szOps are the TL terms of the size algebra
  (0 for a variable, +1 for a gate, + for list cons), their meaning is the size (sem_sz, by mutual induction), and
  szT bits = head of runT szOps (tokens of scanT bits) means szA f when the bits are encA f [] (den_szT). The same
  three steps (Ops, sem lemma, composition) give every structural number on formulas, the pattern for the closure
  definitions of window 4.
    * s0T, toksT, szOps, sem_sz, semL_sz, szT, den_toks, den_szT.
  CIC dependence: none.
-/
import found.Pnp3029
import found.Pnp3025
namespace Found.Pnp3031
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (addT den_add)
open Found.Pnp2989 (hdT den_hd)
open Found.Pnp815 (AF AFL szA szL)
open Found.Pnp821 (encA)
open Found.Pnp3023 (tkA semA semL run_tkA)
open Found.Pnp3025 (Ops alOf runT den_runT TokT)
open Found.Pnp3029 (StT numT scanT den_scan_top)

variable {G : List Ty}

/-- the start state of the tokenizer. -/
def s0T : Tm G StT := .pair .zero (.pair .zero .nil)

/-- the tokens of the bits. -/
def toksT (bits : Tm G (.list .bool)) : Tm G (.list TokT) := .snd (.snd (scanT bits s0T))

theorem den_toks (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) :
    den (toksT bits) r = tkA f [] := by
  show (den (scanT bits s0T) r).2.2 = _
  rw [den_scan_top bits s0T r f hb rfl]

/-- the size algebra as TL terms. -/
def szOps : Ops G .nat :=
  { opVar := .zero, opNeg := .succ (.var .z), opAnd := .succ (.var .z), opOr := .succ (.var .z),
    opMod := .succ (.var .z), opNil := .zero, opCons := addT (.var .z) (.var (.s .z)), opDflt := .zero }

mutual
theorem sem_sz (r : Env G) : forall f : AF, semA (alOf szOps r) f = szA f
  | .var _ => rfl
  | .neg f => congrArg Nat.succ (sem_sz r f)
  | .andG l => congrArg Nat.succ (semL_sz r l)
  | .orG l => congrArg Nat.succ (semL_sz r l)
  | .modG _ l => congrArg Nat.succ (semL_sz r l)
theorem semL_sz (r : Env G) : forall l : AFL, semL (alOf szOps r) l = szL l
  | .nil => rfl
  | .cons f l => (den_add (G := .nat :: .nat :: G) (.var .z) (.var (.s .z))
      (.cons (t := .nat) (semA (alOf szOps r) f) (.cons (t := .nat) (semL (alOf szOps r) l) r))).trans
      (congr (congrArg Nat.add (sem_sz r f)) (semL_sz r l))
end

/-- the size of the formula whose code is bits. -/
def szT (bits : Tm G (.list .bool)) : Tm G .nat := hdT .zero (runT szOps (toksT bits) .nil)

/-- **the size of a formula from its bit code, by TL terms.** -/
theorem den_szT (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) :
    den (szT bits) r = szA f := by
  rw [szT, den_hd, den_runT, den_toks bits r f hb]
  refine (congrArg (fun L : List (Ty.D .nat) => lcase (den (Tm.zero (G := G)) r) (fun x _ => x) L)
    (run_tkA (alOf szOps r) f [] [])).trans ?_
  exact sem_sz r f

end Found.Pnp3031

#print axioms Found.Pnp3031.den_toks
#print axioms Found.Pnp3031.sem_sz
#print axioms Found.Pnp3031.semL_sz
#print axioms Found.Pnp3031.den_szT
