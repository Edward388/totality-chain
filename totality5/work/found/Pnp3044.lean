/-
  T330 piece 3044. found/Pnp3044 -- chain 3, step C3-7 s4 (TLA9b): the fan-in of a formula from its bit code by TL terms.
  window 4's bound hB : fanA f <= B uses the fan-in fanA, the largest gate fan-in. A gate's fan-in needs the length of its
  child list, so the algebra carries pairs (length, fan-in): a formula has (0, fanA f), a list (lenL l, fanL l); a gate
  takes the larger of the two components of its list, cons adds one to the length and takes the larger fan-in (fanOps,
  sem_fan). fanT bits means fanA f when the bits are encA f [] (den_fanT).
    * PN, fanOps, sem_fan, semL_fan, fanT, den_fanT.
  CIC dependence: none.
-/
import found.Pnp3042
import lib.acc.AccToLCShape
namespace Found.Pnp3044
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2989 (hdT den_hd)
open Found.Pnp815 (AF AFL)
open Found.Pnp821 (encA)
open Found.Pnp3023 (tkA semA semL run_tkA)
open Found.Pnp3025 (Ops alOf runT den_runT)
open Found.Pnp3031 (toksT den_toks)
open Found.Pnp3042 (maxT den_maxT)
open LibAccToLCShape (fanA fanL lenL)

variable {G : List Ty}

abbrev PN : Ty := .prod .nat .nat

/-- the (length, fan-in) algebra as TL terms. -/
def fanOps : Ops G PN :=
  { opVar := .pair .zero .zero, opNeg := .var .z,
    opAnd := .pair .zero (maxT (.fst (.var .z)) (.snd (.var .z))),
    opOr := .pair .zero (maxT (.fst (.var .z)) (.snd (.var .z))),
    opMod := .pair .zero (maxT (.fst (.var .z)) (.snd (.var .z))),
    opNil := .pair .zero .zero,
    opCons := .pair (.succ (.fst (.var (.s .z)))) (maxT (.snd (.var .z)) (.snd (.var (.s .z)))),
    opDflt := .pair .zero .zero }

theorem gate_eq {H : List Ty} (r : Env H) (v : Nat × Nat) :
    den (.pair (G := PN :: H) .zero (maxT (.fst (.var .z)) (.snd (.var .z)))) (.cons (t := PN) v r) = ((0 : Nat), Nat.max v.1 v.2) :=
  congrArg (Prod.mk (0 : Nat)) (den_maxT (H := PN :: H) (.fst (.var .z)) (.snd (.var .z)) (.cons (t := PN) v r))

def fcons (p q : Nat × Nat) : Nat × Nat := (Nat.succ p.1, Nat.max q.2 p.2)

mutual
theorem sem_fan (r : Env G) : forall f : AF, semA (alOf fanOps r) f = ((0 : Nat), fanA f)
  | .var _ => rfl
  | .neg f => sem_fan r f
  | .andG l => (gate_eq r _).trans (congrArg (fun p : Nat × Nat => ((0 : Nat), Nat.max p.1 p.2)) (semL_fan r l))
  | .orG l => (gate_eq r _).trans (congrArg (fun p : Nat × Nat => ((0 : Nat), Nat.max p.1 p.2)) (semL_fan r l))
  | .modG m l => (gate_eq (H := .nat :: G) (.cons (t := .nat) m r) _).trans
      (congrArg (fun p : Nat × Nat => ((0 : Nat), Nat.max p.1 p.2)) (semL_fan r l))
theorem semL_fan (r : Env G) : forall l : AFL, semL (alOf fanOps r) l = (lenL l, fanL l)
  | .nil => rfl
  | .cons f l => by
    have e := den_maxT (H := PN :: PN :: G) (.snd (.var .z)) (.snd (.var (.s .z)))
      (.cons (t := PN) (semA (alOf fanOps r) f) (.cons (t := PN) (semL (alOf fanOps r) l) r))
    refine (congrArg (Prod.mk (Nat.succ (semL (alOf fanOps r) l).1)) e).trans ?_
    have h3 : fcons (semL (alOf fanOps r) l) (semA (alOf fanOps r) f) = fcons (lenL l, fanL l) ((0 : Nat), fanA f) :=
      congr (congrArg fcons (semL_fan r l)) (sem_fan r f)
    exact h3
end

/-- the fan-in of the formula whose code is bits. -/
def fanT (bits : Tm G (.list .bool)) : Tm G .nat := .snd (hdT (.pair .zero .zero) (runT fanOps (toksT bits) .nil))

/-- **the fan-in of a formula from its bit code, by TL terms.** -/
theorem den_fanT (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) :
    den (fanT bits) r = fanA f := by
  show (den (hdT (.pair .zero .zero) (runT fanOps (toksT bits) .nil)) r).2 = fanA f
  rw [den_hd, den_runT, den_toks bits r f hb]
  refine (congrArg (fun L : List (Ty.D PN) => (lcase (den (Tm.pair (G := G) .zero .zero) r) (fun x _ => x) L).2)
    (run_tkA (alOf fanOps r) f [] [])).trans ?_
  exact congrArg Prod.snd (sem_fan r f)

end Found.Pnp3044

#print axioms Found.Pnp3044.gate_eq
#print axioms Found.Pnp3044.sem_fan
#print axioms Found.Pnp3044.semL_fan
#print axioms Found.Pnp3044.den_fanT
