/-
  T330 piece 3042. found/Pnp3042 -- chain 3, step C3-7 s4 (TLA9a): the depth of a formula from its bit code by TL terms.
  window 4's model uses the depth dpA f (LmOf R (dpA f) in LD). dpOps is the depth algebra as TL terms: 0 for a
  variable, the same for a negation, one more for a gate, and the maximum for list cons (maxT, den_maxT: Nat.max as
  a comparison). Its meaning is the depth (sem_dp), so dpT bits = head of runT dpOps over the tokens of the bits means
  dpA f when the bits are encA f [] (den_dpT), exactly like the size szT of Pnp3031.
    * maxT, max_eq, den_maxT, dpOps, sem_dp, semL_dp, dpT, den_dpT.
  CIC dependence: none.
-/
import found.Pnp3031
namespace Found.Pnp3042
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (bleT den_ble)
open Found.Pnp2989 (hdT den_hd)
open Found.Pnp815 (AF AFL dpA dpL)
open Found.Pnp821 (encA)
open Found.Pnp3023 (tkA semA semL run_tkA)
open Found.Pnp3025 (Ops alOf runT den_runT)
open Found.Pnp3031 (toksT den_toks)

variable {G : List Ty}

/-- the larger of two numbers. -/
def maxT {H : List Ty} (a b : Tm H .nat) : Tm H .nat := .ite (bleT a b) b a

theorem max_eq (x y : Nat) : bite y x (Nat.ble x y) = Nat.max x y := by
  show bite y x (Nat.ble x y) = (if x ≤ y then y else x)
  cases Nat.decLe x y with
  | isTrue h => rw [Nat.ble_eq_true_of_le h]; rfl
  | isFalse h =>
    cases e : Nat.ble x y with
    | true => exact absurd (Nat.le_of_ble_eq_true e) h
    | false => rfl

theorem den_maxT {H : List Ty} (a b : Tm H .nat) (r : Env H) : den (maxT a b) r = Nat.max (den a r) (den b r) := by
  show bite (den b r) (den a r) (den (bleT a b) r) = _
  rw [den_ble]
  exact max_eq _ _

/-- the depth algebra as TL terms. -/
def dpOps : Ops G .nat :=
  { opVar := .zero, opNeg := .var .z, opAnd := .succ (.var .z), opOr := .succ (.var .z),
    opMod := .succ (.var .z), opNil := .zero, opCons := maxT (.var .z) (.var (.s .z)), opDflt := .zero }

mutual
theorem sem_dp (r : Env G) : forall f : AF, semA (alOf dpOps r) f = dpA f
  | .var _ => rfl
  | .neg f => sem_dp r f
  | .andG l => congrArg Nat.succ (semL_dp r l)
  | .orG l => congrArg Nat.succ (semL_dp r l)
  | .modG _ l => congrArg Nat.succ (semL_dp r l)
theorem semL_dp (r : Env G) : forall l : AFL, semL (alOf dpOps r) l = dpL l
  | .nil => rfl
  | .cons f l => (den_maxT (H := .nat :: .nat :: G) (.var .z) (.var (.s .z))
      (.cons (t := .nat) (semA (alOf dpOps r) f) (.cons (t := .nat) (semL (alOf dpOps r) l) r))).trans
      (congr (congrArg Nat.max (sem_dp r f)) (semL_dp r l))
end

/-- the depth of the formula whose code is bits. -/
def dpT (bits : Tm G (.list .bool)) : Tm G .nat := hdT .zero (runT dpOps (toksT bits) .nil)

/-- **the depth of a formula from its bit code, by TL terms.** -/
theorem den_dpT (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) :
    den (dpT bits) r = dpA f := by
  rw [dpT, den_hd, den_runT, den_toks bits r f hb]
  refine (congrArg (fun L : List (Ty.D .nat) => lcase (den (Tm.zero (G := G)) r) (fun x _ => x) L)
    (run_tkA (alOf dpOps r) f [] [])).trans ?_
  exact sem_dp r f

end Found.Pnp3042

#print axioms Found.Pnp3042.max_eq
#print axioms Found.Pnp3042.den_maxT
#print axioms Found.Pnp3042.sem_dp
#print axioms Found.Pnp3042.semL_dp
#print axioms Found.Pnp3042.den_dpT
