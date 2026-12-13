/-
  T330 piece 1186. found/Pnp1186 -- a chain of copies (route (a)-2, PNP_MAP note 91 progress 14,
  step (s4b): DupChain q o a c t m puts the copy block of Pnp850 from a into t (m - 1) at o, then
  into t (m - 2) at o + 7, and so on; from a = d ones and c empty the run reaches o + 7 m within
  m (7 d + 2) steps with d ones pushed on each t i (i < m), a again d ones, c empty and the other
  registers kept; this fills the level registers of the nested loops with copies of Z).

  DupChain, chain_run.
    * DupChain; e_steps, e_pc, chain_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp850

namespace Found.Pnp1186

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp850 (DupAt dup_run)

def DupChain (q : List IIns) (a c : Nat) (t : Nat -> Nat) : Nat -> Nat -> Prop
  | _, 0 => True
  | o, m + 1 => DupAt q o a (t m) c /\ DupChain q a c t (o + 7) m

theorem e_steps (m k : Nat) : k + m * k = (m + 1) * k := by
  rw [Nat.succ_mul, Nat.add_comm]

theorem e_pc (o m : Nat) : o + 7 + 7 * m = o + 7 * (m + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 7 (7 * m)]
  rfl

theorem chain_run (xs : List (List Bool)) (q : List IIns) (a c : Nat) (t : Nat -> Nat) (d : Nat)
    (hac : Nat.beq a c = false) : forall (m o : Nat), DupChain q a c t o m ->
    (forall i, i < m -> Nat.beq a (t i) = false /\ Nat.beq (t i) c = false) ->
    (forall i j, i < j -> j < m -> Nat.beq (t i) (t j) = false) ->
    forall (x : Nat -> List Bool), x a = trs d -> x c = [] ->
    Exists fun y => IRuns xs q (m * (7 * d + 2)) o x (o + 7 * m) y /\ y a = trs d /\ y c = [] /\
      (forall i, i < m -> y (t i) = trs d ++ x (t i)) /\
      (forall r, Nat.beq r a = false -> Nat.beq r c = false -> (forall i, i < m -> Nat.beq r (t i) = false) -> y r = x r)
  | 0, o, _, _, _, x, ha, hc => ⟨x, by rw [Nat.zero_mul]; exact ⟨rfl, fun _ => rfl⟩, ha, hc, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ => rfl⟩
  | m + 1, o, h, hd, hp, x, ha, hc => by
    have dm := hd m (Nat.lt_succ_self m)
    obtain ⟨y1, R1, a1, b1, c1, k1⟩ := dup_run xs q o a (t m) c h.1 dm.1 hac dm.2 d x ha hc
    obtain ⟨y, R2, a2, c2, b2, k2⟩ := chain_run xs q a c t d hac m (o + 7) h.2
      (fun i hi => hd i (Nat.lt_succ_of_lt hi)) (fun i j hij hj => hp i j hij (Nat.lt_succ_of_lt hj)) y1 a1 c1
    have kt : forall i, i < m -> Nat.beq (t m) (t i) = false := fun i hi => beq_symm _ _ (hp i m hi (Nat.lt_succ_self m))
    refine ⟨y, ?_, a2, c2, ?_, ?_⟩
    · rw [<- e_steps, <- e_pc]
      exact iruns_seq xs q _ _ o (o + 7) (o + 7 + 7 * m) x y1 y R1 R2
    · intro i hi
      cases Nat.lt_or_ge i m with
      | inl lt =>
        have di := hd i (Nat.lt_succ_of_lt lt)
        rw [b2 i lt, k1 (t i) (beq_symm _ _ di.1) (beq_symm _ _ (kt i lt)) di.2]
      | inr ge =>
        have e : i = m := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
        rw [e, k2 (t m) (beq_symm _ _ dm.1) dm.2 kt, b1]
    · intro r ra rc rt
      rw [k2 r ra rc (fun i hi => rt i (Nat.lt_succ_of_lt hi))]
      exact k1 r ra (rt m (Nat.lt_succ_self m)) rc

end Found.Pnp1186

#print axioms Found.Pnp1186.e_steps
#print axioms Found.Pnp1186.e_pc
#print axioms Found.Pnp1186.chain_run
