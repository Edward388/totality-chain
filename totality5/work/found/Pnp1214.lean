/-
  T330 piece 1214. found/Pnp1214 -- nf and nf0 seen by the record check (route (a)-2, PNP_MAP note 91
  progress 21, step (v-3), fix A: a record is in a program exactly when its pc has an instruction and
  is below w (inP_iff); below |P'| + 2 both programs have an instruction (some_lt), give the same next
  pc for every outcome (next_nf), and have effects that the pass for any register other than K and c
  cannot tell apart (erel_nf)).

  some_lt, inP_iff, next_nf, erel_nf.
    * some_lt, inP_iff, next_nf, erel_nf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1213
import found.Pnp1212
import found.Pnp1129

namespace Found.Pnp1214

open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp961 (InP)
open Found.Pnp1193 (nf)
open Found.Pnp1213 (nf0)
open Found.Pnp1212 (ERel)

theorem some_lt : forall (Q : List IIns) (pc : Nat), pc < Q.length -> Exists fun i => inthI Q pc = some i
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | i :: _, 0, _ => ⟨i, rfl⟩
  | _ :: q, n + 1, h => some_lt q n (Nat.lt_of_succ_lt_succ h)

theorem inP_iff (lg : Nat -> Ev) (Q : List IIns) (w u : Nat) :
    InP lg Q w u <-> (Exists fun i => inthI Q (lg u).pc = some i) /\ (lg u).pc < w := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨p1, ins, p2, mm, e1, e2, _, e4⟩ := h
    refine ⟨⟨ins, ?_⟩, e4⟩
    rw [e2, e1]
    exact Found.Pnp969.inth_at p1 ins p2
  · obtain ⟨⟨i, hi⟩, hw⟩ := h
    obtain ⟨p1, p2, e1, e2⟩ := Found.Pnp961.inth_split Q _ i hi
    obtain ⟨k, ek⟩ := Found.Pnp1129.le_ex (Nat.le_of_lt hw)
    exact ⟨p1, i, p2, k, e1, e2.symm, ek, hw⟩

theorem next_nf (w K a c : Nat) (P' : List IIns) (pc : Nat) (o : Option Bool) (h : pc < P'.length + 2) :
    nextPc pc o (inthI (nf w K a c P') pc) = nextPc pc o (inthI (nf0 P') pc) := by
  cases pc with
  | zero => cases o with
    | none => rfl
    | some b => cases b <;> rfl
  | succ p =>
    cases p with
    | zero => cases o with
      | none => rfl
      | some b => cases b <;> rfl
    | succ n =>
      show nextPc _ o (inthI P' n) = nextPc _ o (inthI (P' ++ [IIns.base (.jmp 5)]) n)
      rw [Found.Pnp1213.inth_app_lt _ P' n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))]

theorem erel_nf (w K a c : Nat) (P' : List IIns) (pc r : Nat) (hK : Nat.beq K r = false) (hc : Nat.beq c r = false)
    (h : pc < P'.length + 2) :
    ERel r (Found.Pnp825.effOf (inthI (nf w K a c P') pc)) (Found.Pnp825.effOf (inthI (nf0 P') pc)) := by
  cases pc with
  | zero => exact Or.inr ⟨w, K, rfl, hK, rfl⟩
  | succ p =>
    cases p with
    | zero => exact Or.inr ⟨a, c, rfl, hc, rfl⟩
    | succ n =>
      refine Or.inl ?_
      show Found.Pnp825.effOf (inthI P' n) = Found.Pnp825.effOf (inthI (P' ++ [IIns.base (.jmp 5)]) n)
      rw [Found.Pnp1213.inth_app_lt _ P' n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))]

end Found.Pnp1214

#print axioms Found.Pnp1214.some_lt
#print axioms Found.Pnp1214.inP_iff
#print axioms Found.Pnp1214.next_nf
#print axioms Found.Pnp1214.erel_nf
