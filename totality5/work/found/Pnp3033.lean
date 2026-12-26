/-
  T330 piece 3033. found/Pnp3033 -- H67 route (i), MagU piece MU1c: one round of the uniform decider as a TL term.
  roundT y0 cands = aminT y0 (candT cands): from the candidates (answers, point) it keeps the one whose number of true
  threshold answers is least. The chosen pair is one of the counted candidates (round_mem) and its count is at most
  the count of every candidate (round_le), the two facts the round analysis of Pnp2636/2648 uses.
    * roundT, den_roundT, mem_mapC, round_mem, round_le.
  CIC dependence: none.
-/
import found.Pnp3030
namespace Found.Pnp3033
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2636 (amin amin_mem amin_le)
open Found.Pnp3028 (CT aminT den_aminT)
open Found.Pnp3030 (cntL mapC candT den_candT)

variable {G : List Ty} {T : Ty}

/-- one round: the candidate with the least count of true answers. -/
def roundT (y0 : Tm G (CT T)) (cands : Tm G (.list (.prod (.list .bool) T))) : Tm G (CT T) := aminT y0 (candT cands)

theorem den_roundT (y0 : Tm G (CT T)) (cands : Tm G (.list (.prod (.list .bool) T))) (r : Env G) :
    den (roundT y0 cands) r = amin (fun p : Nat × Ty.D T => p.1) (den y0 r) (mapC (den cands r)) := by
  show den (aminT y0 (candT cands)) r = _
  rw [den_aminT, den_candT]
  rfl

theorem mem_mapC {P : Type} (a : List Bool) (q : P) : forall l : List (List Bool × P),
    List.Mem (a, q) l -> List.Mem (cntL a, q) (mapC l)
  | _ :: _, .head _ => .head _
  | (_, _) :: l, .tail _ h => .tail _ (mem_mapC a q l h)

theorem mapC_ne {P : Type} : forall l : List (List Bool × P), l ≠ [] -> mapC l ≠ []
  | [], h => fun _ => h rfl
  | (_, _) :: _, _ => fun e => nomatch e

/-- **the chosen pair is a counted candidate.** -/
theorem round_mem (y0 : Tm G (CT T)) (cands : Tm G (.list (.prod (.list .bool) T))) (r : Env G)
    (h : den cands r ≠ []) : List.Mem (den (roundT y0 cands) r) (mapC (den cands r)) := by
  rw [den_roundT]
  exact amin_mem _ _ _ (mapC_ne _ h)

/-- **its count is least.** -/
theorem round_le (y0 : Tm G (CT T)) (cands : Tm G (.list (.prod (.list .bool) T))) (r : Env G)
    (a : List Bool) (q : Ty.D T) (h : List.Mem (a, q) (den cands r)) : Nat.le (den (roundT y0 cands) r).1 (cntL a) := by
  rw [den_roundT]
  exact amin_le (fun p : Nat × Ty.D T => p.1) (den y0 r) _ (cntL a, q) (mem_mapC a q _ h)

end Found.Pnp3033

#print axioms Found.Pnp3033.den_roundT
#print axioms Found.Pnp3033.mem_mapC
#print axioms Found.Pnp3033.mapC_ne
#print axioms Found.Pnp3033.round_mem
#print axioms Found.Pnp3033.round_le
