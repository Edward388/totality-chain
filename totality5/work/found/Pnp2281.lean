/-
  T330 piece 2281. found/Pnp2281 -- a verifier that depends only on listed positions is local.

  lk ps bs i is the bit paired with the first occurrence of i in ps. Reading the bits of a string at the
  positions ps and looking up position i in ps gives the bit of the string at i (lk_map). scatter ps bs is
  the string of length maxN ps + 1 (maxN = the sum of the positions, a bound for each of them) whose bit i is lk ps bs i (nth_scatter). So if Q z r pi depends only on
  the bits of pi at the positions qpos z r, then Q is local in the sense of QLocal, with the decision
  function that scatters the read bits into a string and runs Q on it (qlocal_of_agree).
    * beq_self, lk, lk_map, maxN, le_maxN, nth_posR_map, scatter, nth_scatter, qlocal_of_agree.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2280

namespace Found.Pnp2281

set_option autoImplicit false

open Found.Pnp2217 (nthB QLocal)
open Found.Pnp2278 (posR)

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

/-- The bit paired with the first occurrence of i. -/
def lk : List Nat -> List Bool -> Nat -> Bool
  | [], _, _ => false
  | _ :: _, [], _ => false
  | p :: ps, b :: bs, i => match Nat.beq p i with
    | true => b
    | false => lk ps bs i

theorem lk_map (pi : List Bool) (i : Nat) : forall ps : List Nat, i ∈ ps -> lk ps (ps.map (nthB pi)) i = nthB pi i
  | p :: ps, h => by
    show (match Nat.beq p i with | true => nthB pi p | false => lk ps (ps.map (nthB pi)) i) = nthB pi i
    cases e : Nat.beq p i with
    | true => rw [Nat.eq_of_beq_eq_true e]
    | false =>
      cases h with
      | head =>
        rw [beq_self] at e
        cases e
      | tail _ t => exact lk_map pi i ps t

def maxN : List Nat -> Nat
  | [] => 0
  | p :: ps => p + maxN ps

theorem le_maxN (i : Nat) : forall ps : List Nat, i ∈ ps -> i <= maxN ps
  | _ :: _, List.Mem.head _ => Nat.le_add_right _ _
  | _ :: ps, List.Mem.tail _ h => Nat.le_trans (le_maxN i ps h) (Nat.le_add_left _ _)

theorem nth_posR_map (g : Nat -> Bool) : forall (n p i : Nat), i < n -> nthB ((posR p n).map g) i = g (p + i)
  | 0, _, _, h => nomatch h
  | _ + 1, p, 0, _ => rfl
  | n + 1, p, i + 1, h => by
    show nthB ((posR (p + 1) n).map g) i = g (p + (i + 1))
    rw [nth_posR_map g n (p + 1) i (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm, Nat.add_assoc]

/-- The string whose bit i is the bit paired with i, for i up to the largest listed position. -/
def scatter (ps : List Nat) (bs : List Bool) : List Bool := (posR 0 (maxN ps + 1)).map (lk ps bs)

theorem nth_scatter (ps : List Nat) (bs : List Bool) (i : Nat) (hi : i ∈ ps) : nthB (scatter ps bs) i = lk ps bs i := by
  show nthB ((posR 0 (maxN ps + 1)).map (lk ps bs)) i = lk ps bs i
  rw [nth_posR_map (lk ps bs) (maxN ps + 1) 0 i (Nat.lt_succ_of_le (le_maxN i ps hi)), Nat.zero_add]

/-- A verifier that depends only on the bits at the listed positions is local. -/
theorem qlocal_of_agree (Q : List Bool -> List Bool -> List Bool -> Bool) (qpos : List Bool -> List Bool -> List Nat)
    (hQ : forall z r pi pi', (forall i, i ∈ qpos z r -> nthB pi i = nthB pi' i) -> Q z r pi = Q z r pi') :
    QLocal Q qpos (fun z r bs => Q z r (scatter (qpos z r) bs)) := by
  intro z r pi
  refine hQ z r pi _ (fun i hi => ?_)
  rw [nth_scatter _ _ i hi, lk_map pi i _ hi]

end Found.Pnp2281

#print axioms Found.Pnp2281.beq_self
#print axioms Found.Pnp2281.lk
#print axioms Found.Pnp2281.lk_map
#print axioms Found.Pnp2281.maxN
#print axioms Found.Pnp2281.le_maxN
#print axioms Found.Pnp2281.nth_posR_map
#print axioms Found.Pnp2281.scatter
#print axioms Found.Pnp2281.nth_scatter
#print axioms Found.Pnp2281.qlocal_of_agree
