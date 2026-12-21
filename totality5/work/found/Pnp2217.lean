/-
  T330 piece 2217. found/Pnp2217 -- the gap form of a probabilistically checkable proof, as the
  interface between window 4 (algebraic tests) and window 5 (machine tableau, local checks) for the
  gap reduction of the 4th cell.

  PcpGap L Q m M: on a yes instance z some proof pi of length 2^(m |z|) is accepted by Q z r pi for every
  random string r of length M |z|; on a no instance every proof of that length is accepted by at most
  half of the random strings (count over allBits (M |z|), Owf1.count). QLocal Q qpos dec: Q reads only
  the proof positions qpos z r (nthB: the bit at a position, false past the end). PcpGap alone is
  trivially met by Q z r pi := L z (pcp_trivial: no randomness, no proof read); the content of the
  interface is that Q is local with few positions and computed fast, which the users state with
  QLocal and the time of dec.
    * nthB, QLocal, PcpGap, pcp_trivial.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2216

namespace Found.Pnp2217

set_option autoImplicit false

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)

/-- The bit of pi at position i (false past the end). -/
def nthB : List Bool -> Nat -> Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, i + 1 => nthB l i

/-- Q reads only the positions qpos z r of the proof. -/
def QLocal (Q : List Bool -> List Bool -> List Bool -> Bool) (qpos : List Bool -> List Bool -> List Nat)
    (dec : List Bool -> List Bool -> List Bool -> Bool) : Prop :=
  forall z r pi, Q z r pi = dec z r ((qpos z r).map (fun i => nthB pi i))

/-- The gap form: yes instances have a proof accepted by every random string, no instances have every
proof accepted by at most half of them. -/
def PcpGap (L : List Bool -> Bool) (Q : List Bool -> List Bool -> List Bool -> Bool) (m M : Nat -> Nat) : Prop :=
  forall z, (L z = true -> Exists fun pi : List Bool => pi.length = pow2 (m z.length) /\
      forall r : List Bool, r.length = M z.length -> Q z r pi = true) /\
    (L z = false -> forall pi : List Bool, pi.length = pow2 (m z.length) ->
      2 * count (fun r => Q z r pi) (allBits (M z.length)) <= pow2 (M z.length))

theorem rep_len : forall n : Nat, (List.replicate n false).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (rep_len n)

/-- Without locality the gap form is trivial: the verifier that ignores the proof and the random string. -/
theorem pcp_trivial (L : List Bool -> Bool) (m : Nat -> Nat) :
    PcpGap L (fun z _ _ => L z) m (fun _ => 0) := fun z =>
  And.intro
    (fun h => Exists.intro (List.replicate (pow2 (m z.length)) false)
      (And.intro (rep_len _) (fun _ _ => h)))
    (fun h _ _ => by
      show 2 * count (fun _ => L z) [[]] <= 1
      rw [h]
      exact Nat.zero_le 1)

end Found.Pnp2217

#print axioms Found.Pnp2217.nthB
#print axioms Found.Pnp2217.QLocal
#print axioms Found.Pnp2217.PcpGap
#print axioms Found.Pnp2217.rep_len
#print axioms Found.Pnp2217.pcp_trivial
