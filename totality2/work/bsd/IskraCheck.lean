/-
  bsd/IskraCheck.lean — T39 cycle 117: Iskra's family checked by Monsky's matrix (three primes).

  Iskra (1996): n = p₁⋯p_k with every pᵢ ≡ 3 (mod 8) and (p_j | p_i) = −1 for i < j is not congruent. For the
  30 smallest such products of three primes < 200 (n = 2739 = 3·11·83, …), the Monsky matrix has full rank
  (s₂(n) = 0), computed by rfl from the given prime factors — with Monsky's theorem (cited): rank 0, Ш[2] = 0.
-/
import bsd.MonskyCheck

namespace IskraCheck
open MonskyCheck

def monskyP (ps : List Nat) (even : Bool) : List (List Nat) :=
  let k := ps.length
  let idx := List.range k
  let A := idx.map (fun i => idx.map (fun j =>
    if i = j then (idx.foldl (fun s j' => if j' = i then s else s + nonres (natAt ps j' 1) (natAt ps i 1)) 0) % 2
    else nonres (natAt ps j 1) (natAt ps i 1)))
  let D := fun (u : Nat) => idx.map (fun i => idx.map (fun j => if i = j then nonres u (natAt ps i 1) else 0))
  let add := fun (X Y : List (List Nat)) => (X.zip Y).map (fun (r, s) => xorRow r s)
  let T := fun (X : List (List Nat)) => idx.map (fun j => idx.map (fun i => bitAt (rowAt X i) j))
  let D2 := D 2
  let Dm2 := D ((ps.foldl (fun s p => s * p) 1) * 4 - 2)
  let Dm1 := D ((ps.foldl (fun s p => s * p) 1) * 4 - 1)
  if even then
    ((D2.zip (add A D2)).map (fun (r, s) => r ++ s)) ++ (((add (T A) D2).zip Dm1).map (fun (r, s) => r ++ s))
  else
    (((add A D2).zip D2).map (fun (r, s) => r ++ s)) ++ ((D2.zip (add A Dm2)).map (fun (r, s) => r ++ s))


def s2P (ps : List Nat) : Nat := 2 * ps.length - rankF2 (4 * ps.length + 2) (monskyP ps false) 0

/-- the primes ≡ 3 mod 8 and the pairwise Legendre condition, checked -/
def iskraOK (ps : List Nat) : Bool :=
  ps.all (fun p => isPrime p && Nat.beq (p % 8) 3) &&
  (List.range ps.length).all (fun i => (List.range ps.length).all (fun j =>
    !(Nat.blt i j) || Nat.beq (nonres (natAt ps j 1) (natAt ps i 1)) 1))

def triples : List (List Nat) := [[3, 11, 83], [3, 11, 107], [3, 11, 131], [3, 59, 83], [11, 19, 107], [3, 59, 131], [3, 83, 107], [3, 59, 179], [3, 107, 131], [3, 83, 179], [3, 107, 179], [11, 43, 131], [19, 59, 67], [11, 83, 107], [11, 83, 139], [11, 107, 131], [11, 107, 139], [11, 131, 139], [19, 59, 179], [19, 67, 179], [19, 107, 179], [59, 67, 179], [59, 83, 179], [43, 131, 163], [83, 107, 139], [83, 107, 179], [67, 139, 179], [107, 131, 139], [83, 139, 179], [107, 139, 179]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iskra3 : triples.all (fun ps => iskraOK ps && Nat.beq (s2P ps) 0) = true := rfl

end IskraCheck

#print axioms IskraCheck.iskra3
