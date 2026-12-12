/-
  bsd/MonskyFast.lean — T39: Monsky's 2-Selmer matrix (as in bsd/MonskyCheck) with the odd prime factors found by
  trial division up to √m, so that the rfl evaluation of s₂(n) costs O(√n) list steps instead of O(n)
  (MonskyCheck.oddPrimes scans List.range (m + 1) and tests each divisor with List.range p; for n near 2.4·10⁵ the
  elaborator ran out of recursion depth and memory). For odd squarefree m, oddPrimesF m is the increasing list of
  the prime factors of m, the same list as MonskyCheck.oddPrimes m; the matrix and the F₂-elimination are those of
  MonskyCheck (powmod, nonres, xorRow, bitAt, takePiv, rankF2, rowAt, natAt are reused).
    oddPrimesF   prime factors of an odd m by trial division (d = 3, 5, 7, …, while d² ≤ m)
    monskyF, s2F the matrix and s₂(n) = 2k − rank with these factors
  Lean 4 core plus bsd/MonskyCheck.
-/
import bsd.MonskyCheck

namespace MonskyFast
open MonskyCheck

/-- Prime factors of the odd number m ≥ 1, trial divisors d, d + 2, … (fuel bounds the steps). -/
def factAux : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, m, d =>
    if Nat.ble m 1 then []
    else if Nat.blt m (d * d) then [m]
    else if Nat.beq (m % d) 0 then d :: factAux f (m / d) d
    else factAux f m (d + 2)

/-- The odd prime factors of m (m odd and squarefree in every use), increasing. -/
def oddPrimesF (m : Nat) : List Nat := factAux (m + 2) m 3

def monskyF (n : Nat) : List (List Nat) :=
  let even := Nat.beq (n % 2) 0
  let m := if even then n / 2 else n
  let ps := oddPrimesF m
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

def s2F (n : Nat) : Nat :=
  let M := monskyF n
  2 * (oddPrimesF (if Nat.beq (n % 2) 0 then n / 2 else n)).length - rankF2 (2 * M.length + 2) M 0

example : oddPrimesF 105 = [3, 5, 7] := rfl
set_option maxRecDepth 100000 in
example : oddPrimesF 1155 = oddPrimes 1155 := rfl
set_option maxRecDepth 100000 in
example : [5, 6, 7, 13, 14, 17, 34, 41, 105, 138, 194].map s2F = [5, 6, 7, 13, 14, 17, 34, 41, 105, 138, 194].map s2 := rfl

end MonskyFast

#print axioms MonskyFast.s2F
