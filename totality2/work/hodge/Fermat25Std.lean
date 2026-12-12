/-
  hodge/Fermat25Std.lean — T41 cycle 73: the four characters of X_25^4 that the inductive structure does not
  reach are exactly the Aoki–Shioda standard characters of step m/d = 5 (d = 5):
      std(a) = (a, a + 5, a + 10, a + 15, a + 20, −5a)   (a = 1, 2, 3, 4)
  They are Hodge (hodgeB, rfl), and std(a) for a = 1..4 is the list of unreached characters found by
  hodge_reach.py (NUMERIC_HODGE_REACH.jsonl). Standard characters are algebraic by Aoki–Shioda (cited):
  with them as an extra base, X_25^4 is covered.
-/
import hodge.FermatGens

namespace Fermat25Std
open FermatGens

def U25 : List Nat := [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24]

def std (m d a : Nat) : List Nat :=
  ((List.range d).map (fun k => (a + k * (m / d)) % m)) ++ [(m * m - d * a) % m]

theorem std_list : [1, 2, 3, 4].map (std 25 5) =
    [[1, 6, 11, 16, 21, 20], [2, 7, 12, 17, 22, 15], [3, 8, 13, 18, 23, 10], [4, 9, 14, 19, 24, 5]] := rfl

theorem std_hodge : ([1, 2, 3, 4].map (std 25 5)).all (hodgeB 25 U25) = true := rfl

/-- Every unit multiple of a standard character is standard: the orbit is closed (t · std(1) for t in U). -/
theorem std_orbit : U25.all (fun t => [1, 2, 3, 4].any (fun a =>
    FermatGens.sub ((std 25 5 1).map (fun x => (t * x) % 25)) (std 25 5 a) == some [])) = true := rfl

end Fermat25Std

#print axioms Fermat25Std.std_list
#print axioms Fermat25Std.std_hodge
#print axioms Fermat25Std.std_orbit
