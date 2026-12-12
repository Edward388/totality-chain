/-
  hodge/StdAll.lean — T41 cycle 85: every Aoki–Shioda standard character is Hodge, for every m ≤ 40.

  Lean 4 core plus hodge/FermatGens (hodgeB) and hodge/Fermat25Std (std). For 2 ≤ m ≤ 40, every d ∣ m with
  d + 1 even, and every a with no zero entry in
      std(m, d, a) = (a, a + m/d, …, a + (d−1)m/d, −da),
  std(m, d, a) satisfies the Hodge condition Σ_i ⟨t·c_i⟩ = (d+1)m/2 for every unit t (rfl).
  The general statement (all m) is the character half of Aoki–Shioda; their cycle half is cited.
-/
import hodge.Fermat25Std

namespace StdAll
open FermatGens Fermat25Std

def gcdF : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, b => if b = 0 then a else gcdF f b (a % b)

def units (m : Nat) : List Nat := (List.range m).filter (fun t => Nat.beq (gcdF (m + 1) m t) 1)

def okStd (m : Nat) : Bool :=
  (List.range (m + 1)).all (fun d =>
    !(Nat.blt 1 d && Nat.beq (m % d) 0 && Nat.beq ((d + 1) % 2) 0) ||
    (List.range m).all (fun a =>
      let c := std m d a
      (c.any (fun x => Nat.beq x 0)) || hodgeB m (units m) c))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem std_hodge_le40 : (List.range 41).all (fun m => !(Nat.blt 1 m) || okStd m) = true := rfl

end StdAll

#print axioms StdAll.std_hodge_le40
