/-
  lib/acc/AccReadOff.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, Beigel–Tarui): reading the
  number of true gates off a sum of gate polynomials. If each value is v_i = b_i + t_i·M (b_i ∈ {0, 1}), the sum is
  (number of true b_i) + T·M, and when that number is below M it is the only residue in [0, M) of the sum.
    sumV, sumB, sumT   Σ v_i, Σ b_i (as a natural number), Σ t_i
    sum_split          (∀ i, v_i = b_i + t_i M)  ⇒  Σ v = Σ b + (Σ t) M
    res_unique         0 ≤ B, B' < M, B + T M = B' + T' M  ⇒  B = B'   (natural numbers B, B', integers T, T')
    read_off           the count is the unique such B
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFermatInd
import lib.IntRing

namespace LibAccReadOff
open LibInt LibAccFermatInd

/-- a gate value: (0/1 value, integer multiple of M, the value). -/
structure GV where
  b : Bool
  t : Int
  v : Int

def sumV : List GV → Int
  | [] => 0
  | g :: l => g.v + sumV l

def sumB : List GV → Nat
  | [] => 0
  | g :: l => bI g.b + sumB l

def sumT : List GV → Int
  | [] => 0
  | g :: l => g.t + sumT l

def Ok (M : Int) : List GV → Prop
  | [] => True
  | g :: l => g.v = Int.ofNat (bI g.b) + g.t * M ∧ Ok M l

/-- **Σ v = Σ b + (Σ t)·M.** -/
theorem sum_split (M : Int) : ∀ l : List GV, Ok M l → sumV l = Int.ofNat (sumB l) + sumT l * M
  | [], _ => by show (0 : Int) = 0 + 0 * M; lib_int
  | g :: l, h => by
    show g.v + sumV l = Int.ofNat (bI g.b + sumB l) + (g.t + sumT l) * M
    rw [h.1, sum_split M l h.2]
    show _ = Int.ofNat (bI g.b) + Int.ofNat (sumB l) + (g.t + sumT l) * M
    generalize Int.ofNat (bI g.b) = a; generalize Int.ofNat (sumB l) = c; generalize g.t = x; generalize sumT l = y; lib_int

/-- an integer strictly between −M and M that is a multiple of M is 0 (natural-number form). -/
theorem mul_small {B B' m : Nat} (hB : B < m) (hB' : B' < m) :
    ∀ D : Int, Int.ofNat B = Int.ofNat B' + D * Int.ofNat m → B = B'
  | Int.ofNat 0, h => by
    have : Int.ofNat B = Int.ofNat B' := h.trans (by show _ + 0 * _ = _; generalize Int.ofNat B' = a; generalize Int.ofNat m = c; lib_int)
    exact Int.ofNat.inj this
  | Int.ofNat (d + 1), h => by
    have e : Int.ofNat B = Int.ofNat (B' + (d + 1) * m) := h.trans rfl
    have e' := Int.ofNat.inj e
    have : m ≤ B := by
      rw [e', show (d + 1) * m = d * m + m by lib_nat]
      exact Nat.le_trans (Nat.le_add_left m (d * m)) (Nat.le_add_left _ B')
    exact absurd (Nat.lt_of_lt_of_le hB this) (Nat.lt_irrefl B)
  | Int.negSucc d, h => by
    have e : Int.ofNat B' = Int.ofNat (B + (d + 1) * m) := by
      show Int.ofNat B' = Int.ofNat B + Int.ofNat (d + 1) * Int.ofNat m
      rw [h]; show _ = Int.ofNat B' + -(Int.ofNat (d + 1)) * Int.ofNat m + Int.ofNat (d + 1) * Int.ofNat m
      generalize Int.ofNat B' = a; generalize Int.ofNat (d + 1) = c; generalize Int.ofNat m = x; lib_int
    have e' := Int.ofNat.inj e
    have : m ≤ B' := by
      rw [e', show (d + 1) * m = d * m + m by lib_nat]
      exact Nat.le_trans (Nat.le_add_left m (d * m)) (Nat.le_add_left _ B)
    exact absurd (Nat.lt_of_lt_of_le hB' this) (Nat.lt_irrefl B')

/-- **Uniqueness of the residue below M.** -/
theorem res_unique {B B' m : Nat} (hB : B < m) (hB' : B' < m) (T T' : Int)
    (h : Int.ofNat B + T * Int.ofNat m = Int.ofNat B' + T' * Int.ofNat m) : B = B' :=
  mul_small hB hB' (T' - T) (by
    have : Int.ofNat B = Int.ofNat B + T * Int.ofNat m - T * Int.ofNat m := by
      generalize Int.ofNat B = a; generalize T * Int.ofNat m = c; lib_int
    rw [this, h]; generalize Int.ofNat B' = a; generalize Int.ofNat m = c; lib_int)

/-- **Read-off.** If the count of true gates is below M, it is the unique B < M with Σ v = B + T·M. -/
theorem read_off {m : Nat} (l : List GV) (hl : Ok (Int.ofNat m) l) (hs : sumB l < m) (B : Nat) (hB : B < m) (T : Int)
    (h : sumV l = Int.ofNat B + T * Int.ofNat m) : B = sumB l :=
  res_unique hB hs T (sumT l) (h.symm.trans (sum_split _ l hl))

end LibAccReadOff

#print axioms LibAccReadOff.GV
#print axioms LibAccReadOff.sumV
#print axioms LibAccReadOff.sumB
#print axioms LibAccReadOff.sumT
#print axioms LibAccReadOff.Ok
#print axioms LibAccReadOff.sum_split
#print axioms LibAccReadOff.mul_small
#print axioms LibAccReadOff.res_unique
#print axioms LibAccReadOff.read_off
