/-
  lib/acc/AccMagLinSize.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, q4 → general n): the open goal
  lin_size as an exact statement, and the range where it already holds. A depth-2 circuit has bottom gates S_1 … S_m
  (variable lists) with a gate function gate : Nat → Nat applied to the count |x ∩ S_i|, and a top function top applied
  to the sum of the gate outputs (MOD_q∘MOD_p: gate c = [c mod p ≠ 0], top v = [v mod q = 0]); its size is
  s = m + Σ|S_i| + 1. A SYM∘AND circuit is a list Ts of AND terms with a top function F of the number of true terms.
    andCnt, cSize, topVal, LinSize C gate top      the statement: size ≤ C·s for every n and every bottom list (OPEN)
    andCnt_singles     single-variable terms count exactly like tcount
    bin_len            the binary circuit of AccMagSymBin has 2^n − 1 terms
    lin_big            LinSize holds with C = 1 for every circuit whose s + 1 ≥ 2^n (binary circuit, sym_bin)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagSymBin

namespace LibAccMagLinSize
open LibMod LibAccMagSymWt LibAccMagSymBin

/-- all variables of T are true. -/
def allT (x : Nat → Bool) : List Nat → Bool
  | [] => true
  | j :: T => x j && allT x T

/-- number of true AND terms. -/
def andCnt (x : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | T :: Ts => andCnt x Ts + (if allT x T = true then 1 else 0)

def sumGates (gate : Nat → Nat) (x : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | S :: Ss => sumGates gate x Ss + gate (tcount x S)

def topVal (gate : Nat → Nat) (top : Nat → Bool) (Ss : List (List Nat)) (x : Nat → Bool) : Bool :=
  top (sumGates gate x Ss)

/-- s = m + Σ|S_i| + 1. -/
def cSize : List (List Nat) → Nat
  | [] => 1
  | S :: Ss => cSize Ss + len S + 1

def VarsLt (n : Nat) : List (List Nat) → Prop
  | [] => True
  | S :: Ss => (∀ j, j ∈ S → j < n) ∧ VarsLt n Ss

/-- **lin_size (open goal)**: every depth-2 circuit has a SYM∘AND circuit with at most C·s terms. -/
def LinSize (C : Nat) (gate : Nat → Nat) (top : Nat → Bool) : Prop :=
  ∀ (n : Nat) (Ss : List (List Nat)), VarsLt n Ss →
    ∃ (Ts : List (List Nat)) (F : Nat → Bool), lenL Ts ≤ C * cSize Ss ∧
      ∀ x : Nat → Bool, topVal gate top Ss x = F (andCnt x Ts)

/-- the singleton terms of a variable list. -/
def sing : List Nat → List (List Nat)
  | [] => []
  | j :: L => [j] :: sing L

theorem andCnt_singles (x : Nat → Bool) : ∀ L, andCnt x (sing L) = tcount x L
  | [] => rfl
  | j :: L => by
    show andCnt x (sing L) + (if (x j && true) = true then 1 else 0) = tcount x L + (if x j = true then 1 else 0)
    rw [andCnt_singles x L, Bool.and_true]

theorem lenL_sing : ∀ L, lenL (sing L) = len L
  | [] => rfl
  | _ :: L => congrArg (· + 1) (lenL_sing L)

def ones : Nat → List Nat
  | 0 => []
  | n + 1 => 1 :: ones n

theorem lens_map : ∀ Ss : List (List Nat), lens (Ss.map (fun S => S.map (· + 1))) = lens Ss
  | [] => rfl
  | S :: Ss => by
    show len (S.map (· + 1)) :: lens (Ss.map (fun S => S.map (· + 1))) = len S :: lens Ss
    rw [lens_map Ss, ← small_map.lenmap S]

theorem lens_singles : ∀ n, lens (singles n) = ones n
  | 0 => rfl
  | n + 1 => by
    show len [0] :: lens ((singles n).map (fun S => S.map (· + 1))) = 1 :: ones n
    rw [lens_map, lens_singles n]; rfl

theorem enc_ones : ∀ n, enc 2 (ones n) + 1 = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show 2 * enc 2 (ones n) + 1 + 1 = 2 ^ n * 2
    rw [← enc_ones n]; generalize enc 2 (ones n) = a; lib_nat

/-- **The binary circuit has 2^n − 1 terms.** -/
theorem bin_len (n : Nat) : len (terms 2 (singles n)) + 1 = 2 ^ n := by
  rw [terms_len, lens_singles]; exact enc_ones n

/-- the value of the circuit depends only on the first n variables. -/
theorem sumGates_congr (gate : Nat → Nat) (n : Nat) (x y : Nat → Bool) (h : ∀ j, j < n → x j = y j) :
    ∀ Ss, VarsLt n Ss → sumGates gate x Ss = sumGates gate y Ss
  | [], _ => rfl
  | S :: Ss, hv => by
    show sumGates gate x Ss + gate (tcount x S) = sumGates gate y Ss + gate (tcount y S)
    rw [sumGates_congr gate n x y h Ss hv.2, tc S hv.1]
where
  tc : ∀ S : List Nat, (∀ j, j ∈ S → j < n) → tcount x S = tcount y S
    | [], _ => rfl
    | j :: S, hj => by
      show tcount x S + _ = tcount y S + _
      rw [tc S (fun i hi => hj i (List.Mem.tail _ hi)), h j (hj j (List.Mem.head _))]

/-- **lin_size holds (C = 1) for every circuit with s + 1 ≥ 2^n.** -/
theorem lin_big (gate : Nat → Nat) (top : Nat → Bool) (n : Nat) (Ss : List (List Nat)) (hv : VarsLt n Ss)
    (hs : 2 ^ n ≤ cSize Ss + 1) :
    ∃ (Ts : List (List Nat)) (F : Nat → Bool), lenL Ts ≤ 1 * cSize Ss ∧
      ∀ x : Nat → Bool, topVal gate top Ss x = F (andCnt x Ts) := by
  refine ⟨sing (terms 2 (singles n)), fun v => topVal gate top Ss (unbits (dec 2 n v)), ?_, ?_⟩
  · rw [lenL_sing, Nat.one_mul]
    have h := bin_len n
    have h2 : len (terms 2 (singles n)) + 1 ≤ cSize Ss + 1 := Eq.subst (motive := fun v => v ≤ cSize Ss + 1) h.symm hs
    exact Nat.le_of_succ_le_succ h2
  · intro x
    rw [andCnt_singles]
    exact sym_bin n (topVal gate top Ss) (fun x y h => congrArg top (sumGates_congr gate n x y h Ss hv)) x

end LibAccMagLinSize

#print axioms LibAccMagLinSize.andCnt_singles
#print axioms LibAccMagLinSize.lenL_sing
#print axioms LibAccMagLinSize.lens_map
#print axioms LibAccMagLinSize.lens_singles
#print axioms LibAccMagLinSize.enc_ones
#print axioms LibAccMagLinSize.bin_len
#print axioms LibAccMagLinSize.sumGates_congr
#print axioms LibAccMagLinSize.lin_big
