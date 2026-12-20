/-
  lib/acc/AccFieldBits.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, C2b): the field tables of
  AccFieldTable as one Bool line, in the form 5 asked for (2026-12-19 16:53): codes are W-bit little-endian words
  (bitsW, the halving form of found/Pnp1385.bitsW), a table is the row-major concatenation of its cells, and a lookup
  reads W bits at position c·W.
    bitsW W v, valW        val_bits: v < 2^W ⇒ valW (bitsW W v) = v;  len_bits: |bitsW W v| = W
    flatL W h s n          the words of h s, …, h (s + n − 1) one after another
    readW W l c            the value of the W bits at c·W;  read_flat: c < n, all h < 2^W ⇒ readW W (flatL W h s n) c = h (s + c)
    mulLine/addLine F W    the N × N tables of mulI/addI (N = |els|); mul_read/add_read: entry i·N + j is mulI/addI i j
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCost

namespace LibAccFieldBits
open LibMod LibKumTower LibAccFieldTable

/-- the bit of a remainder. -/
def bitN : Bool → Nat
  | true => 1
  | false => 0

/-- W bits of v, least significant first. -/
def bitsW : Nat → Nat → List Bool
  | 0, _ => []
  | W + 1, v => Nat.beq (md 2 v) 1 :: bitsW W (dv 2 v)

/-- the value of a word. -/
def valW : List Bool → Nat
  | [] => 0
  | b :: bs => bitN b + 2 * valW bs

theorem len_bits : ∀ W v, (bitsW W v).length = W
  | 0, _ => rfl
  | W + 1, v => congrArg (· + 1) (len_bits W (dv 2 v))

theorem bit_md (v : Nat) : bitN (Nat.beq (md 2 v) 1) = md 2 v := by
  have h := md_lt (n := 2) (by decide) v
  generalize md 2 v = r at h
  match r, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | r + 2, h => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero r)

theorem val_bits : ∀ W v, v < 2 ^ W → valW (bitsW W v) = v
  | 0, v, h => by
    match v, h with
    | 0, _ => rfl
    | v + 1, h => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero v)
  | W + 1, v, h => by
    have s := spec 2 v
    have hq : dv 2 v < 2 ^ W := by
      match Nat.lt_or_ge (dv 2 v) (2 ^ W) with
      | Or.inl h' => exact h'
      | Or.inr h' =>
        have : 2 ^ (W + 1) ≤ v := by
          rw [s]
          exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm (2 ^ W) 2)) (Nat.le_trans (Nat.mul_le_mul_left 2 h') (Nat.le_add_right _ _))
        exact absurd (Nat.lt_of_lt_of_le h this) (Nat.lt_irrefl v)
    show bitN (Nat.beq (md 2 v) 1) + 2 * valW (bitsW W (dv 2 v)) = v
    rw [bit_md, val_bits W (dv 2 v) hq]
    exact (s.trans (Nat.add_comm _ _)).symm

/-- drop n entries. -/
def dropB : Nat → List Bool → List Bool
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => dropB n l

/-- take n entries. -/
def takeB : Nat → List Bool → List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, b :: l => b :: takeB n l

theorem drop_app : ∀ (a b : List Bool), dropB a.length (a ++ b) = b
  | [], _ => rfl
  | _ :: a, b => drop_app a b

theorem take_app : ∀ (a b : List Bool), takeB a.length (a ++ b) = a
  | [], _ => rfl
  | x :: a, b => congrArg (x :: ·) (take_app a b)

theorem drop_add : ∀ (a b : Nat) (l : List Bool), dropB (a + b) l = dropB b (dropB a l)
  | 0, b, l => by rw [Nat.zero_add]; rfl
  | a + 1, b, [] => by
    rw [show a + 1 + b = (a + b) + 1 by lib_nat]
    show ([] : List Bool) = dropB b []
    cases b <;> rfl
  | a + 1, b, _ :: l => by
    rw [show a + 1 + b = (a + b) + 1 by lib_nat]
    exact drop_add a b l

/-- the words of h s, …, h (s + n − 1). -/
def flatL (W : Nat) (h : Nat → Nat) : Nat → Nat → List Bool
  | _, 0 => []
  | s, n + 1 => bitsW W (h s) ++ flatL W h (s + 1) n

/-- the value of the c-th word. -/
def readW (W : Nat) (l : List Bool) (c : Nat) : Nat := valW (takeB W (dropB (c * W) l))

theorem read_flat (W : Nat) (h : Nat → Nat) (hb : ∀ c, h c < 2 ^ W) : ∀ n s c, c < n → readW W (flatL W h s n) c = h (s + c)
  | 0, _, c, hc => absurd hc (Nat.not_lt_zero c)
  | n + 1, s, 0, _ => by
    show valW (takeB W (dropB (0 * W) (bitsW W (h s) ++ flatL W h (s + 1) n))) = h (s + 0)
    rw [Nat.zero_mul]
    show valW (takeB W (bitsW W (h s) ++ flatL W h (s + 1) n)) = h s
    have t := take_app (bitsW W (h s)) (flatL W h (s + 1) n)
    rw [len_bits] at t
    rw [t, val_bits W _ (hb s)]
  | n + 1, s, c + 1, hc => by
    show valW (takeB W (dropB ((c + 1) * W) (bitsW W (h s) ++ flatL W h (s + 1) n))) = h (s + (c + 1))
    rw [show (c + 1) * W = W + c * W by lib_nat, drop_add]
    have d := drop_app (bitsW W (h s)) (flatL W h (s + 1) n)
    rw [len_bits] at d
    rw [d]
    have r := read_flat W h hb n (s + 1) c (Nat.lt_of_succ_lt_succ hc)
    exact r.trans (congrArg h (by lib_nat))

section Field
variable {R : Type} (F : FFData R)

/-- the multiplication table as one line. -/
def mulLine (W : Nat) : List Bool :=
  flatL W (fun c => mulI F (dv F.els.length c) (md F.els.length c)) 0 (F.els.length * F.els.length)

/-- the addition table as one line. -/
def addLine (W : Nat) : List Bool :=
  flatL W (fun c => addI F (dv F.els.length c) (md F.els.length c)) 0 (F.els.length * F.els.length)

theorem cell_lt (N i j : Nat) (hi : i < N) (hj : j < N) : i * N + j < N * N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
    (Nat.le_trans (Nat.le_of_eq (by lib_nat : i * N + N = (i + 1) * N)) (Nat.le_trans (Nat.mul_le_mul_right N hi) (Nat.le_of_eq rfl)))

theorem cell_dm (N i j : Nat) (hj : j < N) : dv N (i * N + j) = i ∧ md N (i * N + j) = j := by
  have h := md_unique (a := i * N + j) (q := i) (r := j) hj (by lib_nat)
  exact ⟨h.2, h.1⟩

/-- **Lookup in the multiplication line.** -/
theorem mul_read (W : Nat) (hW : F.els.length ≤ 2 ^ W) (i j : Nat) (hi : i < F.els.length) (hj : j < F.els.length) :
    readW W (mulLine F W) (i * F.els.length + j) = mulI F i j := by
  unfold mulLine
  rw [read_flat W _ (fun c => Nat.lt_of_lt_of_le (mulI_lt F _ _) hW) _ 0 _ (cell_lt _ i j hi hj), Nat.zero_add]
  obtain ⟨h1, h2⟩ := cell_dm F.els.length i j hj
  show mulI F (dv F.els.length (i * F.els.length + j)) (md F.els.length (i * F.els.length + j)) = mulI F i j
  rw [h1, h2]

/-- **Lookup in the addition line.** -/
theorem add_read (W : Nat) (hW : F.els.length ≤ 2 ^ W) (i j : Nat) (hi : i < F.els.length) (hj : j < F.els.length) :
    readW W (addLine F W) (i * F.els.length + j) = addI F i j := by
  unfold addLine
  rw [read_flat W _ (fun c => Nat.lt_of_lt_of_le (addI_lt F _ _) hW) _ 0 _ (cell_lt _ i j hi hj), Nat.zero_add]
  obtain ⟨h1, h2⟩ := cell_dm F.els.length i j hj
  show addI F (dv F.els.length (i * F.els.length + j)) (md F.els.length (i * F.els.length + j)) = addI F i j
  rw [h1, h2]

end Field

end LibAccFieldBits

#print axioms LibAccFieldBits.len_bits
#print axioms LibAccFieldBits.bit_md
#print axioms LibAccFieldBits.val_bits
#print axioms LibAccFieldBits.drop_app
#print axioms LibAccFieldBits.take_app
#print axioms LibAccFieldBits.drop_add
#print axioms LibAccFieldBits.read_flat
#print axioms LibAccFieldBits.cell_lt
#print axioms LibAccFieldBits.cell_dm
#print axioms LibAccFieldBits.mul_read
#print axioms LibAccFieldBits.add_read
