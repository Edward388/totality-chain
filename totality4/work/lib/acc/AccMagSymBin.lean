/-
  lib/acc/AccMagSymBin.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, q4 m-growth): the binary SYM∘AND
  circuit. Every function of n variables is a function of p(x) = Σ_{j<n} 2^j·x_j, a SYM∘AND circuit of 2^n − 1
  single-variable terms (AccMagSymWt.sym_wt with W = 2 and the singleton bottom sets [0], …, [n−1]). So for fixed n the
  exact SYM∘AND size of a depth-2 CC0 circuit is bounded independently of its number m of bottom gates, exponentially
  below the weighted bound Σ|S_i|·W^(i−1) of sym_wt as m grows; overall size ≤ min(Σ|S_i|·W^(i−1), 2^n − 1).
    singles, singles_small, singles_len    the bottom sets [0], …, [n−1]: all of size 1 < 2, term count 2^n − 1
    cnt_single     the count of [j] is the bit x_j
    sym_bin        f depends only on x_0 … x_{n−1}  ⇒  f x = g (dec 2 n (tcount x (terms 2 (singles n))))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagSymWt

namespace LibAccMagSymBin
open LibMod LibAccMagSymWt

/-- the singleton bottom sets [0], …, [n − 1]. -/
def singles : Nat → List (List Nat)
  | 0 => []
  | n + 1 => [0] :: (singles n).map (fun S => S.map (· + 1))

theorem single_len (j : Nat) : len [j] = 1 := rfl

theorem bit (x : Nat → Bool) (j : Nat) : tcount x [j] = (if x j = true then 1 else 0) := Nat.zero_add _

/-- the bits of x as a list. -/
def bits (x : Nat → Bool) : Nat → List Nat
  | 0 => []
  | n + 1 => (if x 0 = true then 1 else 0) :: bits (fun j => x (j + 1)) n

theorem tcount_shift (x : Nat → Bool) : ∀ S : List Nat, tcount x (S.map (· + 1)) = tcount (fun j => x (j + 1)) S
  | [] => rfl
  | j :: S => by
    show tcount x (S.map (· + 1)) + _ = tcount (fun j => x (j + 1)) S + _
    rw [tcount_shift x S]

theorem counts_shift (x : Nat → Bool) : ∀ Ss : List (List Nat),
    counts x (Ss.map (fun S => S.map (· + 1))) = counts (fun j => x (j + 1)) Ss
  | [] => rfl
  | S :: Ss => by
    show tcount x (S.map (· + 1)) :: counts x (Ss.map (fun S => S.map (· + 1))) = _ :: _
    rw [tcount_shift x S, counts_shift x Ss]

/-- **The counts of the singletons are the bits.** -/
theorem counts_singles : ∀ (n : Nat) (x : Nat → Bool), counts x (singles n) = bits x n
  | 0, _ => rfl
  | n + 1, x => by
    show tcount x [0] :: counts x ((singles n).map (fun S => S.map (· + 1))) = _ :: bits (fun j => x (j + 1)) n
    rw [bit, counts_shift, counts_singles n]

theorem small_map : ∀ Ss : List (List Nat), SmallS 2 Ss → SmallS 2 (Ss.map (fun S => S.map (· + 1)))
  | [], _ => trivial
  | S :: Ss, h => ⟨lenmap S ▸ h.1, small_map Ss h.2⟩
where
  lenmap : ∀ S : List Nat, len S = len (S.map (· + 1))
    | [] => rfl
    | _ :: S => congrArg (· + 1) (lenmap S)

theorem singles_small : ∀ n, SmallS 2 (singles n)
  | 0 => trivial
  | n + 1 => ⟨Nat.lt_succ_self 1, small_map _ (singles_small n)⟩

theorem lenL_map : ∀ Ss : List (List Nat), lenL (Ss.map (fun S => S.map (· + 1))) = lenL Ss
  | [] => rfl
  | _ :: Ss => congrArg (· + 1) (lenL_map Ss)

theorem singles_lenL : ∀ n, lenL (singles n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) ((lenL_map _).trans (singles_lenL n))

/-- the input read back from bits. -/
def unbits (cs : List Nat) (j : Nat) : Bool :=
  match cs, j with
  | [], _ => false
  | c :: _, 0 => Nat.beq c 1
  | _ :: cs, j + 1 => unbits cs j

theorem unbits_bits : ∀ (n : Nat) (x : Nat → Bool) (j : Nat), j < n → unbits (bits x n) j = x j
  | 0, _, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, x, 0, _ => by
    show Nat.beq (if x 0 = true then 1 else 0) 1 = x 0
    cases x 0 with
    | true => rfl
    | false => rfl
  | n + 1, x, j + 1, h => unbits_bits n (fun i => x (i + 1)) j (Nat.lt_of_succ_lt_succ h)

/-- **Binary SYM∘AND circuit of size 2^n − 1 for every function of n variables.** -/
theorem sym_bin (n : Nat) (f : (Nat → Bool) → Bool) (hf : ∀ x y, (∀ j, j < n → x j = y j) → f x = f y) :
    ∀ x, f x = f (unbits (dec 2 n (tcount x (terms 2 (singles n))))) := by
  intro x
  have h := sym_wt 2 (singles n) (singles_small n) (fun cs => f (unbits cs)) f
    (fun y => by rw [counts_singles]; exact hf y _ (fun j hj => (unbits_bits n y j hj).symm)) x
  rw [singles_lenL] at h; exact h

end LibAccMagSymBin

#print axioms LibAccMagSymBin.single_len
#print axioms LibAccMagSymBin.bit
#print axioms LibAccMagSymBin.tcount_shift
#print axioms LibAccMagSymBin.counts_shift
#print axioms LibAccMagSymBin.counts_singles
#print axioms LibAccMagSymBin.small_map
#print axioms LibAccMagSymBin.singles_small
#print axioms LibAccMagSymBin.lenL_map
#print axioms LibAccMagSymBin.singles_lenL
#print axioms LibAccMagSymBin.unbits_bits
#print axioms LibAccMagSymBin.sym_bin
