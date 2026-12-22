import lib.acc.AccBlocks
/-
  lib/acc/AccAtoms.lean — T46 shared library, P vs NP cell 5' (round 311, wall W50 attack (b')). Atom blocks for the
  block restriction of AccBlocks. If every block (fibre of β on D) has exactly 3 elements and every MOD_3 / MOD_6 gate
  set S is constant on each block (S j = S (ρ (β j)) for a representative map ρ), then each gate set meets each block in
  0 or 3 elements (fib_const) and blocks have size 3 ≢ 0 mod 5, so AccBlocks.blocks_lb applies (atoms_lb). Triples
  taken inside one Venn atom of the MOD_3 / MOD_6 gate sets are such blocks.
    fib_const, fib_md3, gkA, okA, okA_okB, atoms_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccAtoms
open LibMod
open LibAccFormTab (ind ch5)
open LibAccTriple (ComputesM)
open LibAccBlocks (fibN gkB okB blocks_lb)

theorem fib_const (D : Nat → Bool) (β ρ : Nat → Nat) (S : Nat → Bool) (k : Nat) :
    ∀ n, (∀ j, j < n → D j = true → S j = S (ρ (β j))) →
    fibN D β (ind S) n k = ind S (ρ k) * fibN D β (fun _ => 1) n k
  | 0, _ => rfl
  | n + 1, h => by
    show fibN D β (ind S) n k + cond (D n && Nat.beq (β n) k) (ind S n) 0
      = ind S (ρ k) * (fibN D β (fun _ => 1) n k + cond (D n && Nat.beq (β n) k) 1 0)
    rw [fib_const D β ρ S k n (fun j hj => h j (Nat.lt_succ_of_lt hj)), Nat.mul_add]
    cases hd : D n
    · show _ + 0 = _ + ind S (ρ k) * 0; rw [Nat.mul_zero]
    · show _ + cond (Nat.beq (β n) k) (ind S n) 0 = _ + ind S (ρ k) * cond (Nat.beq (β n) k) 1 0
      cases hb : Nat.beq (β n) k
      · show _ + 0 = _ + ind S (ρ k) * 0; rw [Nat.mul_zero]
      · have e : β n = k := Nat.eq_of_beq_eq_true hb
        show _ + cond (S n) 1 0 = _ + cond (S (ρ k)) 1 0 * 1
        rw [Nat.mul_one, h n (Nat.lt_succ_self n) hd, e]

theorem fib_md3 (D : Nat → Bool) (β ρ : Nat → Nat) (S : Nat → Bool) (n m : Nat)
    (h : ∀ j, j < n → D j = true → S j = S (ρ (β j))) (h3 : ∀ k, k < m → fibN D β (fun _ => 1) n k = 3) :
    ∀ k, k < m → md 3 (fibN D β (ind S) n k) = 0 := by
  intro k hk
  rw [fib_const D β ρ S k n h, h3 k hk, Nat.mul_comm]
  rw [show 3 * ind S (ρ k) = 0 + 3 * ind S (ρ k) by lib_nat, md_add_mul (by decide : 0 < 3)]
  rfl

/-- allowed gates: MOD_2 anything; MOD_3 / MOD_6 gate sets constant on blocks. -/
def gkA (D : Nat → Bool) (β ρ : Nat → Nat) (n k : Nat) (S : Nat → Bool) : Prop :=
  k = 2 ∨ ((k = 3 ∨ k = 6) ∧ ∀ j, j < n → D j = true → S j = S (ρ (β j)))

def okA (D : Nat → Bool) (β ρ : Nat → Nat) (n : Nat) : List (Prod Nat (Prod Nat (Nat → Bool))) → Prop
  | [] => True
  | g :: Gs => gkA D β ρ n g.2.1 g.2.2 ∧ okA D β ρ n Gs

theorem okA_okB (D : Nat → Bool) (β ρ : Nat → Nat) (n m : Nat) (h3 : ∀ k, k < m → fibN D β (fun _ => 1) n k = 3) :
    ∀ Gs, okA D β ρ n Gs → okB D β n m Gs
  | [], _ => trivial
  | g :: Gs, ⟨hg, hs⟩ => by
    refine ⟨?_, okA_okB D β ρ n m h3 Gs hs⟩
    match hg with
    | Or.inl e => exact Or.inl e
    | Or.inr ⟨hk, hc⟩ => exact Or.inr ⟨hk, fib_md3 D β ρ g.2.2 n m hc h3⟩

/-- **Atom-block lower bound for mixed depth-2 MOD_6 formulas computing MOD_5.** -/
theorem atoms_lb (D : Nat → Bool) (β ρ : Nat → Nat) (n a b w0 : Nat) (Gs : List (Prod Nat (Prod Nat (Nat → Bool))))
    (hβ : ∀ j, j < n → D j = true → β j < a + 2 + b + 4)
    (h3 : ∀ k, k < a + 2 + b + 4 → fibN D β (fun _ => 1) n k = 3) (hok : okA D β ρ n Gs)
    (hf : ComputesM n w0 Gs) : ch5 (a + 2 + b + 4) b (Gs.length + 1) :=
  blocks_lb D β n a b 3 w0 Gs hβ (okA_okB D β ρ n _ h3 Gs hok) (by decide) (by decide)
    (fun k hk => by rw [h3 k hk]; rfl) hf

end LibAccAtoms

#print axioms LibAccAtoms.fib_const
#print axioms LibAccAtoms.fib_md3
#print axioms LibAccAtoms.okA_okB
#print axioms LibAccAtoms.atoms_lb
