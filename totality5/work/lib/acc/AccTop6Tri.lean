/-
  lib/acc/AccTop6Tri.lean — T46 shared library, P vs NP cell 5' (round 676). **Restriction to labelled blocks.** A
  label list L (entry 0: input fixed to 0; entry i + 1: input belongs to block i) and a block assignment z give the
  input fill3 L z. A bottom gate whose support meets at most one block i (tl L S i) then computes a pinned gate on
  z_i with weight Wt L S i (fm_tri, restrict3). If every block has three inputs (count of fill3 L z = 3 cnt z) and the
  output reads only the MOD_6 top value and the count parity, at most 10 blocks can be met by one gate each
  (circ_tri, via AccTop6OddL.gates_odd with s = 1).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6OddL
namespace LibAccTop6Tri
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6G (getB gval tsum)
open LibAccTop6C (fm topsum Gate)
open LibAccTop6OddL (gates_odd)
open LibMod (md)

def getN : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: L, p + 1 => getN L p

def fill3 : List Nat → List Bool → List Bool
  | [], _ => []
  | 0 :: L, z => false :: fill3 L z
  | (i + 1) :: L, z => getB z i :: fill3 L z

theorem fill3_len : ∀ (L : List Nat) (z : List Bool), (fill3 L z).length = L.length
  | [], _ => rfl
  | 0 :: L, z => by show (fill3 L z).length + 1 = L.length + 1; rw [fill3_len L z]
  | (_ + 1) :: L, z => by show (fill3 L z).length + 1 = L.length + 1; rw [fill3_len L z]

theorem gf0 : ∀ (L : List Nat) (z : List Bool) (p : Nat), getN L p = 0 → getB (fill3 L z) p = false
  | [], _, _, _ => rfl
  | 0 :: _, _, 0, _ => rfl
  | (_ + 1) :: _, _, 0, h => Nat.noConfusion h
  | 0 :: L, z, p + 1, h => gf0 L z p h
  | (_ + 1) :: L, z, p + 1, h => gf0 L z p h

theorem gf1 : ∀ (L : List Nat) (z : List Bool) (p i : Nat), getN L p = i + 1 → getB (fill3 L z) p = getB z i
  | [], _, _, _, h => Nat.noConfusion h
  | 0 :: _, _, 0, _, h => Nat.noConfusion h
  | (j + 1) :: _, z, 0, i, h => by
    have e : j = i := Nat.succ.inj h
    show getB z j = getB z i; rw [e]
  | 0 :: L, z, p + 1, i, h => gf1 L z p i h
  | (_ + 1) :: L, z, p + 1, i, h => gf1 L z p i h

/-- The support S meets no block other than i. -/
def tl (L : List Nat) (i : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | e :: S => (Nat.beq (getN L e.1) 0 || Nat.beq (getN L e.1) (i + 1)) && tl L i S

/-- Weight of block i in the support S. -/
def Wt (L : List Nat) (i : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: S => cond (Nat.beq (getN L e.1) (i + 1)) e.2 0 + Wt L i S

theorem cond_add (b : Bool) (a c : Nat) : cond b a 0 + cond b c 0 = cond b (a + c) 0 := by
  cases b
  · rfl
  · rfl

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

/-- **A support meeting only block i reads z_i with weight Wt.** -/
theorem fm_tri (L : List Nat) (z : List Bool) (i : Nat) : ∀ S : List (Nat × Nat), tl L i S = true →
    fm (fill3 L z) S = cond (getB z i) (Wt L i S) 0
  | [], _ => by show 0 = cond (getB z i) 0 0; cases getB z i <;> rfl
  | e :: S, h => by
    have hr := fm_tri L z i S (and_r _ _ h)
    have hh := and_l _ _ h
    show cond (getB (fill3 L z) e.1) e.2 0 + fm (fill3 L z) S
      = cond (getB z i) (cond (Nat.beq (getN L e.1) (i + 1)) e.2 0 + Wt L i S) 0
    rw [hr]
    cases hN : getN L e.1 with
    | zero =>
      rw [gf0 L z e.1 hN]
      show 0 + cond (getB z i) (Wt L i S) 0 = cond (getB z i) (0 + Wt L i S) 0
      rw [Nat.zero_add, Nat.zero_add]
    | succ j =>
      rw [hN] at hh
      have ej : j + 1 = i + 1 := Nat.eq_of_beq_eq_true hh
      rw [ej, gf1 L z e.1 i (hN.trans ej), LibMod.beq_self]
      exact cond_add _ _ _

theorem md6_zero : md 6 0 = 0 := rfl

/-- **Gates meeting at most one block each become pinned gates.** -/
theorem restrict3 (L : List Nat) : ∀ (C : List Gate), (∀ g, g ∈ C → ∃ i, tl L i g.1 = true) →
    ∃ G : List (Nat × Nat × Nat), ∀ z : List Bool, topsum (fill3 L z) C = tsum z G
  | [], _ => ⟨[], fun _ => rfl⟩
  | g :: C, hC => by
    obtain ⟨G, hG⟩ := restrict3 L C (fun g' hg' => hC g' (List.Mem.tail _ hg'))
    obtain ⟨i, hi⟩ := hC g (List.Mem.head _)
    refine ⟨(i, g.2 0, g.2 (md 6 (Wt L i g.1))) :: G, fun z => ?_⟩
    show g.2 (md 6 (fm (fill3 L z) g.1)) + topsum (fill3 L z) C = gval z (i, g.2 0, g.2 (md 6 (Wt L i g.1))) + tsum z G
    rw [fm_tri L z i g.1 hi, hG z]
    show g.2 (md 6 (cond (getB z i) (Wt L i g.1) 0)) + tsum z G
      = cond (getB z i) (g.2 (md 6 (Wt L i g.1))) (g.2 0) + tsum z G
    cases getB z i
    · show g.2 (md 6 0) + tsum z G = g.2 0 + tsum z G; rw [md6_zero]
    · rfl

/-- **Blocks of three inputs, output reading the MOD_6 top value and the count parity: if every gate meets at most
    one block, there are fewer than 11 blocks.** -/
theorem circ_tri (n t : Nat) (C : List Gate) (h2 : Nat → Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h2 (md 6 (topsum x C)) (md 2 (cnt x)) = bit1 (cnt x))
    (L : List Nat) (hL : L.length = n) (htl : ∀ g, g ∈ C → ∃ i, tl L i g.1 = true)
    (hcnt : ∀ z : List Bool, z.length = t → cnt (fill3 L z) = 3 * cnt z) : t < 11 := by
  obtain ⟨G, hG⟩ := restrict3 L C htl
  apply gates_odd 1 t 0 G h2
  intro z hz
  show h2 (md 6 (tsum z G)) (md 2 (0 + 3 * cnt z)) = bit1 (0 + 3 * cnt z)
  rw [← hG z, Nat.zero_add, ← hcnt z hz]
  exact hC (fill3 L z) (by rw [fill3_len, hL])

end LibAccTop6Tri

#print axioms LibAccTop6Tri.getN
#print axioms LibAccTop6Tri.fill3
#print axioms LibAccTop6Tri.fill3_len
#print axioms LibAccTop6Tri.gf0
#print axioms LibAccTop6Tri.gf1
#print axioms LibAccTop6Tri.tl
#print axioms LibAccTop6Tri.Wt
#print axioms LibAccTop6Tri.cond_add
#print axioms LibAccTop6Tri.and_l
#print axioms LibAccTop6Tri.and_r
#print axioms LibAccTop6Tri.fm_tri
#print axioms LibAccTop6Tri.md6_zero
#print axioms LibAccTop6Tri.restrict3
#print axioms LibAccTop6Tri.circ_tri
