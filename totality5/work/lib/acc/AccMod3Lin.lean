/-
  lib/acc/AccMod3Lin.lean — T46 shared library, P vs NP cell 5' (round 696). **XOR of MOD_3 gates: dependent large
  gates cost linearly (W63e3' in the gate-wire form).** A MOD_3 gate (P, f) reads the count of ones on the position
  list P mod 3; the circuit outputs the XOR of its gates. Embedding: weight 4 on every position (4 a mod 6 determines
  a mod 3 and is even) and gate value 3 or 0 turn it into a MOD_6-top circuit whose top value is 3 * XOR (top3). If the
  large gates are, mod 3, natural combinations of k fixed position lists (hypothesis Gen3), the round-690 bound
  top6_gen gives n^2 <= 4 M D W + 2 M n with M = 28 (k + 2), D the small-gate fan-in and W the small-gate wires
  (mod3_lin). Round 624 (fam_rank) had cost 2^rank here.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6LinRk
namespace LibAccMod3Lin
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6C (fm topsum Gate)
open LibAccTop6G (getB)
open LibAccTop6W (inS ndS nd)
open LibAccTop6Wire (wires)
open LibAccTop6LinR (csum)
open LibAccTop6LinRk (gen6 top6_gen)
open LibMod (md)

theorem beq_ne_of (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (LibMod.beq_true hb) h

def pw4 (w : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | p :: P => (p, w) :: pw4 w P

theorem fm_pw4 (x : List Bool) : ∀ P : List Nat, fm x (pw4 4 P) = 4 * fm x (pw4 1 P)
  | [] => rfl
  | p :: P => by
    show cond (getB x p) 4 0 + fm x (pw4 4 P) = 4 * (cond (getB x p) 1 0 + fm x (pw4 1 P))
    rw [fm_pw4 x P, Nat.left_distrib]
    cases getB x p <;> rfl

theorem len_pw4 (w : Nat) : ∀ P : List Nat, (pw4 w P).length = P.length
  | [] => rfl
  | _ :: P => by show (pw4 w P).length + 1 = P.length + 1; rw [len_pw4 w P]

theorem inS_pw4 (w v : Nat) : ∀ P : List Nat, (∀ u, u ∈ P → u ≠ v) → inS v (pw4 w P) = false
  | [], _ => rfl
  | p :: P, h => by
    show (Nat.beq p v || inS v (pw4 w P)) = false
    rw [beq_ne_of p v (h p (List.Mem.head _)), inS_pw4 w v P (fun u hu => h u (List.Mem.tail _ hu))]
    rfl

theorem ndS_pw4 (w : Nat) : ∀ P : List Nat, nd P → ndS (pw4 w P)
  | [], _ => trivial
  | p :: P, ⟨h1, h2⟩ => ⟨inS_pw4 w p P h1, ndS_pw4 w P h2⟩

/-- A MOD_3 gate: position list and a 0/1 function of the count mod 3. -/
abbrev G3 := List Nat × (Nat → Bool)

def emb (g : G3) : Gate := (pw4 4 g.1, fun v => cond (g.2 (md 3 v)) 3 0)

def embL : List G3 → List Gate
  | [] => []
  | g :: C => emb g :: embL C

def xor3 (x : List Bool) : List G3 → Bool
  | [] => false
  | g :: C => xor (g.2 (md 3 (fm x (pw4 1 g.1)))) (xor3 x C)

def wires3 : List G3 → Nat
  | [] => 0
  | g :: C => g.1.length + wires3 C

theorem embL_app : ∀ A B : List G3, embL (A ++ B) = embL A ++ embL B
  | [], _ => rfl
  | g :: A, B => by show emb g :: embL (A ++ B) = emb g :: (embL A ++ embL B); rw [embL_app A B]

theorem wires_embL : ∀ C : List G3, wires (embL C) = wires3 C
  | [] => rfl
  | g :: C => by
    show (pw4 4 g.1).length + wires (embL C) = g.1.length + wires3 C
    rw [len_pw4, wires_embL C]

theorem md3_4 (a : Nat) : md 3 (4 * a) = md 3 a := by
  rw [show 4 * a = a + 3 * a by lib_nat, LibMod.md_add_mul (Nat.succ_pos 2)]

theorem cond3 (b c : Bool) : md 6 (cond b 3 0 + cond c 3 0) = cond (xor b c) 3 0 := by
  cases b <;> cases c <;> decide

theorem top3 (x : List Bool) : ∀ C : List G3, md 6 (topsum x (embL C)) = cond (xor3 x C) 3 0
  | [] => show md 6 0 = 0 from rfl
  | g :: C => by
    have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
    show md 6 (cond (g.2 (md 3 (md 6 (fm x (pw4 4 g.1))))) 3 0 + topsum x (embL C))
      = cond (xor (g.2 (md 3 (fm x (pw4 1 g.1)))) (xor3 x C)) 3 0
    have e : md 3 (md 6 (fm x (pw4 4 g.1))) = md 3 (fm x (pw4 1 g.1)) := by
      rw [fm_pw4, ← md3_4 (fm x (pw4 1 g.1))]
      have s := LibMod.spec 6 (4 * fm x (pw4 1 g.1))
      generalize LibMod.dv 6 (4 * fm x (pw4 1 g.1)) = q at s
      generalize md 6 (4 * fm x (pw4 1 g.1)) = r at s ⊢
      rw [s, show 6 * q + r = r + 3 * (2 * q) by lib_nat, LibMod.md_add_mul (Nat.succ_pos 2)]
    rw [e, ← LibMod.md_add_r h6, top3 x C, cond3]

/-- Large gates generated mod 3 by k position lists. -/
def Gen3 (n k : Nat) (Q : Nat → List Nat) (Cb : List G3) : Prop :=
  ∀ g, g ∈ Cb → ∃ c : Nat → Nat, ∀ x : List Bool, x.length = n →
    md 3 (fm x (pw4 1 g.1)) = md 3 (csum c (fun i => fm x (pw4 1 (Q i))) k)

theorem csum_mul4 (c v : Nat → Nat) : ∀ k, csum c (fun i => 4 * v i) k = 4 * csum c v k
  | 0 => rfl
  | k + 1 => by
    show csum c (fun i => 4 * v i) k + c k * (4 * v k) = 4 * (csum c v k + c k * v k)
    rw [csum_mul4 c v k]
    generalize csum c v k = A; generalize c k = C; generalize v k = V; lib_nat

theorem md6_4 (a b : Nat) (h : md 3 a = md 3 b) : md 6 (4 * a) = md 6 (4 * b) := by
  have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
  have sa := LibMod.spec 3 a
  have sb := LibMod.spec 3 b
  rw [h] at sa
  generalize LibMod.dv 3 a = qa at sa
  generalize LibMod.dv 3 b = qb at sb
  generalize md 3 b = r at sa sb
  rw [sa, sb, show 4 * (3 * qa + r) = 4 * r + 6 * (2 * qa) by lib_nat,
    show 4 * (3 * qb + r) = 4 * r + 6 * (2 * qb) by lib_nat, LibMod.md_add_mul h6, LibMod.md_add_mul h6]

theorem gen_emb (n k : Nat) (Q : Nat → List Nat) : ∀ Cb : List G3, Gen3 n k Q Cb →
    gen6 n k (fun i => pw4 4 (Q i)) (embL Cb)
  | [], _ => fun _ hg => nomatch hg
  | g :: Cb, hG => by
    intro e he
    cases he with
    | head =>
      obtain ⟨c, hc⟩ := hG g (List.Mem.head _)
      refine ⟨c, fun x hx => ?_⟩
      show md 6 (fm x (pw4 4 g.1)) = md 6 (csum c (fun i => fm x (pw4 4 (Q i))) k)
      rw [fm_pw4, LibAccTop6LinRk.csum_congr c (fun i => fm x (pw4 4 (Q i))) (fun i => 4 * fm x (pw4 1 (Q i))) k
        (fun i _ => fm_pw4 x (Q i)), csum_mul4]
      exact md6_4 _ _ (hc x hx)
    | tail _ h2 => exact gen_emb n k Q Cb (fun g' hg' => hG g' (List.Mem.tail _ hg')) e h2

theorem ndS_emb : ∀ C : List G3, (∀ g, g ∈ C → nd g.1) → ∀ e, e ∈ embL C → ndS e.1
  | [], _, _, he => nomatch he
  | g :: C, h, e, he => by
    cases he with
    | head => exact ndS_pw4 4 g.1 (h g (List.Mem.head _))
    | tail _ h2 => exact ndS_emb C (fun g' hg' => h g' (List.Mem.tail _ hg')) e h2

theorem len_emb (D : Nat) : ∀ C : List G3, (∀ g, g ∈ C → g.1.length ≤ D) → ∀ e, e ∈ embL C → e.1.length ≤ D
  | [], _, _, he => nomatch he
  | g :: C, h, e, he => by
    cases he with
    | head => show (pw4 4 g.1).length ≤ D; rw [len_pw4]; exact h g (List.Mem.head _)
    | tail _ h2 => exact len_emb D C (fun g' hg' => h g' (List.Mem.tail _ hg')) e h2

/-- **XOR of MOD_3 gates computing bit 1 of the count: n^2 <= 4 M D W + 2 M n, M = 28 (k + 2), k = number of
    position lists generating the large gates mod 3.** -/
theorem mod3_lin (n D k : Nat) (Q : Nat → List Nat) (Cs Cb : List G3)
    (hC : ∀ x : List Bool, x.length = n → xor3 x (Cs ++ Cb) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → nd g.1) (hD : ∀ g, g ∈ Cs → g.1.length ≤ D) (hG : Gen3 n k Q Cb) :
    n * n ≤ 4 * (28 * (k + 1 + 1)) * (D * wires3 Cs) + 2 * (28 * (k + 1 + 1)) * n := by
  have h := top6_gen n D k (fun i => pw4 4 (Q i)) (embL Cs) (embL Cb) (fun v => Nat.beq v 3)
    (fun x hx => by
      rw [← embL_app, top3 x (Cs ++ Cb), hC x hx]
      cases bit1 (cnt x) <;> rfl)
    (ndS_emb Cs hS) (len_emb D Cs hD) (gen_emb n k Q Cb hG)
  rw [wires_embL] at h
  exact h

end LibAccMod3Lin

#print axioms LibAccMod3Lin.beq_ne_of
#print axioms LibAccMod3Lin.pw4
#print axioms LibAccMod3Lin.fm_pw4
#print axioms LibAccMod3Lin.len_pw4
#print axioms LibAccMod3Lin.inS_pw4
#print axioms LibAccMod3Lin.ndS_pw4
#print axioms LibAccMod3Lin.emb
#print axioms LibAccMod3Lin.embL
#print axioms LibAccMod3Lin.xor3
#print axioms LibAccMod3Lin.wires3
#print axioms LibAccMod3Lin.embL_app
#print axioms LibAccMod3Lin.wires_embL
#print axioms LibAccMod3Lin.md3_4
#print axioms LibAccMod3Lin.cond3
#print axioms LibAccMod3Lin.top3
#print axioms LibAccMod3Lin.Gen3
#print axioms LibAccMod3Lin.csum_mul4
#print axioms LibAccMod3Lin.md6_4
#print axioms LibAccMod3Lin.gen_emb
#print axioms LibAccMod3Lin.ndS_emb
#print axioms LibAccMod3Lin.len_emb
#print axioms LibAccMod3Lin.mod3_lin
