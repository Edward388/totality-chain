/-
  lib/acc/AccGateList.lean — T46 shared library, P vs NP cell 5' (round 832). **Gate lists and base-B codes for the
  signature count.** upto P r: the numbers g < r with P g (upto_mem, mem_upto). codeL B L f: the base-B code of the
  values f g for g in the list L; below B^(len L) when all values are below B (codeL_lt), and equal codes give equal
  values on L (codeL_inj). Counting by a key: lsum (ic col v) 0 L = len (filt (col = v) L) (cnt_filt).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2PairCapM
namespace LibAccGateList
set_option autoImplicit false
open LibAccZsList (len lsum app)
open LibAccTripSplit (ic filt)

def upto (P : Nat → Bool) : Nat → List Nat
  | 0 => []
  | r + 1 => app (upto P r) (cond (P r) [r] [])

theorem mem_app_l {e : Nat} : ∀ (A B : List Nat), e ∈ A → e ∈ app A B
  | [], _, h => by cases h
  | _ :: A, B, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l A B h')

theorem mem_app_r {e : Nat} : ∀ (A B : List Nat), e ∈ B → e ∈ app A B
  | [], _, h => h
  | _ :: A, B, h => List.Mem.tail _ (mem_app_r A B h)

theorem upto_mem (P : Nat → Bool) : ∀ r g, g ∈ upto P r → P g = true ∧ g < r
  | 0, _, h => by cases h
  | r + 1, g, h => by
    cases LibAccMixPairCap.mem_app2 (upto P r) (cond (P r) [r] []) h with
    | inl h1 => exact ⟨(upto_mem P r g h1).1, Nat.lt_succ_of_lt (upto_mem P r g h1).2⟩
    | inr h2 =>
      revert h2
      cases hp : P r
      · intro h2; cases h2
      · intro h2
        cases h2 with
        | head => exact ⟨hp, Nat.lt_succ_self r⟩
        | tail _ h3 => cases h3

theorem mem_upto (P : Nat → Bool) : ∀ r g, P g = true → g < r → g ∈ upto P r
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | r + 1, g, hp, h => by
    match Nat.lt_or_ge g r with
    | Or.inl hl => exact mem_app_l _ _ (mem_upto P r g hp hl)
    | Or.inr hge =>
      have e : g = r := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      apply mem_app_r
      rw [← e, hp]; exact List.Mem.head _

def codeL (B : Nat) (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | g :: L => f g + B * codeL B f L

theorem codeL_lt (B : Nat) (f : Nat → Nat) : ∀ L : List Nat, (∀ g, g ∈ L → f g < B) → codeL B f L + 1 ≤ B ^ len L
  | [], _ => Nat.le_refl 1
  | g :: L, h => by
    have ih := codeL_lt B f L (fun x hx => h x (List.Mem.tail g hx))
    have hg := h g (List.Mem.head L)
    show f g + B * codeL B f L + 1 ≤ B ^ len L * B
    have e1 : f g + B * codeL B f L + 1 = (f g + 1) + B * codeL B f L := by
      generalize f g = a; generalize B * codeL B f L = b; lib_nat
    rw [e1, Nat.mul_comm (B ^ len L) B]
    have e2 : B + B * codeL B f L = B * (codeL B f L + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add_right hg _) (e2 ▸ Nat.mul_le_mul_left B ih)

theorem codeL_inj (B : Nat) (f f' : Nat → Nat) : ∀ L : List Nat, (∀ g, g ∈ L → f g < B) → (∀ g, g ∈ L → f' g < B) →
    codeL B f L = codeL B f' L → ∀ g, g ∈ L → f g = f' g
  | [], _, _, _, _, hg => by cases hg
  | x :: L, h1, h2, he, g, hg => by
    have he' : B * codeL B f L + f x = B * codeL B f' L + f' x := by
      have a : f x + B * codeL B f L = f' x + B * codeL B f' L := he
      rw [Nat.add_comm, a, Nat.add_comm]
    have du := LibMod.div_unique _ _ _ _ (h1 x (List.Mem.head L)) (h2 x (List.Mem.head L)) he'
    cases hg with
    | head => exact du.2
    | tail _ hg' =>
      exact codeL_inj B f f' L (fun y hy => h1 y (List.Mem.tail x hy)) (fun y hy => h2 y (List.Mem.tail x hy)) du.1 g hg'

theorem cnt_filt (col : Nat → Nat) (v : Nat) : ∀ L : List Nat,
    lsum (ic col v) 0 L = len (filt (fun e => Nat.beq (col e) v) L)
  | [] => rfl
  | e :: L => by
    show cond (Nat.beq (col e) v) 1 0 + lsum (ic col v) 0 L =
      len (cond (Nat.beq (col e) v) (e :: filt (fun e => Nat.beq (col e) v) L) (filt (fun e => Nat.beq (col e) v) L))
    rw [cnt_filt col v L]
    cases Nat.beq (col e) v
    · exact Nat.zero_add _
    · exact Nat.add_comm _ _

end LibAccGateList

#print axioms LibAccGateList.upto
#print axioms LibAccGateList.mem_app_l
#print axioms LibAccGateList.mem_app_r
#print axioms LibAccGateList.upto_mem
#print axioms LibAccGateList.mem_upto
#print axioms LibAccGateList.codeL
#print axioms LibAccGateList.codeL_lt
#print axioms LibAccGateList.codeL_inj
#print axioms LibAccGateList.cnt_filt
