/-
  lib/acc/AccProjG3.lean — T46 shared library, P vs NP cell 5' (round 702). **MOD_3 gates under a projection.** For a
  template t (each bit a constant or an input bit) and a gate reading positions P of the filled word fill (getB x) t,
  the count splits as kc t P (constant ones) plus the count of x on the projected list pj t P (fm_fill). The gate
  (P, f) becomes (pj t P, f shifted by kc t P) (pg), the XOR value is unchanged (xor3_fill), fan-in does not grow
  (len_pj), and repetition-freeness is kept when t uses every input bit at most once (nd_pj).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod3LinG
import lib.acc.AccB2Proj
namespace LibAccProjG3
set_option autoImplicit false
open LibAccBinCnf (fill fillB)
open LibAccTop6C (fm)
open LibAccTop6G (getB)
open LibAccTop6W (nd)
open LibAccMod3Lin (G3 pw4 xor3)
open LibMod (md)

def getT : List (Bool ⊕ Nat) → Nat → Bool ⊕ Nat
  | [], _ => .inl false
  | a :: _, 0 => a
  | _ :: t, j + 1 => getT t j

theorem getB_fill (f : Nat → Bool) : ∀ (t : List (Bool ⊕ Nat)) (j : Nat), getB (fill f t) j = fillB f (getT t j)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: t, j + 1 => getB_fill f t j

def kv : Bool ⊕ Nat → Nat
  | .inl b => cond b 1 0
  | .inr _ => 0

def kc (t : List (Bool ⊕ Nat)) : List Nat → Nat
  | [] => 0
  | j :: P => kv (getT t j) + kc t P

def pv : Bool ⊕ Nat → List Nat
  | .inl _ => []
  | .inr p => [p]

def pj (t : List (Bool ⊕ Nat)) : List Nat → List Nat
  | [] => []
  | j :: P => pv (getT t j) ++ pj t P

theorem fm_fill (x : List Bool) (t : List (Bool ⊕ Nat)) : ∀ P : List Nat,
    fm (fill (getB x) t) (pw4 1 P) = kc t P + fm x (pw4 1 (pj t P))
  | [] => rfl
  | j :: P => by
    show cond (getB (fill (getB x) t) j) 1 0 + fm (fill (getB x) t) (pw4 1 P)
      = kv (getT t j) + kc t P + fm x (pw4 1 (pv (getT t j) ++ pj t P))
    rw [getB_fill, fm_fill x t P]
    cases getT t j with
    | inl b =>
      show cond b 1 0 + (kc t P + fm x (pw4 1 (pj t P))) = cond b 1 0 + kc t P + fm x (pw4 1 (pj t P))
      generalize cond b 1 0 = a; generalize kc t P = k; generalize fm x (pw4 1 (pj t P)) = w; lib_nat
    | inr p =>
      show cond (getB x p) 1 0 + (kc t P + fm x (pw4 1 (pj t P))) = 0 + kc t P + (cond (getB x p) 1 0 + fm x (pw4 1 (pj t P)))
      generalize cond (getB x p) 1 0 = a; generalize kc t P = k; generalize fm x (pw4 1 (pj t P)) = w; lib_nat

def pg (t : List (Bool ⊕ Nat)) (g : G3) : G3 := (pj t g.1, fun v => g.2 (md 3 (kc t g.1 + v)))

def pgL (t : List (Bool ⊕ Nat)) : List G3 → List G3
  | [] => []
  | g :: C => pg t g :: pgL t C

theorem xor3_fill (x : List Bool) (t : List (Bool ⊕ Nat)) : ∀ C : List G3,
    xor3 (fill (getB x) t) C = xor3 x (pgL t C)
  | [] => rfl
  | g :: C => by
    show xor (g.2 (md 3 (fm (fill (getB x) t) (pw4 1 g.1)))) (xor3 (fill (getB x) t) C)
      = xor (g.2 (md 3 (kc t g.1 + md 3 (fm x (pw4 1 (pj t g.1)))))) (xor3 x (pgL t C))
    rw [fm_fill, xor3_fill x t C, LibMod.md_add_r (Nat.succ_pos 2)]

theorem len_pv : ∀ a : Bool ⊕ Nat, (pv a).length ≤ 1
  | .inl _ => Nat.zero_le _
  | .inr _ => Nat.le_refl _

theorem mem_app_or {α : Type} (u : α) : ∀ a b : List α, u ∈ a ++ b → u ∈ a ∨ u ∈ b
  | [], _, h => Or.inr h
  | _ :: a, b, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 =>
      rcases mem_app_or u a b h2 with h3 | h3
      · exact Or.inl (List.Mem.tail _ h3)
      · exact Or.inr h3

theorem len_app {α : Type} : ∀ a b : List α, (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app a b]; generalize a.length = p; generalize b.length = q; lib_nat

theorem len_pj (t : List (Bool ⊕ Nat)) : ∀ P : List Nat, (pj t P).length ≤ P.length
  | [] => Nat.le_refl _
  | j :: P => by
    show (pv (getT t j) ++ pj t P).length ≤ P.length + 1
    rw [len_app, Nat.add_comm P.length 1]
    exact Nat.add_le_add (len_pv _) (len_pj t P)

theorem mem_pj (t : List (Bool ⊕ Nat)) (u : Nat) : ∀ P : List Nat, u ∈ pj t P → ∃ j, j ∈ P ∧ getT t j = .inr u
  | [], h => nomatch h
  | j :: P, h => by
    have h' : u ∈ pv (getT t j) ++ pj t P := h
    rcases mem_app_or u _ _ h' with h1 | h1
    · revert h1
      cases e : getT t j with
      | inl _ => intro h1; exact nomatch h1
      | inr p =>
        intro h1
        have : u = p := by cases h1 with
          | head => rfl
          | tail _ h2 => exact nomatch h2
        rw [this]; exact ⟨j, List.Mem.head _, e⟩
    · obtain ⟨j', hj', e⟩ := mem_pj t u P h1
      exact ⟨j', List.Mem.tail _ hj', e⟩

/-- Each input bit is used at most once by the template. -/
def Inj (t : List (Bool ⊕ Nat)) : Prop := ∀ i j p, getT t i = .inr p → getT t j = .inr p → i = j

theorem nd_pj (t : List (Bool ⊕ Nat)) (ht : Inj t) : ∀ P : List Nat, nd P → nd (pj t P)
  | [], _ => trivial
  | j :: P, ⟨h1, h2⟩ => by
    show nd (pv (getT t j) ++ pj t P)
    cases e : getT t j with
    | inl _ => exact nd_pj t ht P h2
    | inr p =>
      refine ⟨fun u hu hup => ?_, nd_pj t ht P h2⟩
      obtain ⟨j', hj', e'⟩ := mem_pj t u P hu
      rw [hup] at e'
      exact h1 j' hj' (ht j' j p e' e)

end LibAccProjG3

#print axioms LibAccProjG3.getT
#print axioms LibAccProjG3.getB_fill
#print axioms LibAccProjG3.kv
#print axioms LibAccProjG3.kc
#print axioms LibAccProjG3.pv
#print axioms LibAccProjG3.pj
#print axioms LibAccProjG3.fm_fill
#print axioms LibAccProjG3.pg
#print axioms LibAccProjG3.pgL
#print axioms LibAccProjG3.xor3_fill
#print axioms LibAccProjG3.len_pv
#print axioms LibAccProjG3.mem_app_or
#print axioms LibAccProjG3.len_app
#print axioms LibAccProjG3.len_pj
#print axioms LibAccProjG3.mem_pj
#print axioms LibAccProjG3.Inj
#print axioms LibAccProjG3.nd_pj
