/-
  lib/acc/AccAnfOr.lean — T46 shared library (round 1449): the F_2 normal form of OR_n has every nonempty monomial,
  so a MOD_2 gate over monotone AND gates computing OR_n on n inputs has at least 2^n - 1 AND gates.
    orL, cOr, evT, ev_or      OR_n = ev cOr with cOr S = [S nonempty]
    allV, nzV, dist_nz        all vectors / all nonempty vectors of length n, pairwise distinct
    len_nz                    nzV n has 2^n - 1 elements
    or_gates                  monotone MOD_2-of-AND for OR_n: (gates) + 1 >= 2^n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAnfIvl

namespace LibAccAnfOr
open LibAccAnf LibAccAnfGates LibAccAnfCount LibAccAnfIvl

def orL : List Bool → Bool
  | [] => false
  | b :: x => b || orL x

def cOr (S : List Bool) : Bool := orL S

theorem evT : ∀ x : List Bool, ev (fun _ => true) x = !(orL x)
  | [] => rfl
  | false :: x => by rw [ev_false]; exact evT x
  | true :: x => by rw [ev_true, evT x]; exact xb_self _

theorem ev_or : ∀ x : List Bool, ev cOr x = orL x
  | [] => rfl
  | false :: x => by rw [ev_false]; exact ev_or x
  | true :: x => by
    rw [ev_true]
    show xb (ev cOr x) (ev (fun _ => true) x) = true
    rw [ev_or x, evT x]
    cases orL x <;> rfl

def allV : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => mapF (List.cons false) (allV n) ++ mapF (List.cons true) (allV n)

def nzV : Nat → List (List Bool)
  | 0 => []
  | n + 1 => mapF (List.cons false) (nzV n) ++ mapF (List.cons true) (allV n)

theorem len_allV : ∀ n, (allV n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show (mapF (List.cons false) (allV n) ++ mapF (List.cons true) (allV n)).length = 2 ^ n * 2
    rw [len_app, len_mapF, len_mapF, len_allV n]
    generalize 2 ^ n = a
    lib_nat

theorem len_nz : ∀ n, (nzV n).length + 1 = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show (mapF (List.cons false) (nzV n) ++ mapF (List.cons true) (allV n)).length + 1 = 2 ^ n * 2
    rw [len_app, len_mapF, len_mapF, len_allV n, ← len_nz n]
    generalize (nzV n).length = a
    lib_nat

theorem mem_mapF_inv (h : Bool) (t : List Bool) : ∀ A : List (List Bool), t ∈ mapF (List.cons h) A →
    Exists fun s => s ∈ A ∧ t = h :: s
  | [], hm => absurd hm List.not_mem_nil
  | a :: A, hm => by
    cases hm with
    | head => exact ⟨a, List.Mem.head A, rfl⟩
    | tail _ hm' =>
      obtain ⟨s, hs, e⟩ := mem_mapF_inv h t A hm'
      exact ⟨s, List.Mem.tail a hs, e⟩

theorem mem_app_inv (t : List Bool) : ∀ A B : List (List Bool), t ∈ A ++ B → t ∈ A ∨ t ∈ B
  | [], _, hm => Or.inr hm
  | a :: A, B, hm => by
    cases hm with
    | head => exact Or.inl (List.Mem.head A)
    | tail _ hm' =>
      cases mem_app_inv t A B hm' with
      | inl h => exact Or.inl (List.Mem.tail a h)
      | inr h => exact Or.inr h

theorem beq_cons (h : Bool) (s t : List Bool) : beqL (h :: t) (h :: s) = beqL t s := by
  cases h <;> rfl

theorem dist_map (h : Bool) : ∀ A : List (List Bool), Dist A → Dist (mapF (List.cons h) A)
  | [], _ => Dist.nil
  | a :: A, hD => by
    cases hD with
    | cons hne hA =>
      refine Dist.cons (fun t ht => ?_) (dist_map h A hA)
      obtain ⟨s, hs, e⟩ := mem_mapF_inv h t A ht
      rw [e, beq_cons]
      exact hne s hs

theorem dist_app : ∀ A B : List (List Bool), Dist A → Dist B → (∀ a b, a ∈ A → b ∈ B → beqL b a = false) → Dist (A ++ B)
  | [], _, _, hB, _ => hB
  | a :: A, B, hA, hB, hx => by
    cases hA with
    | cons hne hA' =>
      refine Dist.cons (fun t ht => ?_) (dist_app A B hA' hB (fun a' b ha hb => hx a' b (List.Mem.tail a ha) hb))
      cases mem_app_inv t A B ht with
      | inl h => exact hne t h
      | inr h => exact hx a t (List.Mem.head A) h

theorem dist_split (A B : List (List Bool)) (hA : Dist A) (hB : Dist B) :
    Dist (mapF (List.cons false) A ++ mapF (List.cons true) B) :=
  dist_app _ _ (dist_map false A hA) (dist_map true B hB) (fun a b ha hb => by
    obtain ⟨s, _, es⟩ := mem_mapF_inv false a A ha
    obtain ⟨u, _, eu⟩ := mem_mapF_inv true b B hb
    rw [es, eu]; rfl)

theorem dist_all : ∀ n, Dist (allV n)
  | 0 => Dist.cons (fun _ h => absurd h List.not_mem_nil) Dist.nil
  | n + 1 => dist_split _ _ (dist_all n) (dist_all n)

theorem dist_nz : ∀ n, Dist (nzV n)
  | 0 => Dist.nil
  | n + 1 => dist_split _ _ (dist_nz n) (dist_all n)

theorem len_mem_all : ∀ n S, S ∈ allV n → S.length = n
  | 0, S, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact absurd h' List.not_mem_nil
  | n + 1, S, h => by
    cases mem_app_inv S _ _ h with
    | inl h1 => obtain ⟨s, hs, e⟩ := mem_mapF_inv false S _ h1; rw [e]; exact congrArg Nat.succ (len_mem_all n s hs)
    | inr h1 => obtain ⟨s, hs, e⟩ := mem_mapF_inv true S _ h1; rw [e]; exact congrArg Nat.succ (len_mem_all n s hs)

theorem nz_prop : ∀ n S, S ∈ nzV n → S.length = n ∧ orL S = true
  | 0, _, h => absurd h List.not_mem_nil
  | n + 1, S, h => by
    cases mem_app_inv S _ _ h with
    | inl h1 =>
      obtain ⟨s, hs, e⟩ := mem_mapF_inv false S _ h1
      rw [e]
      have ih := nz_prop n s hs
      exact ⟨congrArg Nat.succ ih.1, ih.2⟩
    | inr h1 =>
      obtain ⟨s, hs, e⟩ := mem_mapF_inv true S _ h1
      rw [e]
      exact ⟨congrArg Nat.succ (len_mem_all n s hs), rfl⟩

/-- **OR_n needs 2^n - 1 monotone AND gates under a MOD_2 gate.** -/
theorem or_gates (n : Nat) (G : List (List Bool)) (hG : ∀ g, g ∈ G → g.length = n)
    (hc : ∀ x : List Bool, x.length = n → fG x G = orL x) : 2 ^ n ≤ G.length + 1 := by
  rw [← len_nz n]
  exact Nat.succ_le_succ (gates_ge_monos n G hG cOr (fun x hx => (hc x hx).trans (ev_or x).symm) (nzV n) (dist_nz n)
    (fun S hS => nz_prop n S hS))

end LibAccAnfOr

#print axioms LibAccAnfOr.evT
#print axioms LibAccAnfOr.ev_or
#print axioms LibAccAnfOr.len_allV
#print axioms LibAccAnfOr.len_nz
#print axioms LibAccAnfOr.mem_mapF_inv
#print axioms LibAccAnfOr.mem_app_inv
#print axioms LibAccAnfOr.beq_cons
#print axioms LibAccAnfOr.dist_map
#print axioms LibAccAnfOr.dist_app
#print axioms LibAccAnfOr.dist_split
#print axioms LibAccAnfOr.dist_all
#print axioms LibAccAnfOr.dist_nz
#print axioms LibAccAnfOr.len_mem_all
#print axioms LibAccAnfOr.nz_prop
#print axioms LibAccAnfOr.or_gates
