/-
  lib/acc/AccAnfIvl.lean — T46 shared library (round 1447): counting monomials covered by AND gates with negated
  literals. ivl g lists the monomials of the interval of gate g (2^(number of negated literals) of them); every S
  with btw g S = true is in it. So pairwise distinct monomials of the function computed by MOD_2 of the gates G number
  at most the sum over the gates of 2^(negated literals) (monos_le_sum).
    ivl, len_ivl, mem_ivl     the interval as a list, its length, completeness
    allIvl, mem_all           all intervals of a gate list
    monos_le_sum              number of monomials <= sum of 2^(negs g)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAnfLit
import lib.Semi

namespace LibAccAnfIvl
open LibAccAnf LibAccAnfGates LibAccAnfCount LibAccAnfLit

def ivl : List L3 → List (List Bool)
  | [] => [[]]
  | .o :: g => mapF (List.cons false) (ivl g)
  | .p :: g => mapF (List.cons true) (ivl g)
  | .n :: g => mapF (List.cons false) (ivl g) ++ mapF (List.cons true) (ivl g)

def negs : List L3 → Nat
  | [] => 0
  | .o :: g => negs g
  | .p :: g => negs g
  | .n :: g => negs g + 1

theorem len_mapF (h : Bool) : ∀ A : List (List Bool), (mapF (List.cons h) A).length = A.length
  | [] => rfl
  | _ :: A => by show (mapF (List.cons h) A).length + 1 = A.length + 1; rw [len_mapF h A]

theorem len_app : ∀ A B : List (List Bool), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by show (A ++ B).length + 1 = A.length + 1 + B.length; rw [len_app A B]; lib_nat

theorem len_ivl : ∀ g : List L3, (ivl g).length = 2 ^ negs g
  | [] => rfl
  | .o :: g => by show (mapF (List.cons false) (ivl g)).length = 2 ^ negs g; rw [len_mapF, len_ivl g]
  | .p :: g => by show (mapF (List.cons true) (ivl g)).length = 2 ^ negs g; rw [len_mapF, len_ivl g]
  | .n :: g => by
    show (mapF (List.cons false) (ivl g) ++ mapF (List.cons true) (ivl g)).length = 2 ^ negs g * 2
    rw [len_app, len_mapF, len_mapF, len_ivl g]
    generalize 2 ^ negs g = a
    lib_nat

theorem mem_mapF (h : Bool) (S : List Bool) : ∀ A : List (List Bool), S ∈ A → (h :: S) ∈ mapF (List.cons h) A
  | [], hm => absurd hm List.not_mem_nil
  | a :: A, hm => by
    cases hm with
    | head => exact List.Mem.head _
    | tail _ hm' => exact List.Mem.tail _ (mem_mapF h S A hm')

theorem mem_app_l (s : List Bool) : ∀ A B : List (List Bool), s ∈ A → s ∈ A ++ B
  | [], _, hm => absurd hm List.not_mem_nil
  | a :: A, B, hm => by
    cases hm with
    | head => exact List.Mem.head _
    | tail _ hm' => exact List.Mem.tail a (mem_app_l s A B hm')

theorem mem_app_r (s : List Bool) : ∀ A B : List (List Bool), s ∈ B → s ∈ A ++ B
  | [], _, hm => hm
  | a :: A, B, hm => List.Mem.tail a (mem_app_r s A B hm)

theorem mem_ivl : ∀ (g : List L3) (S : List Bool), btw g S = true → S ∈ ivl g
  | [], [], _ => List.Mem.head _
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => by cases ‹L3› <;> exact Bool.noConfusion h
  | .o :: g, false :: S, h => mem_mapF false S (ivl g) (mem_ivl g S h)
  | .o :: _, true :: _, h => Bool.noConfusion h
  | .p :: _, false :: _, h => Bool.noConfusion h
  | .p :: g, true :: S, h => mem_mapF true S (ivl g) (mem_ivl g S h)
  | .n :: g, false :: S, h => mem_app_l _ _ _ (mem_mapF false S (ivl g) (mem_ivl g S h))
  | .n :: g, true :: S, h => mem_app_r _ _ _ (mem_mapF true S (ivl g) (mem_ivl g S h))

def allIvl : List (List L3) → List (List Bool)
  | [] => []
  | g :: G => ivl g ++ allIvl G

def sumPow : List (List L3) → Nat
  | [] => 0
  | g :: G => 2 ^ negs g + sumPow G

theorem len_all : ∀ G : List (List L3), (allIvl G).length = sumPow G
  | [] => rfl
  | g :: G => by show (ivl g ++ allIvl G).length = 2 ^ negs g + sumPow G; rw [len_app, len_ivl, len_all G]

theorem mem_all (S : List Bool) : ∀ (G : List (List L3)) (g : List L3), g ∈ G → btw g S = true → S ∈ allIvl G
  | [], _, hg, _ => absurd hg List.not_mem_nil
  | g' :: G, g, hg, hb => by
    cases hg with
    | head => exact mem_app_l _ _ _ (mem_ivl _ S hb)
    | tail _ hg' => exact mem_app_r _ _ _ (mem_all S G g hg' hb)

/-- **monomial count**: pairwise distinct monomials of the computed function are at most the sum of 2^(negs g). -/
theorem monos_le_sum (n : Nat) (G : List (List L3)) (hG : ∀ g, g ∈ G → g.length = n) (c : List Bool → Bool)
    (hc : ∀ x : List Bool, x.length = n → fG3 x G = ev c x) (L : List (List Bool)) (hD : Dist L)
    (hL : ∀ S, S ∈ L → S.length = n ∧ c S = true) : L.length ≤ sumPow G := by
  rw [← len_all G]
  refine sub_len L (allIvl G) hD (fun S hS => ?_)
  obtain ⟨g, hg, hb⟩ := mono_in_gate3 n G hG c hc S (hL S hS).1 (hL S hS).2
  exact mem_all S G g hg hb

end LibAccAnfIvl

#print axioms LibAccAnfIvl.len_mapF
#print axioms LibAccAnfIvl.len_app
#print axioms LibAccAnfIvl.len_ivl
#print axioms LibAccAnfIvl.mem_mapF
#print axioms LibAccAnfIvl.mem_app_l
#print axioms LibAccAnfIvl.mem_app_r
#print axioms LibAccAnfIvl.mem_ivl
#print axioms LibAccAnfIvl.len_all
#print axioms LibAccAnfIvl.mem_all
#print axioms LibAccAnfIvl.monos_le_sum
