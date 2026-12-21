/-
  lib/acc/AccSatCostB5.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  fifth piece of the counted build (AccSatCostB): the code-level seed list of one prime, mapL (vecsC F k E n)
  (tupL (prodL els els) t), with the counts of AccSatCostB3 (pairs, tuples, map) and AccSatCostB4 (field vectors).
    AllT, allT_app, allT_bind, allT_map, tup_len   every tuple of tupL L t has length t
    mapC_le_on      a cost bound that holds on every element of the list
    seed_code_le    count ≤ 2m^2 + 2(t+1)(m·m)^t + (m·m)^t·(t·(n·Cc k E n) + 1), m = |els| ≥ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB4

namespace LibAccSatCostB5
open LibAccSmallBias LibAccFqRounds LibAccProdBad LibAccSatCostB2 LibAccSatCostB3 LibAccSatCostB4
  LibKumTower LibAccFieldTable LibAccFieldBits LibAccSeedCode LibAccCodeCost

/-- every element satisfies P. -/
def AllT {A : Type} (P : A → Prop) : List A → Prop
  | [] => True
  | a :: l => P a ∧ AllT P l

theorem allT_app {A : Type} (P : A → Prop) : ∀ l m : List A, AllT P l → AllT P m → AllT P (l ++ m)
  | [], _, _, hm => hm
  | _ :: l, m, ⟨ha, hl⟩, hm => ⟨ha, allT_app P l m hl hm⟩

theorem allT_bind {A B : Type} (P : B → Prop) (f : A → List B) (h : ∀ a, AllT P (f a)) : ∀ l : List A, AllT P (bindL f l)
  | [] => trivial
  | a :: l => allT_app P (f a) (bindL f l) (h a) (allT_bind P f h l)

theorem allT_map {A B : Type} (P : B → Prop) (f : A → B) (Q : A → Prop) (h : ∀ a, Q a → P (f a)) :
    ∀ l : List A, AllT Q l → AllT P (mapL f l)
  | [], _ => trivial
  | a :: l, ⟨ha, hl⟩ => ⟨h a ha, allT_map P f Q h l hl⟩

theorem tup_len {A : Type} (L : List A) : ∀ t, AllT (fun σ : List A => σ.length = t) (tupL L t)
  | 0 => ⟨rfl, trivial⟩
  | t + 1 => allT_bind _ _ (fun _ => allT_map _ _ _ (fun σ (h : σ.length = t) => congrArg (· + 1) h) _ (tup_len L t)) L

theorem mapC_le_on {A B : Type} (g : A → B) (c : A → Nat) (C : Nat) (P : A → Prop) (hc : ∀ a, P a → c a ≤ C) :
    ∀ l, AllT P l → (mapC g c l).2 ≤ cntL l * (C + 1)
  | [], _ => Nat.zero_le _
  | a :: l, ⟨ha, hl⟩ => by
    show (mapC g c l).2 + (c a + 1) ≤ (1 + sumS (fun _ => 1) l) * (C + 1)
    refine Nat.le_trans (Nat.add_le_add (mapC_le_on g c C P hc l hl) (Nat.succ_le_succ (hc a ha))) (Nat.le_of_eq ?_)
    show cntL l * (C + 1) + (C + 1) = (1 + cntL l) * (C + 1)
    generalize cntL l = u
    lib_nat

/-- **The counted code-level seed list of one prime.** -/
theorem seed_code_le {R : Type} (F : FFData R) (k E n t : Nat) (els : List Nat) (hm : 1 ≤ cntL els) :
    (prodPC els els).2 + (tupC (prodPC els els).1 t).2 +
        (mapC (vecsC F k E n) (fun τ => (vecsCc F k E n τ).2) (tupC (prodPC els els).1 t).1).2 ≤
      2 * (cntL els * cntL els) + 2 * (t + 1) * (cntL els * cntL els) ^ t +
        (cntL els * cntL els) ^ t * (t * (n * Cc k E n) + 1) := by
  have hp : cntL (prodL els els) = cntL els * cntL els := len_prodP els els
  have h1 : 1 ≤ cntL (prodL els els) := by
    rw [hp]; exact Nat.le_trans hm (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hm))
  have h2 := tup_le (prodL els els) h1 t
  rw [hp] at h2
  have hall : AllT (fun σ : List (Nat × Nat) => σ.length = t) (tupC (prodL els els) t).1 := by
    rw [tup_val]; exact tup_len _ t
  have h3 := mapC_le_on (vecsC F k E n) (fun τ => (vecsCc F k E n τ).2) (t * (n * Cc k E n)) _
    (fun τ (hτ : τ.length = t) => by rw [← hτ]; exact vecs_le F k E n τ) _ hall
  have h4 : cntL (tupC (prodL els els) t).1 = (cntL els * cntL els) ^ t := by rw [tup_val, LibAccSatCostB3.len_tup, hp]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) h2)
    (Nat.le_trans h3 (Nat.le_of_eq (congrArg (fun z => z * (t * (n * Cc k E n) + 1)) h4)))

end LibAccSatCostB5

#print axioms LibAccSatCostB5.allT_app
#print axioms LibAccSatCostB5.allT_bind
#print axioms LibAccSatCostB5.allT_map
#print axioms LibAccSatCostB5.tup_len
#print axioms LibAccSatCostB5.mapC_le_on
#print axioms LibAccSatCostB5.seed_code_le
