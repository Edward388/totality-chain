/-
  lib/acc/AccSatCostB21.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  twenty-first piece of the counted build (AccSatCostB): the seed list of one prime counted on codes. The field elements
  are written as their codes (one cell each), then pairs, tuples and coefficient vectors are formed on codes
  (AccSatCostB3–B5); the result is the seed list on field elements (seedF form) by the coding lemma vecs_code.
    map_bind, map_map, map_congr, prod_map, tup_map     list lemmas (no funext)
    seed_code             mapL (vecsC F k E n) (tupL (prodL codes codes) t) = mapL (vecsT …) (tupL (prodL els els) t)
    seedFC, seedFC_val, seedFC_le   counted seed list: value as above, cost ≤ |els| + seed_code_le bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB20

namespace LibAccSatCostB21
open LibAccSmallBias LibAccFqRounds LibAccProdBad LibAccSatCostB2 LibAccSatCostB3 LibAccSatCostB4 LibAccSatCostB5
  LibKumTower LibAccFieldTable LibAccSeedCode LibAccFqOr LibAccCodeCost

theorem map_app {A B : Type} (f : A → B) : ∀ l m : List A, mapL f (l ++ m) = mapL f l ++ mapL f m
  | [], _ => rfl
  | a :: l, m => congrArg (f a :: ·) (map_app f l m)

theorem map_bind {A B C : Type} (f : B → C) (g : A → List B) : ∀ l : List A,
    mapL f (bindL g l) = bindL (fun a => mapL f (g a)) l
  | [] => rfl
  | a :: l => by
    show mapL f (g a ++ bindL g l) = mapL f (g a) ++ bindL (fun a => mapL f (g a)) l
    rw [map_app, map_bind f g l]

theorem map_map {A B C : Type} (f : B → C) (g : A → B) : ∀ l : List A, mapL f (mapL g l) = mapL (fun a => f (g a)) l
  | [] => rfl
  | a :: l => congrArg (f (g a) :: ·) (map_map f g l)

theorem map_congr {A B : Type} (f g : A → B) (h : ∀ a, f a = g a) : ∀ l : List A, mapL f l = mapL g l
  | [] => rfl
  | a :: l => by show f a :: mapL f l = g a :: mapL g l; rw [h a, map_congr f g h l]

theorem bind_congr {A B : Type} (f g : A → List B) (h : ∀ a, f a = g a) : ∀ l : List A, bindL f l = bindL g l
  | [] => rfl
  | a :: l => by show f a ++ bindL f l = g a ++ bindL g l; rw [h a, bind_congr f g h l]

theorem bind_map {A B C : Type} (g : B → List C) (f : A → B) : ∀ l : List A, bindL g (mapL f l) = bindL (fun a => g (f a)) l
  | [] => rfl
  | a :: l => by show g (f a) ++ bindL g (mapL f l) = g (f a) ++ _; rw [bind_map g f l]

theorem prod_map {A B : Type} (f : A → B) (xs ys : List A) :
    prodL (mapL f xs) (mapL f ys) = mapL (fun p : A × A => (f p.1, f p.2)) (prodL xs ys) := by
  unfold prodL
  rw [bind_map, map_bind]
  refine bind_congr _ _ (fun x => ?_) xs
  rw [map_map, map_map]

theorem tup_map {A B : Type} (f : A → B) (L : List A) : ∀ t, tupL (mapL f L) t = mapL (mapL f) (tupL L t)
  | 0 => rfl
  | t + 1 => by
    show bindL (fun b => mapL (fun τ => b :: τ) (tupL (mapL f L) t)) (mapL f L) =
      mapL (mapL f) (bindL (fun a => mapL (fun τ => a :: τ) (tupL L t)) L)
    rw [bind_map, map_bind, tup_map f L t]
    refine bind_congr _ _ (fun a => ?_) L
    rw [map_map, map_map]
    exact map_congr _ _ (fun _ => rfl) _

variable {R : Type} (F : FFData R)

/-- the codes of the field elements. -/
def codes : List Nat := mapL (enc F) F.els

theorem seed_code (k E n t : Nat) :
    mapL (vecsC F k E n) (tupL (prodL (codes F) (codes F)) t) =
      mapL (@vecsT R F.dec F.K k E n) (tupL (prodL F.els F.els) t) := by
  unfold codes
  rw [prod_map, tup_map, map_map]
  exact map_congr _ _ (fun τ => vecs_code F k E n τ) _

/-- **counted seed list on codes.** -/
def seedFC (k E n t : Nat) : List (List (List Nat)) × Nat :=
  ((mapC (vecsC F k E n) (fun τ => (vecsCc F k E n τ).2) (tupC (prodPC (codes F) (codes F)).1 t).1).1,
   cntL F.els + (prodPC (codes F) (codes F)).2 + (tupC (prodPC (codes F) (codes F)).1 t).2 +
     (mapC (vecsC F k E n) (fun τ => (vecsCc F k E n τ).2) (tupC (prodPC (codes F) (codes F)).1 t).1).2)

theorem seedFC_val (k E n t : Nat) :
    (seedFC F k E n t).1 = mapL (@vecsT R F.dec F.K k E n) (tupL (prodL F.els F.els) t) := by
  show (mapC _ _ _).1 = _
  rw [map_val, tup_val, prodP_val, seed_code]

theorem cnt_map {A B : Type} (f : A → B) : ∀ l : List A, cntL (mapL f l) = cntL l
  | [] => rfl
  | a :: l => by
    show 1 + cntL (mapL f l) = 1 + cntL l
    rw [cnt_map f l]

theorem seedFC_le (k E n t : Nat) (hm : 1 ≤ cntL F.els) :
    (seedFC F k E n t).2 ≤ cntL F.els + (2 * (cntL F.els * cntL F.els) + 2 * (t + 1) * (cntL F.els * cntL F.els) ^ t +
        (cntL F.els * cntL F.els) ^ t * (t * (n * Cc k E n) + 1)) := by
  have hc : cntL (codes F) = cntL F.els := cnt_map _ _
  have h := seed_code_le F k E n t (codes F) (by rw [hc]; exact hm)
  rw [hc] at h
  show cntL F.els + (prodPC (codes F) (codes F)).2 + (tupC (prodPC (codes F) (codes F)).1 t).2 +
     (mapC (vecsC F k E n) (fun τ => (vecsCc F k E n τ).2) (tupC (prodPC (codes F) (codes F)).1 t).1).2 ≤ _
  rw [Nat.add_assoc, Nat.add_assoc]
  refine Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq ?_) h) _
  rw [Nat.add_assoc]

end LibAccSatCostB21

#print axioms LibAccSatCostB21.map_app
#print axioms LibAccSatCostB21.map_bind
#print axioms LibAccSatCostB21.map_map
#print axioms LibAccSatCostB21.map_congr
#print axioms LibAccSatCostB21.bind_congr
#print axioms LibAccSatCostB21.bind_map
#print axioms LibAccSatCostB21.prod_map
#print axioms LibAccSatCostB21.tup_map
#print axioms LibAccSatCostB21.seed_code
#print axioms LibAccSatCostB21.seedFC_val
#print axioms LibAccSatCostB21.cnt_map
#print axioms LibAccSatCostB21.seedFC_le
