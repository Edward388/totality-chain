/-
  lib/KumUnits.lean — T46 shared library (G1589a): complete duplicate-free element lists of TP R N = R^(N+1)
  (the carrier of LibKumRing.kumR), built from a complete duplicate-free list of R, with their length |R|^(N+1).

    prodL, mem_prodL, dist_prodL, len_prodL    product lists (own append/length lemmas, no List.length_append)
    allTP, mem_allTP, dist_allTP, len_allTP    all elements of TP R N
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPoly
import lib.Poly

namespace LibKumUnits
open LibTPoly

variable {A B : Type}

def app : List A → List A → List A
  | [], m => m
  | a :: l, m => a :: app l m

def len : List A → Nat
  | [] => 0
  | _ :: l => len l + 1

theorem len_app : ∀ l m : List A, len (app l m) = len l + len m
  | [], m => by show len m = 0 + len m; rw [Nat.zero_add]
  | _ :: l, m => by show len (app l m) + 1 = len l + 1 + len m; rw [len_app l m]; lib_nat

theorem mem_app_l {x : A} : ∀ {l : List A} (m : List A), x ∈ l → x ∈ app l m
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, m, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l m h')

theorem mem_app_r {x : A} : ∀ (l : List A) {m : List A}, x ∈ m → x ∈ app l m
  | [], _, h => h
  | _ :: l, _, h => List.Mem.tail _ (mem_app_r l h)

theorem mem_app_inv {x : A} : ∀ {l m : List A}, x ∈ app l m → x ∈ l ∨ x ∈ m
  | [], _, h => Or.inr h
  | a :: l, m, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_inv h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h1 => exact Or.inr h1

def pairs (a : A) : List B → List (A × B)
  | [] => []
  | b :: l => (a, b) :: pairs a l

def prodL : List A → List B → List (A × B)
  | [], _ => []
  | a :: l, m => app (pairs a m) (prodL l m)

theorem len_pairs (a : A) : ∀ m : List B, len (pairs a m) = len m
  | [] => rfl
  | _ :: m => by show len (pairs a m) + 1 = len m + 1; rw [len_pairs a m]

theorem len_prodL (m : List B) : ∀ l : List A, len (prodL l m) = len l * len m
  | [] => by show 0 = 0 * len m; rw [Nat.zero_mul]
  | _ :: l => by
    show len (app (pairs _ m) (prodL l m)) = (len l + 1) * len m
    rw [len_app, len_pairs, len_prodL m l]; lib_nat

theorem mem_pairs (a : A) {b : B} : ∀ {m : List B}, b ∈ m → (a, b) ∈ pairs a m
  | [], h => absurd h List.not_mem_nil
  | _ :: m, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_pairs a h')

theorem mem_pairs_inv {a : A} {x : A × B} : ∀ {m : List B}, x ∈ pairs a m → x.1 = a ∧ x.2 ∈ m
  | [], h => absurd h List.not_mem_nil
  | b :: m, h => by
    cases h with
    | head => exact ⟨rfl, List.Mem.head _⟩
    | tail _ h' =>
      obtain ⟨e1, e2⟩ := mem_pairs_inv h'
      exact ⟨e1, List.Mem.tail _ e2⟩

theorem mem_prodL {a : A} {b : B} {m : List B} (hb : b ∈ m) : ∀ {l : List A}, a ∈ l → (a, b) ∈ prodL l m
  | [], h => absurd h List.not_mem_nil
  | _ :: l, h => by
    cases h with
    | head => exact mem_app_l _ (mem_pairs _ hb)
    | tail _ h' => exact mem_app_r _ (mem_prodL hb h')

theorem mem_prodL_inv {x : A × B} {m : List B} : ∀ {l : List A}, x ∈ prodL l m → x.1 ∈ l ∧ x.2 ∈ m
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    cases mem_app_inv h with
    | inl h1 =>
      obtain ⟨e1, e2⟩ := mem_pairs_inv h1
      exact ⟨by rw [e1]; exact List.Mem.head _, e2⟩
    | inr h1 =>
      obtain ⟨e1, e2⟩ := mem_prodL_inv h1
      exact ⟨List.Mem.tail _ e1, e2⟩

theorem dist_app : ∀ {l m : List A}, LibPoly.Dist l → LibPoly.Dist m → (∀ x, x ∈ l → x ∈ m → False) →
    LibPoly.Dist (app l m)
  | [], _, _, hm, _ => hm
  | a :: l, m, hl, hm, hx => by
    refine ⟨fun b hb e => ?_, dist_app hl.2 hm (fun x h1 h2 => hx x (List.Mem.tail _ h1) h2)⟩
    cases mem_app_inv hb with
    | inl h1 => exact hl.1 b h1 e
    | inr h1 => exact hx a (List.Mem.head _) (e ▸ h1)

theorem dist_pairs (a : A) : ∀ {m : List B}, LibPoly.Dist m → LibPoly.Dist (pairs a m)
  | [], _ => trivial
  | b :: m, hm => by
    refine ⟨fun x hx e => ?_, dist_pairs a hm.2⟩
    obtain ⟨_, e2⟩ := mem_pairs_inv hx
    exact hm.1 x.2 e2 (by rw [e])

theorem dist_prodL {m : List B} (hm : LibPoly.Dist m) : ∀ {l : List A}, LibPoly.Dist l → LibPoly.Dist (prodL l m)
  | [], _ => trivial
  | a :: l, hl => by
    refine dist_app (dist_pairs a hm) (dist_prodL hm hl.2) (fun x h1 h2 => ?_)
    obtain ⟨e1, _⟩ := mem_pairs_inv h1
    obtain ⟨f1, _⟩ := mem_prodL_inv h2
    exact hl.1 x.1 f1 e1

variable {R : Type}

def allTP (els : List R) : (N : Nat) → List (TP R N)
  | 0 => els
  | N + 1 => prodL els (allTP els N)

theorem mem_allTP {els : List R} (h : ∀ a, a ∈ els) : ∀ (N : Nat) (x : TP R N), x ∈ allTP els N
  | 0, x => h x
  | N + 1, x => mem_prodL (mem_allTP h N x.2) (h x.1)

theorem dist_allTP {els : List R} (h : LibPoly.Dist els) : ∀ N : Nat, LibPoly.Dist (allTP els N)
  | 0 => h
  | N + 1 => dist_prodL (dist_allTP h N) h

theorem len_allTP (els : List R) : ∀ N : Nat, len (allTP els N) = len els ^ (N + 1)
  | 0 => by show len els = 1 * len els; rw [Nat.one_mul]
  | N + 1 => by
    show len (prodL els (allTP els N)) = len els ^ (N + 1) * len els
    rw [len_prodL, len_allTP els N, Nat.mul_comm]

/-! ### Removing the zero element -/

def decTP [DecidableEq R] : (N : Nat) → DecidableEq (TP R N)
  | 0 => fun a b => (inferInstance : DecidableEq R) a b
  | N + 1 => fun a b =>
    match (inferInstance : DecidableEq R) a.1 b.1, decTP N a.2 b.2 with
    | isTrue h1, isTrue h2 => isTrue (by
        show (a.1, a.2) = (b.1, b.2); rw [h1, h2])
    | isFalse h1, _ => isFalse (fun e => h1 (congrArg Prod.fst e))
    | _, isFalse h2 => isFalse (fun e => h2 (congrArg Prod.snd e))

def erase {T : Type} (d : DecidableEq T) (z : T) : List T → List T
  | [] => []
  | a :: l => cond (@decide (a = z) (d a z)) (erase d z l) (a :: erase d z l)

theorem dec_t {T : Type} (d : DecidableEq T) {a z : T} (h : @decide (a = z) (d a z) = true) : a = z :=
  @of_decide_eq_true _ (d a z) h
theorem dec_f {T : Type} (d : DecidableEq T) {a z : T} (h : @decide (a = z) (d a z) = false) : a ≠ z :=
  @of_decide_eq_false _ (d a z) h

theorem mem_erase {T : Type} (d : DecidableEq T) (z : T) {x : T} (hx : x ≠ z) : ∀ {l : List T}, x ∈ l → x ∈ erase d z l
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    show x ∈ cond (@decide (a = z) (d a z)) (erase d z l) (a :: erase d z l)
    cases e : @decide (a = z) (d a z) with
    | true =>
      cases h with
      | head => exact absurd (dec_t d e) hx
      | tail _ h' => exact mem_erase d z hx h'
    | false =>
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_erase d z hx h')

theorem mem_erase_inv {T : Type} (d : DecidableEq T) (z : T) {x : T} : ∀ {l : List T}, x ∈ erase d z l → x ∈ l
  | [], h => h
  | a :: l, h => by
    have h' : x ∈ cond (@decide (a = z) (d a z)) (erase d z l) (a :: erase d z l) := h
    cases e : @decide (a = z) (d a z) with
    | true => rw [e] at h'; exact List.Mem.tail _ (mem_erase_inv d z h')
    | false =>
      rw [e] at h'
      cases h' with
      | head => exact List.Mem.head _
      | tail _ h'' => exact List.Mem.tail _ (mem_erase_inv d z h'')

theorem dist_erase {T : Type} (d : DecidableEq T) (z : T) : ∀ {l : List T}, LibPoly.Dist l → LibPoly.Dist (erase d z l)
  | [], _ => trivial
  | a :: l, hl => by
    show LibPoly.Dist (cond (@decide (a = z) (d a z)) (erase d z l) (a :: erase d z l))
    cases e : @decide (a = z) (d a z) with
    | true => exact dist_erase d z hl.2
    | false => exact ⟨fun b hb => hl.1 b (mem_erase_inv d z hb), dist_erase d z hl.2⟩

theorem erase_absent {T : Type} (d : DecidableEq T) (z : T) : ∀ {l : List T}, (z ∈ l → False) → erase d z l = l
  | [], _ => rfl
  | a :: l, h => by
    show cond (@decide (a = z) (d a z)) (erase d z l) (a :: erase d z l) = a :: l
    cases e : @decide (a = z) (d a z) with
    | true => exact absurd (by rw [← dec_t d e]; exact List.Mem.head _) h
    | false => show a :: erase d z l = a :: l; rw [erase_absent d z (fun h' => h (List.Mem.tail _ h'))]

theorem len_erase {T : Type} (d : DecidableEq T) (z : T) : ∀ {l : List T}, z ∈ l → LibPoly.Dist l → len (erase d z l) + 1 = len l
  | [], h, _ => absurd h List.not_mem_nil
  | a :: l, h, hl => by
    show len (cond (@decide (a = z) (d a z)) (erase d z l) (a :: erase d z l)) + 1 = len l + 1
    cases e : @decide (a = z) (d a z) with
    | true =>
      have hz : z ∈ l → False := fun hz => hl.1 z hz (dec_t d e).symm
      show len (erase d z l) + 1 = len l + 1
      rw [erase_absent d z hz]
    | false =>
      cases h with
      | head => exact absurd rfl (dec_f d e)
      | tail _ h' => show len (erase d z l) + 1 + 1 = len l + 1; rw [len_erase d z h' hl.2]

end LibKumUnits

#print axioms LibKumUnits.len_prodL
#print axioms LibKumUnits.dist_prodL
#print axioms LibKumUnits.mem_allTP
#print axioms LibKumUnits.dist_allTP
#print axioms LibKumUnits.len_allTP
#print axioms LibKumUnits.decTP
#print axioms LibKumUnits.mem_erase
#print axioms LibKumUnits.dist_erase
#print axioms LibKumUnits.len_erase

#print axioms LibKumUnits.len_app
#print axioms LibKumUnits.mem_app_l
#print axioms LibKumUnits.mem_app_r
#print axioms LibKumUnits.mem_app_inv
#print axioms LibKumUnits.len_pairs
#print axioms LibKumUnits.mem_pairs
#print axioms LibKumUnits.mem_pairs_inv
#print axioms LibKumUnits.mem_prodL
#print axioms LibKumUnits.mem_prodL_inv
#print axioms LibKumUnits.dist_app
#print axioms LibKumUnits.dist_pairs
#print axioms LibKumUnits.dec_t
#print axioms LibKumUnits.dec_f
#print axioms LibKumUnits.mem_erase_inv
#print axioms LibKumUnits.erase_absent
