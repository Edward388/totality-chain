/-
  lib/LLBound.lean — T46 shared library, cycle 673 (G508): algebraic skeleton of the sufficiency direction of Lucas–Lehmer.

    pairs, mem_pairs, len_pairs   list product (own app/row, without List.length_append)
    ll_bound   K finite (list m of all elements), 1 + 1 ≠ 0, s_n = 0 (s₀ = 4) ⇒ 2^{n+2} ≤ |m|²
  (With q ∣ M_p, K = ℤ/q, n = p − 2: 2^p ≤ q², hence q > √M_p — the basis for M_p prime.)
  Lean 4 core only, no axioms.
-/
import lib.UnitOrd

namespace LibLLBound
open DetChain LibRing LibLucasSeq LibLucasLehmer LibLucasEuler LibQuad LibQuadGen

def app {α : Type} : List α → List α → List α
  | [], l => l
  | a :: m, l => a :: app m l

def row {α : Type} (a : α) : List α → List (α × α)
  | [] => []
  | b :: l => (a, b) :: row a l

def pairs {α : Type} : List α → List α → List (α × α)
  | [], _ => []
  | a :: m, l => app (row a l) (pairs m l)

theorem len_app {α : Type} : ∀ (m l : List α), (app m l).length = m.length + l.length
  | [], l => (Nat.zero_add _).symm
  | a :: m, l => by show (app m l).length + 1 = (m.length + 1) + l.length; rw [len_app m l, Nat.succ_add]

theorem len_row {α : Type} (a : α) : ∀ l : List α, (row a l).length = l.length
  | [] => rfl
  | _ :: l => by show (row a l).length + 1 = l.length + 1; rw [len_row a l]

theorem len_pairs {α : Type} (l : List α) : ∀ m : List α, (pairs m l).length = m.length * l.length
  | [] => (Nat.zero_mul _).symm
  | a :: m => by
    show (app (row a l) (pairs m l)).length = (m.length + 1) * l.length
    rw [len_app, len_row, len_pairs l m, Nat.succ_mul, Nat.add_comm]

theorem mem_app_l {α : Type} (x : α) : ∀ (m l : List α), x ∈ m → x ∈ app m l
  | [], _, h => nomatch h
  | _ :: m, l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l x m l h')

theorem mem_app_r {α : Type} (x : α) : ∀ (m l : List α), x ∈ l → x ∈ app m l
  | [], _, h => h
  | _ :: m, l, h => List.Mem.tail _ (mem_app_r x m l h)

theorem mem_row {α : Type} (a b : α) : ∀ l : List α, b ∈ l → (a, b) ∈ row a l
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_row a b l h')

theorem mem_pairs {α : Type} (a b : α) (l : List α) (hb : b ∈ l) : ∀ m : List α, a ∈ m → (a, b) ∈ pairs m l
  | [], h => nomatch h
  | c :: m, h => by
    cases h with
    | head => exact mem_app_l _ _ _ (mem_row a b l hb)
    | tail _ h' => exact mem_app_r _ _ _ (mem_pairs a b l hb m h')

variable {R : Type} (K : CRing R)

/-- **Lucas–Lehmer bound:** if s_n = 0, then 2^{n+2} ≤ |K|². -/
theorem ll_bound [DecidableEq R] (h2 : K.add K.one K.one ≠ K.zero) (m : List R) (hm : ∀ r, r ∈ m) (n : Nat)
    (h0 : ll K (four K) n = K.zero) : 2 ^ (n + 2) ≤ m.length * m.length := by
  have h2L : (L3 K).add (L3 K).one (L3 K).one ≠ (L3 K).zero := fun e => h2 (congrArg Prod.fst e)
  obtain ⟨d, hd, hdl, hx⟩ := LibUnitOrd.unit_ord (L3 K) (om K) (omb K) (om_mul K) (pairs m m)
    (fun p => mem_pairs p.1 p.2 m (hm p.2) m (hm p.1))
  rw [len_pairs] at hdl
  exact Nat.le_trans ((LibUnitOrd.pepin (L3 K) h2L (om K) (n + 1) (ll_root K n h0)).2 d hd hx) hdl

end LibLLBound

#print axioms LibLLBound.len_pairs
#print axioms LibLLBound.mem_pairs
#print axioms LibLLBound.ll_bound

#print axioms LibLLBound.len_app
#print axioms LibLLBound.len_row
#print axioms LibLLBound.mem_app_l
#print axioms LibLLBound.mem_app_r
#print axioms LibLLBound.mem_row
