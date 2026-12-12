/-
  lang/PolyTop — top coefficients of products of coefficient lists (TowerExists step T4: a divisor of x − β has
  degree at most one). With TopAt l n c meaning coef l n = c and coef l m = 0 for m > n (found/Mot57.coef, any
  commutative ring):
    top_mul      TopAt p n c, TopAt q k e  ⇒  TopAt (p · q) (n + k) (c e)        (found/Mot58.mulR)
    top_ext      TopAt transfers along coefficient equality (found/Mot57.Ext)
    top_unique   TopAt l n c, TopAt l n' c', c ≠ 0, c' ≠ 0  ⇒  n = n'
  Lean 4 core plus found/Mot58, lib/Semi (lib_nat), lib/RingTac; proofs by hand, no axioms.
-/
import found.Mot58
import lib.Semi
import lib.RingTac

namespace PolyTop

open DetChain (CRing zero_mul')
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal mul_zero_l)

variable {R : Type} (K : CRing R)

/-- l has top coefficient c at index n (all later coefficients vanish). -/
@[reducible] def TopAt (l : List R) (n : Nat) (c : R) : Prop := coef K l n = c ∧ ∀ m : Nat, coef K l (m + n + 1) = K.zero

theorem zadd : ∀ k : Nat, 0 + k = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (zadd k)

/-- **the top coefficient of a product**. -/
theorem top_mul (q : List R) (k : Nat) (e : R) (hq : TopAt K q k e) :
    ∀ (p : List R) (n : Nat) (c : R), TopAt K p n c → TopAt K (mulR K p q) (n + k) (K.mul c e)
  | [], n, c, ⟨h1, _⟩ => by
    refine And.intro ?_ (fun _ => rfl)
    rw [← h1]
    exact (zero_mul' K e).symm
  | a :: p, 0, c, ⟨h1, h2⟩ => by
    have hz : Ext K p [] := fun j => h2 j
    have hc : ∀ i, coef K (K.zero :: mulR K p q) i = K.zero := fun i => by
      cases i with
      | zero => rfl
      | succ j => exact mul_zero_l K q p hz j
    have ha : a = c := h1
    rw [zadd k]
    refine And.intro ?_ (fun m => ?_)
    · show coef K (addR K (scal K a q) (K.zero :: mulR K p q)) k = _
      rw [coef_add, coef_scal, hc, hq.1, ha]
      lib_ring
    · show coef K (addR K (scal K a q) (K.zero :: mulR K p q)) (m + k + 1) = _
      rw [coef_add, coef_scal, hc, hq.2 m]
      lib_ring
  | a :: p, n + 1, c, ⟨h1, h2⟩ => by
    have ih := top_mul q k e hq p n c ⟨h1, fun m => h2 m⟩
    refine And.intro ?_ (fun m => ?_)
    · have e1 : n + 1 + k = (n + k) + 1 := by lib_nat
      show coef K (addR K (scal K a q) (K.zero :: mulR K p q)) (n + 1 + k) = _
      rw [e1, coef_add, coef_scal]
      have hq0 : coef K q (n + k + 1) = K.zero := hq.2 n
      show K.add (K.mul a (coef K q (n + k + 1))) (coef K (mulR K p q) (n + k)) = _
      rw [hq0, ih.1]
      lib_ring
    · have e1 : m + (n + 1 + k) + 1 = (m + n + 1) + k + 1 := by lib_nat
      have e3 : m + n + 1 + k = m + (n + k) + 1 := by lib_nat
      show coef K (addR K (scal K a q) (K.zero :: mulR K p q)) (m + (n + 1 + k) + 1) = _
      rw [e1, coef_add, coef_scal, hq.2 (m + n + 1)]
      show K.add (K.mul a K.zero) (coef K (mulR K p q) (m + n + 1 + k)) = _
      rw [e3, ih.2 m]
      lib_ring

/-- TopAt transfers along coefficient equality. -/
theorem top_ext (l l' : List R) (h : Ext K l l') (n : Nat) (c : R) (ht : TopAt K l n c) : TopAt K l' n c :=
  ⟨(h n).symm.trans ht.1, fun m => (h (m + n + 1)).symm.trans (ht.2 m)⟩

/-- n ≤ n' gives n' = n + r. -/
theorem exists_le {n n' : Nat} (h : n ≤ n') : ∃ r, n' = n + r :=
  Nat.le.rec (motive := fun m _ => ∃ r, m = n + r) ⟨0, rfl⟩
    (fun _ ih => match ih with
      | ⟨r, e⟩ => ⟨r + 1, congrArg Nat.succ e⟩) h

/-- one direction of uniqueness: a nonzero top at n' is not strictly above another top at n. -/
theorem top_le (l : List R) (n n' : Nat) (c c' : R) (ht : TopAt K l n c) (ht' : TopAt K l n' c')
    (hc' : c' = K.zero → False) (h : n + 1 ≤ n') : False := by
  cases exists_le h with
  | intro r e =>
    have e2 : n' = r + n + 1 := e.trans (by lib_nat)
    apply hc'
    rw [← ht'.1, e2]
    exact ht.2 r

/-- **uniqueness of the top index** for nonzero top coefficients. -/
theorem top_unique (l : List R) (n n' : Nat) (c c' : R) (ht : TopAt K l n c) (ht' : TopAt K l n' c')
    (hc : c = K.zero → False) (hc' : c' = K.zero → False) : n = n' :=
  match Nat.decEq n n' with
  | isTrue h => h
  | isFalse hne =>
    match Nat.lt_or_ge n n' with
    | Or.inl hl => (top_le K l n n' c c' ht ht' hc' hl).elim
    | Or.inr hg => (top_le K l n' n c' c ht' ht hc (Nat.lt_of_le_of_ne hg (fun e => hne e.symm))).elim

end PolyTop

#print axioms PolyTop.zadd
#print axioms PolyTop.top_mul
#print axioms PolyTop.top_ext
#print axioms PolyTop.exists_le
#print axioms PolyTop.top_le
#print axioms PolyTop.top_unique
