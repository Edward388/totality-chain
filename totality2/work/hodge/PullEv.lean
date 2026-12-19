/-
  hodge/PullEv.lean — HODGE goal HC-T3c-3e (the pulled-back term as a determinant of evaluated symbols): the
  determinant in pullTerm sigma tau t n is gdet d of the symbol matrix symRows sigma tau (rows (false, j, b) for
  j in I and (true, j, b) for j in J, b < d) evaluated by eT sigma t n ((false, j, b) is the j-th coordinate of
  the b-th derivative at approximation index n, (true, j, b) its conjugate), so hodge/GDet applies to two
  parameter points t, t'. Conjugation keeps componentwise bounds and commutes with differences.
    map_map, map_congr, map_append, len_append   list lemmas (no function extensionality)
    eT, symRows, pull_ev             the evaluation, the symbol matrix and the statement
    len_rows                         the symbol matrix has |I| + |J| rows
    gbd_conj, conj_sub               conjugation and bounds
  Lean 4 core plus hodge/GDet. Proofs by hand.
-/
import hodge.GDet

namespace PullEv
open Open.HodgeF LibRat Open.RQ LibRing BdLip GBd GDet

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem map_map {α β γ : Type} (f : α → β) (g : β → γ) : ∀ l : List α, (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | x :: l => by
    show g (f x) :: (l.map f).map g = g (f x) :: l.map (fun x => g (f x))
    rw [map_map f g l]

theorem map_congr {α β : Type} (f g : α → β) (h : ∀ x, f x = g x) : ∀ l : List α, l.map f = l.map g
  | [] => rfl
  | x :: l => by
    show f x :: l.map f = g x :: l.map g
    rw [h x, map_congr f g h l]

theorem map_append {α β : Type} (f : α → β) : ∀ l1 l2 : List α, (l1 ++ l2).map f = l1.map f ++ l2.map f
  | [], _ => rfl
  | x :: l1, l2 => by
    show f x :: (l1 ++ l2).map f = f x :: (l1.map f ++ l2.map f)
    rw [map_append f l1 l2]

/-- The evaluation of a symbol at the parameter point t and approximation index n. -/
def eT (σ : SSimplex) (t : List Q) (n : Nat) : Bool × Nat × Nat → GQ
  | (false, j, b) => nthD (σ.der b t) j zeroC n
  | (true, j, b) => gconj (nthD (σ.der b t) j zeroC n)

/-- The symbol matrix of the determinant of a term. -/
def symRows (σ : SSimplex) (τ : FTerm) : List (List (Bool × Nat × Nat)) :=
  τ.I.map (fun j => (List.range σ.d).map (fun b => (false, j, b))) ++
    τ.J.map (fun j => (List.range σ.d).map (fun b => (true, j, b)))

theorem ev_rows (σ : SSimplex) (τ : FTerm) (t : List Q) (n : Nat) :
    ev (eT σ t n) (symRows σ τ)
      = τ.I.map (fun j => (List.range σ.d).map (fun b => nthD (σ.der b t) j zeroC n)) ++
        τ.J.map (fun j => (List.range σ.d).map (fun b => gconj (nthD (σ.der b t) j zeroC n))) := by
  unfold ev symRows
  rw [map_append, map_map, map_map]
  rw [map_congr (fun x => ((List.range σ.d).map (fun b => (false, x, b))).map (eT σ t n))
      (fun j => (List.range σ.d).map (fun b => nthD (σ.der b t) j zeroC n))
      (fun x => map_map _ _ (List.range σ.d)) τ.I,
    map_congr (fun x => ((List.range σ.d).map (fun b => (true, x, b))).map (eT σ t n))
      (fun j => (List.range σ.d).map (fun b => gconj (nthD (σ.der b t) j zeroC n)))
      (fun x => map_map _ _ (List.range σ.d)) τ.J]

/-- **The pulled-back term is the coefficient times the determinant of the evaluated symbol matrix.** -/
theorem pull_ev (σ : SSimplex) (τ : FTerm) (t : List Q) (n : Nat) :
    pullTerm σ τ t n = gmul (τ.coef ((σ.map t).map (fun c => c n))) (gdet σ.d (ev (eT σ t n) (symRows σ τ))) := by
  rw [ev_rows]
  rfl

theorem len_append {α : Type} : ∀ l1 l2 : List α, (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add l2.length).symm
  | _ :: l1, l2 => by
    show (l1 ++ l2).length + 1 = (l1.length + 1) + l2.length
    rw [len_append l1 l2, Nat.add_right_comm]

theorem len_rows (σ : SSimplex) (τ : FTerm) : (symRows σ τ).length = τ.I.length + τ.J.length := by
  unfold symRows
  rw [len_append, len_map, len_map]

theorem gbd_conj (z : GQ) (L : Q) (h : GBd z L) : GBd (gconj z) L :=
  ⟨h.1, bd_neg z.2 L h.2⟩

theorem conj_sub (a b : GQ) : gsub (gconj a) (gconj b) = gconj (gsub a b) :=
  g_ext _ _ rfl (show A (N a.2) (N (N b.2)) = N (A a.2 (N b.2)) by lib_ring)

end PullEv

#print axioms PullEv.map_map
#print axioms PullEv.map_congr
#print axioms PullEv.map_append
#print axioms PullEv.eT
#print axioms PullEv.symRows
#print axioms PullEv.ev_rows
#print axioms PullEv.pull_ev
#print axioms PullEv.len_append
#print axioms PullEv.len_rows
#print axioms PullEv.gbd_conj
#print axioms PullEv.conj_sub
