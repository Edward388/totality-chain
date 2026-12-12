/-
  lang/PointUniq — T51 / G4 (b1) at all n, (sw4 s1) uniqueness of the lattice of a vector: **let w = (x g, x h + y k)
  = (x′ g′, x′ h′ + y′ k′) for two j-stable HNF lattices (g, c, m), (g′, c′, m′) with g, g′ primary, N g · m = N g′ · m′,
  c = (a, b), c′ = (a′, b′) reduced residues (0 ≤ a, b < m, m | N c + 1) and N x + N u = m k, N x′ + N u′ = m′ k
  (k = 1, or k = 2 with m, m′ odd).  Then the two tuples coincide.**
  Q(x, y) = k (hi_val) gives a Bezout pair (lang/QBezout; k = 2: lang/Coprime2), so g′ = ±g (lang/QGUniqB), = g as both
  are primary (Prim11.unit_one11); m′ = m; c′ ≡ c mod m (lang/QCUniqB) so c′ = c (lang/CRedUniq); x′ = x and y′ = y by
  cancellation (lang/VecGcd, lang/YUniq).
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import lang.QGUniqB
import lang.QCUniqB
import lang.QGUniq
import lang.Coprime2
import lang.CRedUniq
import lang.YUniq
import lang.VecGcd
import lang.Prim11
import lang.HeckeInert
import lang.QSplit
import lib.RingTac
import lib.IntRing

namespace PointUniq

open Euc11 (en)
open HermRed (ml cj)
open HermChange (Hi add)

local notation "𝕆" => Ring11.ring11 LibInt.intR

/-- the residue c = (a, b). -/
def cOf (a b : Nat) : Int × Int := (Int.ofNat a, Int.ofNat b)

/-- second coordinate x h + y k of the lattice vector. -/
def W2 (g c x y : Int × Int) (m : Int) : Int × Int :=
  add (ml x (HnfUnimod.neg (ml (cj c) (cj g)))) (ml y (ml (m, 0) (cj g)))

/-- **m Q(x, y) = N x + N u = m k ⇒ Q(x, y) = k.** -/
theorem hi_val (c x y : Int × Int) (M : Nat) (t k : Int) (ht : en c + 1 = Int.ofNat (M + 1) * t)
    (hv : en x + en (QSplit.u x y c (Int.ofNat (M + 1))) = Int.ofNat (M + 1) * k) :
    Hi t (HnfUnimod.neg c) (Int.ofNat (M + 1)) x y = k := by
  have s := QSplit.split x y c (Int.ofNat (M + 1)) t
  have h2 : Int.ofNat (M + 1) * t - en c = 1 := by
    rw [← ht]
    lib_int
  rw [h2] at s
  apply HeckeInert.int_cancel' _ k M
  generalize Hi t (HnfUnimod.neg c) (Int.ofNat (M + 1)) x y = H at s ⊢
  generalize en x = E1 at s hv ⊢
  generalize en (QSplit.u x y c (Int.ofNat (M + 1))) = E2 at s hv ⊢
  calc H * Int.ofNat (M + 1) = Int.ofNat (M + 1) * H := by lib_int
    _ = E2 + E1 * 1 := s
    _ = E1 + E2 := by lib_int
    _ = Int.ofNat (M + 1) * k := hv
    _ = k * Int.ofNat (M + 1) := by lib_int

/-- **a Bezout pair for (x, u).** -/
theorem bezout (c x y : Int × Int) (M : Nat) (t k : Int) (ht : en c + 1 = Int.ofNat (M + 1) * t)
    (hv : en x + en (QSplit.u x y c (Int.ofNat (M + 1))) = Int.ofNat (M + 1) * k)
    (hk : k = 1 ∨ (k = 2 ∧ ∃ i : Int, Int.ofNat (M + 1) = 2 * i + 1)) :
    ∃ A B : Int × Int, (𝕆).add ((𝕆).mul x A) ((𝕆).mul (QSplit.u x y c (Int.ofNat (M + 1))) B) = (𝕆).one := by
  have hq := hi_val c x y M t k ht hv
  have bz := QBezout.bez x y c (Int.ofNat (M + 1)) t
  rw [hq] at bz
  rw [JStabAsm.ml_eq, JStabAsm.ml_eq] at bz
  cases hk with
  | inl h1 =>
    rw [h1] at bz
    exact ⟨cj (QBezout.A x y c t), y, bz⟩
  | inr h2 =>
    obtain ⟨e2, i, hi⟩ := h2
    rw [e2] at bz hv
    have hn : en x + en (QSplit.u x y c (Int.ofNat (M + 1))) = 2 * Int.ofNat (M + 1) := by
      rw [hv]; lib_int
    exact Coprime2.coprime2 x _ _ y (Int.ofNat (M + 1)) i bz hn hi

theorem neg_ring (g : Int × Int) : HnfUnimod.neg g = (𝕆).mul (-1, 0) g :=
  Prod.ext (show -g.1 = (-1) * g.1 + -((0 * g.2 + 0 * g.2) + 0 * g.2) by lib_int)
    (show -g.2 = ((-1) * g.2 + 0 * g.1) + 0 * g.2 by lib_int)

/-- **two primary associates are equal.** -/
theorem prim_pm (g g' : Int × Int) (pg : Prim11.Prim11 g) (pg' : Prim11.Prim11 g')
    (h : g' = g ∨ g' = HnfUnimod.neg g) : g' = g := by
  cases h with
  | inl h1 => exact h1
  | inr h2 =>
    rw [h2, neg_ring] at pg'
    have e := Prim11.unit_one11 (-1, 0) g rfl pg pg'
    have e1 : Int.negSucc 0 = Int.ofNat 1 := congrArg Prod.fst e
    exact Int.noConfusion e1

/-- **uniqueness of (g, m, c, x, y).** -/
theorem uniq (g g' x y x' y' : Int × Int) (M M' a b a' b' : Nat) (k : Int)
    (hk : k = 1 ∨ (k = 2 ∧ ∃ i : Int, Int.ofNat (M + 1) = 2 * i + 1))
    (hk' : k = 1 ∨ (k = 2 ∧ ∃ i : Int, Int.ofNat (M' + 1) = 2 * i + 1))
    (pg : Prim11.Prim11 g) (pg' : Prim11.Prim11 g') (hg : en g ≠ 0)
    (hnorm : en g * Int.ofNat (M + 1) = en g' * Int.ofNat (M' + 1))
    (ha : a < M + 1) (hb : b < M + 1) (ha' : a' < M' + 1) (hb' : b' < M' + 1)
    (ht : ∃ t, en (cOf a b) + 1 = Int.ofNat (M + 1) * t) (ht' : ∃ t, en (cOf a' b') + 1 = Int.ofNat (M' + 1) * t)
    (hv : en x + en (QSplit.u x y (cOf a b) (Int.ofNat (M + 1))) = Int.ofNat (M + 1) * k)
    (hv' : en x' + en (QSplit.u x' y' (cOf a' b') (Int.ofNat (M' + 1))) = Int.ofNat (M' + 1) * k)
    (e1 : ml x g = ml x' g')
    (e2 : W2 g (cOf a b) x y (Int.ofNat (M + 1)) = W2 g' (cOf a' b') x' y' (Int.ofNat (M' + 1))) :
    g' = g ∧ M' = M ∧ a' = a ∧ b' = b ∧ x' = x ∧ y' = y := by
  obtain ⟨t, ht0⟩ := ht
  obtain ⟨t', ht0'⟩ := ht'
  obtain ⟨A, B, bz⟩ := bezout _ x y M t k ht0 hv hk
  obtain ⟨A', B', bz'⟩ := bezout _ x' y' M' t' k ht0' hv' hk'
  have hgg := prim_pm g g' pg pg'
    (QGUniqB.g_unique_b g (cOf a b) g' (cOf a' b') x y x' y' A B A' B' _ _ bz bz' hg e1 e2)
  rw [hgg] at hnorm e1 e2 ⊢
  have hM : M' = M := by
    have z : en g * (Int.ofNat (M + 1) - Int.ofNat (M' + 1)) = 0 := by
      generalize en g = G at hnorm ⊢
      calc G * (Int.ofNat (M + 1) - Int.ofNat (M' + 1)) = G * Int.ofNat (M + 1) - G * Int.ofNat (M' + 1) := by lib_int
        _ = G * Int.ofNat (M' + 1) - G * Int.ofNat (M' + 1) := by rw [hnorm]
        _ = 0 := by lib_int
    cases LibInt.int_noZD _ _ z with
    | inl h0 => exact absurd h0 hg
    | inr h0 =>
      have h0' : Int.ofNat (M + 1) - Int.ofNat (M' + 1) = 0 := h0
      have e : Int.ofNat (M' + 1) = Int.ofNat (M + 1) :=
        calc Int.ofNat (M' + 1) = Int.ofNat (M' + 1) + (Int.ofNat (M + 1) - Int.ofNat (M' + 1)) := by rw [h0']; lib_int
          _ = Int.ofNat (M + 1) := by lib_int
      exact Nat.succ.inj (Int.ofNat.inj e)
  rw [hM] at ha' hb' ht0' hv' e2 bz' ⊢
  obtain ⟨W, hW⟩ := QCUniqB.c_unique_b g (cOf a b) (cOf a' b') x y x' y' A B _ t t' bz ht0 ht0' hg e1 e2
  obtain ⟨h1, h2⟩ := CRedUniq.pair_uniq (M + 1) a b a' b' ha hb ha' hb' W hW
  rw [h1, h2] at e2 ⊢
  have hx : x' = x := by
    rw [JStabAsm.ml_eq x g, JStabAsm.ml_eq x' g] at e1
    apply VecGcd.cancel g x' x hg
    calc (𝕆).mul g x' = (𝕆).mul x' g := by lib_ring
      _ = (𝕆).mul x g := e1.symm
      _ = (𝕆).mul g x := by lib_ring
  rw [hx] at e2 ⊢
  have e2' := e2
  unfold W2 at e2'
  rw [JStabAsm.ml_eq x (HnfUnimod.neg (ml (cj (cOf a b)) (cj g))), JStabAsm.ml_eq (cj (cOf a b)) (cj g),
    JStabAsm.ml_eq ((Int.ofNat (M + 1)), 0) (cj g), JStabAsm.ml_eq y, JStabAsm.ml_eq y'] at e2'
  have hy := YUniq.y_uniq g (cOf a b) x y y' (Int.ofNat (M + 1)) hg (fun h => Nat.noConfusion (Int.ofNat.inj h)) e2'
  exact ⟨rfl, rfl, rfl, rfl, rfl, hy.symm⟩

end PointUniq

#print axioms PointUniq.cOf
#print axioms PointUniq.W2
#print axioms PointUniq.hi_val
#print axioms PointUniq.bezout
#print axioms PointUniq.neg_ring
#print axioms PointUniq.prim_pm
#print axioms PointUniq.uniq
