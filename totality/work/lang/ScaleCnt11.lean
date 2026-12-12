/-
  lang/ScaleCnt11 — T51 / G4 (b2), (E1b uniform) step (L3), the scaling count: **vectors of Λ = O² divisible by
  p = e + 1 with norm p²N correspond to vectors of norm N** (x = p y):
    Σ_{x ∈ box4 B₂} [p | x ∧ N x = p² N] = Σ_{y ∈ box4 B₁} [N y = N],
  given that every vector of norm N lies in box B₁ and every vector of norm p²N in box B₂ (BijCount.bij_count with
  ψ = coordinatewise quotient ResP.qt, φ = multiplication by p).  Divisibility is the computable test ResP.rs e = 0.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.BijCount
import lang.ResP
import lang.Euc11
import lib.IntRing

namespace ScaleCnt11

open FTAChain DetChain YMChain FiniteRecChain BijCount
open Euc11 (en)

local notation "Z" => LibInt.intR

def qn (x : P4) : Int := en x.1 + en x.2

/-- p · x coordinatewise. -/
def sc (p : Int) (y : P4) : P4 := ((p * y.1.1, p * y.1.2), (p * y.2.1, p * y.2.2))

/-- coordinatewise quotient by e + 1. -/
def qt4 (e : Nat) (x : P4) : P4 := ((ResP.qt e x.1.1, ResP.qt e x.1.2), (ResP.qt e x.2.1, ResP.qt e x.2.2))

/-- all four coordinates divisible by e + 1. -/
abbrev dv4 (e : Nat) (x : P4) : Prop :=
  ResP.rs e x.1.1 = 0 ∧ ResP.rs e x.1.2 = 0 ∧ ResP.rs e x.2.1 = 0 ∧ ResP.rs e x.2.2 = 0

def P (e N : Nat) (x : P4) : Int :=
  if dv4 e x ∧ qn x = ((e + 1 : Nat) : Int) * ((e + 1 : Nat) : Int) * (N : Int) then 1 else 0
def Q (N : Nat) (y : P4) : Int := if qn y = (N : Int) then 1 else 0

theorem qn_sc (p : Int) (y : P4) : qn (sc p y) = p * p * qn y := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := y
  show (p * a) * (p * a) + (p * a) * (p * b) + 3 * ((p * b) * (p * b))
      + ((p * c) * (p * c) + (p * c) * (p * d) + 3 * ((p * d) * (p * d)))
    = p * p * ((a * a + a * b + 3 * (b * b)) + (c * c + c * d + 3 * (d * d)))
  lib_int

theorem pos_ne (e : Nat) : ((e + 1 : Nat) : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

theorem zadd (x : Int) : ((0 : Nat) : Int) + x = x := by
  show (0 : Int) + x = x
  lib_int

/-- p u = p v ⇒ u = v (p = e + 1). -/
theorem cancel (e : Nat) (u v : Int) (h : ((e + 1 : Nat) : Int) * u = ((e + 1 : Nat) : Int) * v) : u = v := by
  have z : ((e + 1 : Nat) : Int) * (u - v) = 0 := by
    calc ((e + 1 : Nat) : Int) * (u - v) = ((e + 1 : Nat) : Int) * u - ((e + 1 : Nat) : Int) * v := by lib_int
      _ = 0 := by rw [h]; lib_int
  cases LibInt.int_noZD _ _ z with
  | inl h0 => exact absurd h0 (pos_ne e)
  | inr h0 =>
    calc u = (u - v) + v := by lib_int
      _ = 0 + v := by rw [h0]; rfl
      _ = v := by lib_int

theorem cancel2 (e : Nat) (u v : Int)
    (h : ((e + 1 : Nat) : Int) * ((e + 1 : Nat) : Int) * u = ((e + 1 : Nat) : Int) * ((e + 1 : Nat) : Int) * v) : u = v :=
  cancel e u v (cancel e _ _ (by
    calc ((e + 1 : Nat) : Int) * (((e + 1 : Nat) : Int) * u) = ((e + 1 : Nat) : Int) * ((e + 1 : Nat) : Int) * u := by lib_int
      _ = ((e + 1 : Nat) : Int) * ((e + 1 : Nat) : Int) * v := h
      _ = ((e + 1 : Nat) : Int) * (((e + 1 : Nat) : Int) * v) := by lib_int))

/-- rs e ((e + 1) y) = 0 and qt e ((e + 1) y) = y. -/
theorem rs_mul (e : Nat) (y : Int) : ResP.rs e (((e + 1 : Nat) : Int) * y) = 0 :=
  ResP.rs_eq e _ 0 (Nat.zero_le e) y (zadd _).symm

theorem qt_mul (e : Nat) (y : Int) : ResP.qt e (((e + 1 : Nat) : Int) * y) = y := by
  have s := ResP.rs_spec e (((e + 1 : Nat) : Int) * y)
  rw [rs_mul] at s
  apply cancel e
  calc ((e + 1 : Nat) : Int) * ResP.qt e (((e + 1 : Nat) : Int) * y)
      = ((0 : Nat) : Int) + ((e + 1 : Nat) : Int) * ResP.qt e (((e + 1 : Nat) : Int) * y) := (zadd _).symm
    _ = ((e + 1 : Nat) : Int) * y := s.symm

/-- rs e z = 0 ⇒ z = (e + 1) qt e z. -/
theorem of_rs (e : Nat) (z : Int) (h : ResP.rs e z = 0) : z = ((e + 1 : Nat) : Int) * ResP.qt e z := by
  have s := ResP.rs_spec e z
  rw [h] at s
  calc z = ((0 : Nat) : Int) + ((e + 1 : Nat) : Int) * ResP.qt e z := s
    _ = ((e + 1 : Nat) : Int) * ResP.qt e z := zadd _

/-- **the scaling count.** -/
theorem scale_count (e N B1 B2 : Nat)
    (h1 : ∀ y : P4, qn y = (N : Int) → inB B1 y)
    (h2 : ∀ x : P4, qn x = ((e + 1 : Nat) : Int) * ((e + 1 : Nat) : Int) * (N : Int) → inB B2 x) :
    sumK Z (P e N) (box4 B2) = sumK Z (Q N) (box4 B1) := by
  refine bij_count B2 B1 (P e N) (Q N) (qt4 e) (sc ((e + 1 : Nat) : Int)) ?_ ?_
  · intro x hx
    have hc : dv4 e x ∧ qn x = ((e + 1 : Nat) : Int) * ((e + 1 : Nat) : Int) * (N : Int) := by
      by_cases c : dv4 e x ∧ qn x = ((e + 1 : Nat) : Int) * ((e + 1 : Nat) : Int) * (N : Int)
      · exact c
      · exact absurd (by unfold P; rw [ite_neg' _ _ c]; rfl) hx
    obtain ⟨⟨d1, d2, d3, d4⟩, hq⟩ := hc
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
    have back : sc ((e + 1 : Nat) : Int) (qt4 e ((x1, x2), (x3, x4))) = ((x1, x2), (x3, x4)) :=
      Prod.ext (Prod.ext (of_rs e x1 d1).symm (of_rs e x2 d2).symm) (Prod.ext (of_rs e x3 d3).symm (of_rs e x4 d4).symm)
    have hy : qn (qt4 e ((x1, x2), (x3, x4))) = (N : Int) := by
      apply cancel2 e
      rw [← qn_sc, back, hq]
    refine ⟨h1 _ hy, back, ?_⟩
    unfold P Q
    rw [ite_pos' _ _ hy, ite_pos' _ _ ⟨⟨d1, d2, d3, d4⟩, hq⟩]
  · intro y hy
    have hq : qn y = (N : Int) := by
      by_cases c : qn y = (N : Int)
      · exact c
      · exact absurd (by unfold Q; rw [ite_neg' _ _ c]; rfl) hy
    have hq2 : qn (sc ((e + 1 : Nat) : Int) y) = ((e + 1 : Nat) : Int) * ((e + 1 : Nat) : Int) * (N : Int) := by
      rw [qn_sc, hq]
    obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ := y
    have hd : dv4 e (sc ((e + 1 : Nat) : Int) ((y1, y2), (y3, y4))) :=
      ⟨rs_mul e y1, rs_mul e y2, rs_mul e y3, rs_mul e y4⟩
    refine ⟨h2 _ hq2, Prod.ext (Prod.ext (qt_mul e y1) (qt_mul e y2)) (Prod.ext (qt_mul e y3) (qt_mul e y4)), ?_⟩
    unfold P Q
    rw [ite_pos' _ _ ⟨hd, hq2⟩, ite_pos' _ _ hq]

end ScaleCnt11

#print axioms ScaleCnt11.qn
#print axioms ScaleCnt11.sc
#print axioms ScaleCnt11.qt4
#print axioms ScaleCnt11.dv4
#print axioms ScaleCnt11.P
#print axioms ScaleCnt11.Q
#print axioms ScaleCnt11.qn_sc
#print axioms ScaleCnt11.pos_ne
#print axioms ScaleCnt11.zadd
#print axioms ScaleCnt11.cancel
#print axioms ScaleCnt11.cancel2
#print axioms ScaleCnt11.rs_mul
#print axioms ScaleCnt11.qt_mul
#print axioms ScaleCnt11.of_rs
#print axioms ScaleCnt11.scale_count
