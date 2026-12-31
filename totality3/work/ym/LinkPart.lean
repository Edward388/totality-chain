/-
  ym/LinkPart — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l2): integration by parts on one SU(2) link.
  The moves are the products u ↦ g_t u with the unit quaternions g_t = ((1 − t²)/(1 + t²), 2 t/(1 + t²) e), |e| = 1 (ym/HaarPart).
    gt         g_t is a unit quaternion for every rational t
    ex_co      a coordinate of u along the moves; its derivative is the same coordinate of 2 e u
    dP         the derivative of a polynomial in the coordinates
    ex_P       every polynomial in the coordinates has the derivative dP
    zero       **the sum of a derivative is 0**, for the finite sums of ym/LinkInv.one, which are exact up to the degree D
    byp        **Σ D(P) S = − Σ P D(S)**
    size       **for the change of size X_e = the component of Im u along e: Σ X_e D_e(S) = − 2 Σ (Re u) S**
  One link only; the use for the action of the box is not done here.  Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.HaarPart
import ym.LinkInv
import ym.PolyMap

namespace LinkPart

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss CubeMono TwistGap SheetSum GroupMv SliceGp PolyInv LinkInv HaarPart
open CubLink (DegLe)
open HomPos (pt4)
open LinkIntegral (pwR)

theorem dn_ne (t : Q) : dn t ≠ ratR.zero := (HomPos.pos_ge _ (by
  show ratO.le ratR.one (ratR.add ratR.one (ratR.mul t t))
  exact of_cert ratR ratO _ _ _ (SphPos.sq0 t) (by lib_ring))).2

/-- 1/(1 + t²) -/
def iv (t : Q) : Q := invQ (dn t)

theorem dn_iv (t : Q) : ratR.mul (dn t) (iv t) = ratR.one := mul_invQ _ (dn_ne t)

/-- the quaternion g_t -/
def gq (e : V3 Q) (t : Q) : H4 Q :=
  ⟨ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul t t))) (iv t), sc ratR (ratR.mul (ratR.add t t) (iv t)) e⟩

theorem gq_n (e : V3 Q) (he : nr ratR e = ratR.one) (t : Q) : qn ratR (gq e t) = ratR.one := by
  have a : qn ratR (gq e t) = ratR.mul (ratR.mul (iv t) (iv t)) (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul t t))) (ratR.add ratR.one (ratR.neg (ratR.mul t t)))) (ratR.mul (ratR.mul (ratR.add t t) (ratR.add t t)) (nr ratR e))) := by
    cases e with | mk x y z =>
    dsimp only [gq, qn, nr, dot, sc]
    generalize iv t = i
    lib_ring
  have b : ratR.mul (ratR.mul (iv t) (iv t)) (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul t t))) (ratR.add ratR.one (ratR.neg (ratR.mul t t)))) (ratR.mul (ratR.mul (ratR.add t t) (ratR.add t t)) ratR.one)) =
      ratR.mul (ratR.mul (dn t) (iv t)) (ratR.mul (dn t) (iv t)) := by
    show _ = ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul t t)) (iv t)) (ratR.mul (ratR.add ratR.one (ratR.mul t t)) (iv t))
    generalize iv t = i
    lib_ring
  rw [a, he, b, dn_iv]
  exact ratR.one_mul _

def gt (e : V3 Q) (he : nr ratR e = ratR.one) (t : Q) : Un ratR := ⟨gq e t, gq_n e he t⟩

/-- the moves -/
def mv (e : V3 Q) (he : nr ratR e = ratR.one) (t : Q) (u : Un ratR) : Un ratR := (unG ratR).mu (gt e he t) u

/-- the coordinates of 2 e u -/
def dl (e : V3 Q) (u : H4 Q) (v : Nat) : Q := ratR.add (co (qm ratR ⟨ratR.zero, e⟩ u) v) (co (qm ratR ⟨ratR.zero, e⟩ u) v)

/-- one coordinate -/
theorem line (t i a b x : Q) (h : ratR.mul (dn t) i = ratR.one)
    (hx : x = ratR.mul i (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul t t))) a) (ratR.mul (ratR.add t t) b))) :
    ratR.mul (pwR ratR (dn t) 1) x = LibPoly.ev ratR (a :: ratR.add b b :: [ratR.neg a]) t := by
  have p : ratR.mul (pwR ratR (dn t) 1) x = ratR.mul (ratR.mul (dn t) i) (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul t t))) a) (ratR.mul (ratR.add t t) b)) := by
    rw [hx]
    show ratR.mul (ratR.mul ratR.one (dn t)) _ = _
    generalize dn t = d
    lib_ring
  rw [p, h]
  show _ = ratR.add a (ratR.mul t (ratR.add (ratR.add b b) (ratR.mul t (ratR.add (ratR.neg a) (ratR.mul t ratR.zero)))))
  lib_ring

theorem co_mv (e : V3 Q) (t : Q) (u : H4 Q) : ∀ v, co (qm ratR (gq e t) u) v =
    ratR.mul (iv t) (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul t t))) (co u v)) (ratR.mul (ratR.add t t) (co (qm ratR ⟨ratR.zero, e⟩ u) v))) := by
  cases e with | mk x y z =>
  cases u with | mk u0 uv =>
  cases uv with | mk u1 u2 u3 =>
  intro v
  match v with
  | 0 =>
    dsimp only [co, pt4, qm, gq, dot, sc, ad, cr]
    generalize iv t = i
    lib_ring
  | 1 =>
    dsimp only [co, pt4, qm, gq, dot, sc, ad, cr]
    generalize iv t = i
    lib_ring
  | 2 =>
    dsimp only [co, pt4, qm, gq, dot, sc, ad, cr]
    generalize iv t = i
    lib_ring
  | n + 3 =>
    dsimp only [co, pt4, qm, gq, dot, sc, ad, cr]
    generalize iv t = i
    lib_ring

/-- **the coordinates** -/
theorem ex_co (e : V3 Q) (he : nr ratR e = ratR.one) (v : Nat) : Ex (mv e he) 1 (fun u => co u.1 v) (fun u => dl e u.1 v) :=
  ⟨1, fun u => [ratR.neg (co u.1 v)], fun _ => Nat.le_refl _, fun t u => line t (iv t) _ _ _ (dn_iv t) (co_mv e t u.1 v)⟩

/-! ## polynomials -/

/-- the derivative of a monomial at ρ, when the variable v has the derivative δ v -/
def dM (ρ δ : Nat → Q) : List Nat → Q
  | [] => ratR.zero
  | v :: m => ratR.add (ratR.mul (ρ v) (dM ρ δ m)) (ratR.mul (δ v) (evMono ρ m))

/-- the derivative of a polynomial -/
def dP (ρ δ : Nat → Q) : MP → Q
  | [] => ratR.zero
  | (c, m) :: r => ratR.add (ratR.mul c (dM ρ δ m)) (dP ρ δ r)

section
variable (e : V3 Q) (he : nr ratR e = ratR.one)

theorem ex_M : ∀ m : List Nat, ∃ k, Ex (mv e he) k (fun u => evMono (co u.1) m) (fun u => dM (co u.1) (dl e u.1) m)
  | [] => ⟨0, ex_one (mv e he) 0⟩
  | v :: m => by
    obtain ⟨k, h⟩ := ex_M m
    exact ⟨1 + k, ex_mul (mv e he) 1 k _ _ _ _ (ex_co e he v) h⟩

/-- **every polynomial has the derivative dP** -/
theorem ex_P : ∀ P : MP, ∃ k, Ex (mv e he) k (fun u => evP (co u.1) P) (fun u => dP (co u.1) (dl e u.1) P)
  | [] => ⟨0, ex_c (mv e he) 0 ratR.zero⟩
  | (c, m) :: r => by
    obtain ⟨k, h⟩ := ex_M e he m
    obtain ⟨k', h'⟩ := ex_P r
    exact ⟨k + k', ex_add (mv e he) k k' _ _ _ _ (ex_smul (mv e he) k c _ _ h) h'⟩

variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hw : ∀ f, Pd D f → Li ratR (unG ratR) w l f)

include hw he in
/-- **the sum of a derivative is 0** -/
theorem zero (P : MP) (v : MPIdent.VarsLt 4 P) (d : DegLe D P) : I ratR w l (fun u => dP (co u.1) (dl e u.1) P) = ratR.zero := by
  obtain ⟨k, h⟩ := ex_P e he P
  exact part w l (mv e he) k _ _ h (fun t => hw _ ⟨P, v, d, fun _ => rfl⟩ (gt e he t))

include hw he in
/-- **integration by parts on one link** -/
theorem byp (a b : Nat) (P S : MP) (vP : MPIdent.VarsLt 4 P) (vS : MPIdent.VarsLt 4 S) (dP' : DegLe a P) (dS : DegLe b S) (h : a + b ≤ D) :
    I ratR w l (fun u => ratR.mul (dP (co u.1) (dl e u.1) P) (evP (co u.1) S)) =
      ratR.neg (I ratR w l (fun u => ratR.mul (evP (co u.1) P) (dP (co u.1) (dl e u.1) S))) := by
  obtain ⟨k, hp⟩ := ex_P e he P
  obtain ⟨k', hs⟩ := ex_P e he S
  exact HaarPart.byp w l (mv e he) k k' _ _ _ _ hp hs (fun t => hw (fun u => ratR.mul (evP (co u.1) P) (evP (co u.1) S))
    ⟨mpMul P S, MPIdent.vl_mul vS vP, PolyMap.dg_le _ _ h _ (dg_mul a b S dS P dP'), fun u => (evP_mul (co u.1) P S).symm⟩ (gt e he t))

/-- the component of Im u along e -/
def Xe : MP := [(e.x, [1]), (e.y, [2]), (e.z, [3])]

theorem xe_ev (u : H4 Q) : evP (co u) (Xe e) = dot ratR e u.v := by
  show ratR.add (ratR.mul e.x (ratR.mul u.v.x ratR.one)) (ratR.add (ratR.mul e.y (ratR.mul u.v.y ratR.one)) (ratR.add (ratR.mul e.z (ratR.mul u.v.z ratR.one)) ratR.zero)) =
    ratR.add (ratR.add (ratR.mul e.x u.v.x) (ratR.mul e.y u.v.y)) (ratR.mul e.z u.v.z)
  lib_ring

include he in
theorem xe_d (u : H4 Q) : dP (co u) (dl e u) (Xe e) = ratR.add u.w u.w := by
  have a : dP (co u) (dl e u) (Xe e) = ratR.mul (nr ratR e) (ratR.add u.w u.w) := by
    cases e with | mk x y z =>
    cases u with | mk u0 uv =>
    cases uv with | mk u1 u2 u3 =>
    dsimp only [Xe, dP, dM, dl, co, pt4, qm, nr, dot, sc, ad, cr]
    show ratR.add (ratR.mul x (ratR.add (ratR.mul u1 ratR.zero) (ratR.mul _ ratR.one))) (ratR.add (ratR.mul y (ratR.add (ratR.mul u2 ratR.zero) (ratR.mul _ ratR.one)))
      (ratR.add (ratR.mul z (ratR.add (ratR.mul u3 ratR.zero) (ratR.mul _ ratR.one))) ratR.zero)) = _
    lib_ring
  rw [a, he]
  exact ratR.one_mul _

theorem mem3 {A : Type} {t a b c : A} (h : t ∈ [a, b, c]) : t = a ∨ t = b ∨ t = c := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => cases h with
    | head => exact Or.inr (Or.inl rfl)
    | tail _ h => cases h with
      | head => exact Or.inr (Or.inr rfl)
      | tail _ h => exact nomatch h

theorem mem1 {t a : Nat} (h : t ∈ [a]) : t = a := by
  cases h with
  | head => rfl
  | tail _ h => exact nomatch h

include hw he in
/-- **the change of size** -/
theorem size (b : Nat) (S : MP) (vS : MPIdent.VarsLt 4 S) (dS : DegLe b S) (h : 1 + b ≤ D) :
    I ratR w l (fun u => ratR.mul (dot ratR e u.1.v) (dP (co u.1) (dl e u.1) S)) =
      ratR.neg (I ratR w l (fun u => ratR.mul (ratR.add u.1.w u.1.w) (evP (co u.1) S))) := by
  have vX : MPIdent.VarsLt 4 (Xe e) := fun t ht v hv => by
    rcases mem3 ht with q | q | q
    · rw [q] at hv
      rw [mem1 hv]
      exact Nat.le_add_left 2 2
    · rw [q] at hv
      rw [mem1 hv]
      exact Nat.le_add_left 3 1
    · rw [q] at hv
      rw [mem1 hv]
      exact Nat.le_refl 4
  have dX : DegLe 1 (Xe e) := fun t ht => by
    rcases mem3 ht with q | q | q
    · rw [q]
      exact Nat.le_refl 1
    · rw [q]
      exact Nat.le_refl 1
    · rw [q]
      exact Nat.le_refl 1
  have q := byp e he w l D hw 1 b (Xe e) S vX vS dX dS h
  have a : I ratR w l (fun u => ratR.mul (dP (co u.1) (dl e u.1) (Xe e)) (evP (co u.1) S)) = I ratR w l (fun u => ratR.mul (ratR.add u.1.w u.1.w) (evP (co u.1) S)) :=
    I_cg ratR w l _ _ (fun u => by rw [xe_d e he u.1])
  have c : I ratR w l (fun u => ratR.mul (evP (co u.1) (Xe e)) (dP (co u.1) (dl e u.1) S)) = I ratR w l (fun u => ratR.mul (dot ratR e u.1.v) (dP (co u.1) (dl e u.1) S)) :=
    I_cg ratR w l _ _ (fun u => by rw [xe_ev e u.1])
  rw [a, c] at q
  rw [q]
  generalize I ratR w l (fun u => ratR.mul (dot ratR e u.1.v) (dP (co u.1) (dl e u.1) S)) = x
  lib_ring
end

end LinkPart
#print axioms LinkPart.dn_ne
#print axioms LinkPart.dn_iv
#print axioms LinkPart.gq_n
#print axioms LinkPart.line
#print axioms LinkPart.co_mv
#print axioms LinkPart.ex_co
#print axioms LinkPart.ex_M
#print axioms LinkPart.ex_P
#print axioms LinkPart.zero
#print axioms LinkPart.byp
#print axioms LinkPart.xe_ev
#print axioms LinkPart.xe_d
#print axioms LinkPart.mem3
#print axioms LinkPart.mem1
#print axioms LinkPart.size
