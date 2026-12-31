/-
  ym/OpHodge — T45, CL1-b3 (Band0, region of BandP, step 47m-15al): the curl and the divergence on a lattice with twisted boundary conditions.
  ym/LatHodge treats shifts of the sites; here U_0, …, U_{n−1} are commuting linear maps of the fields which keep the length (Ob s s U R 1), so a shift followed by a
  rotation of two components or by a sign at the boundary is allowed.  d_i f = U_i f − f, d_i' f = R_i f − f, δA = Σ d_i' A_i, Δ = Σ d_i' d_i.
    adj, adj'  d_i' is the adjoint of d_i;  mix: ⟨d_i a, d_j b⟩ = ⟨d_j' a, d_i' b⟩
    hodge      **Σ_{i,j} |d_i A_j − d_j A_i|² + 2 |δA|² = 2 Σ_{i,j} |d_i A_j|²** (each pair counted twice in the first sum)
    cu_g, dv_g the curl of B + dφ is that of B, its divergence is δB + Δφ
    mass       Σ |B_i + d_i φ|² = Σ |B_i|² + 2 ⟨δB, φ⟩ + ⟨Δφ, φ⟩;  lap: ⟨Δφ, φ⟩ = Σ |d_i φ|²
  These are the identities asked for by ym/RootLow, for every flat background with commuting twists.  The numbering of the links is not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.OrthSys
import ym.ModeSum

namespace OpHodge

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys
open PivFun (su)
open ModeSum (su_ext su_add su_mul su_swap su_zero)

/-- 2 -/
def t2 : Q := ratR.add ratR.one ratR.one

theorem ln_sub {X K : Type} {T : (X → Q) → K → Q} (h : Ln T) (f g : X → Q) (k : K) : T (fun x => ratR.add (f x) (ratR.neg (g x))) k = ratR.add (T f k) (ratR.neg (T g k)) := by
  rw [h.ex _ (fun x => ratR.add (ratR.mul (ratR.neg ratR.one) (g x)) (f x)) (fun x => by lib_ring) k, h.ln]
  lib_ring

theorem ln_add {X K : Type} {T : (X → Q) → K → Q} (h : Ln T) (f g : X → Q) (k : K) : T (fun x => ratR.add (f x) (g x)) k = ratR.add (T f k) (T g k) := by
  rw [h.ex _ (fun x => ratR.add (ratR.mul ratR.one (f x)) (g x)) (fun x => by lib_ring) k, h.ln]
  lib_ring

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s)

include hs in
theorem s_zero : s (fun _ => ratR.zero) = ratR.zero := by
  have a := hs.ml ratR.zero (fun _ => ratR.zero)
  rw [hs.ex (fun _ => ratR.mul ratR.zero ratR.zero) (fun _ => ratR.zero) (fun _ => by lib_ring)] at a
  rw [a]
  lib_ring

include hs in
/-- a finite sum comes out -/
theorem s_su (f : Nat → X → Q) : ∀ n, s (fun x => su n (fun i => f i x)) = su n (fun i => s (f i))
  | 0 => s_zero hs
  | n + 1 => by
    show s (fun x => ratR.add (f n x) (su n (fun i => f i x))) = ratR.add (s (f n)) (su n (fun i => s (f i)))
    rw [hs.ad, s_su f n]

variable (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (cm : ∀ i j f x, U i (U j f) x = U j (U i f) x)

/-- the difference in the direction i and its adjoint -/
def df (i : Nat) (f : X → Q) (x : X) : Q := ratR.add (U i f x) (ratR.neg (f x))
def db (i : Nat) (f : X → Q) (x : X) : Q := ratR.add (R i f x) (ratR.neg (f x))

include hs o in
theorem adj (i : Nat) (a c : X → Q) : s (fun x => ratR.mul (df U i a x) (c x)) = s (fun x => ratR.mul (a x) (db R i c x)) := by
  have e : ∀ p q : X → Q, s (fun x => ratR.add (p x) (ratR.neg (q x))) = ratR.add (s p) (ratR.neg (s q)) := fun p q => by
    rw [hs.ex _ (fun x => ratR.add (p x) (ratR.mul (ratR.neg ratR.one) (q x))) (fun x => by lib_ring), hs.ad, hs.ml]
    lib_ring
  rw [hs.ex (fun x => ratR.mul (df U i a x) (c x)) (fun x => ratR.add (ratR.mul (U i a x) (c x)) (ratR.neg (ratR.mul (a x) (c x)))) (fun x => by
      unfold df
      lib_ring),
    hs.ex (fun x => ratR.mul (a x) (db R i c x)) (fun x => ratR.add (ratR.mul (a x) (R i c x)) (ratR.neg (ratR.mul (a x) (c x)))) (fun x => by
      unfold db
      lib_ring), e, e, (o i).dl a c, ratR.one_mul]

include hs o in
theorem adj' (i : Nat) (a c : X → Q) : s (fun x => ratR.mul (db R i a x) (c x)) = s (fun x => ratR.mul (a x) (df U i c x)) := by
  rw [hs.ex (fun x => ratR.mul (db R i a x) (c x)) (fun x => ratR.mul (c x) (db R i a x)) (fun x => ratR.mul_comm _ _), ← adj hs U R o i c a]
  exact hs.ex _ _ (fun x => ratR.mul_comm _ _)

include o cm in
/-- the inverse of one shift commutes with another shift -/
theorem cr (i j : Nat) (f : X → Q) (x : X) : R i (U j f) x = U j (R i f) x := by
  have a : ∀ y, U j f y = U i (U j (R i f)) y := fun y => by
    rw [cm i j]
    exact (o j).lT.ex _ _ (fun z => ((o i).tr f z).symm) y
  exact ((o i).lR.ex _ _ a x).trans ((o i).rt _ x)

include o cm in
theorem dc (i j : Nat) (f : X → Q) (x : X) : db R i (df U j f) x = df U j (db R i f) x := by
  show ratR.add (R i (fun y => ratR.add (U j f y) (ratR.neg (f y))) x) (ratR.neg (ratR.add (U j f x) (ratR.neg (f x)))) =
    ratR.add (U j (fun y => ratR.add (R i f y) (ratR.neg (f y))) x) (ratR.neg (ratR.add (R i f x) (ratR.neg (f x))))
  rw [ln_sub (o i).lR (U j f) f x, ln_sub (o j).lT (R i f) f x, cr U R o cm i j f x]
  lib_ring

include o cm in
theorem dd (i j : Nat) (f : X → Q) (x : X) : df U i (df U j f) x = df U j (df U i f) x := by
  show ratR.add (U i (fun y => ratR.add (U j f y) (ratR.neg (f y))) x) (ratR.neg (ratR.add (U j f x) (ratR.neg (f x)))) =
    ratR.add (U j (fun y => ratR.add (U i f y) (ratR.neg (f y))) x) (ratR.neg (ratR.add (U i f x) (ratR.neg (f x))))
  rw [ln_sub (o i).lT (U j f) f x, ln_sub (o j).lT (U i f) f x, cm i j f x]
  lib_ring

include hs o cm in
/-- **the mixed products** -/
theorem mix (i j : Nat) (a b : X → Q) : s (fun x => ratR.mul (df U i a x) (df U j b x)) = s (fun x => ratR.mul (db R j a x) (db R i b x)) := by
  rw [adj hs U R o i a (df U j b), adj' hs U R o j a (db R i b)]
  exact hs.ex _ _ (fun x => by rw [dc U R o cm i j b x])

variable (n : Nat)

def cu (A : Nat → X → Q) (i j : Nat) (x : X) : Q := ratR.add (df U i (A j) x) (ratR.neg (df U j (A i) x))

/-- the divergence -/
def dv (A : Nat → X → Q) (x : X) : Q := su n (fun i => db R i (A i) x)

/-- the Laplacian -/
def lp (φ : X → Q) (x : X) : Q := su n (fun i => db R i (df U i φ) x)

/-- B + dφ -/
def gg (B : Nat → X → Q) (φ : X → Q) (i : Nat) (x : X) : Q := ratR.add (B i x) (df U i φ x)

include o cm in
theorem cu_g (B : Nat → X → Q) (φ : X → Q) (i j : Nat) (x : X) : cu U (gg U B φ) i j x = cu U B i j x := by
  have e : ∀ i j, df U i (gg U B φ j) x = ratR.add (df U i (B j) x) (df U i (df U j φ) x) := fun i j => by
    show ratR.add (U i (fun y => ratR.add (B j y) (df U j φ y)) x) (ratR.neg (ratR.add (B j x) (df U j φ x))) = ratR.add (ratR.add (U i (B j) x) (ratR.neg (B j x))) (ratR.add (U i (df U j φ) x) (ratR.neg (df U j φ x)))
    rw [ln_add (o i).lT]
    lib_ring
  unfold cu
  rw [e i j, e j i, dd U R o cm i j φ x]
  lib_ring

include o in
theorem dv_g (B : Nat → X → Q) (φ : X → Q) (x : X) : dv R n (gg U B φ) x = ratR.add (dv R n B x) (lp U R n φ x) := by
  unfold dv lp
  rw [← su_add]
  refine su_ext n _ _ (fun i _ => ?_)
  show ratR.add (R i (fun y => ratR.add (B i y) (df U i φ y)) x) (ratR.neg (ratR.add (B i x) (df U i φ x))) = ratR.add (ratR.add (R i (B i) x) (ratR.neg (B i x))) (ratR.add (R i (df U i φ) x) (ratR.neg (df U i φ x)))
  rw [ln_add (o i).lR]
  lib_ring

/-- the square of the length -/
def nm (f : X → Q) : Q := s (fun x => ratR.mul (f x) (f x))

include hs in
/-- the square of a sum -/
theorem nm_su (f : Nat → X → Q) : nm (s := s) (fun x => su n (fun i => f i x)) = su n (fun i => su n (fun j => s (fun x => ratR.mul (f i x) (f j x)))) := by
  unfold nm
  have e : ∀ x, ratR.mul (su n (fun i => f i x)) (su n (fun i => f i x)) = su n (fun i => su n (fun j => ratR.mul (f i x) (f j x))) := fun x => by
    rw [su_ext n (fun i => su n (fun j => ratR.mul (f i x) (f j x))) (fun i => ratR.mul (su n (fun i => f i x)) (f i x)) (fun i _ => (su_mul _ _ _).trans (ratR.mul_comm _ _)), su_mul]
  rw [hs.ex _ _ e, s_su hs (fun i x => su n (fun j => ratR.mul (f i x) (f j x))) n]
  exact su_ext n _ _ (fun i _ => s_su hs (fun j x => ratR.mul (f i x) (f j x)) n)

include hs o cm in
/-- **copies of the scalar form** -/
theorem hodge (A : Nat → X → Q) : ratR.add (su n (fun i => su n (fun j => nm (s := s) (cu U A i j)))) (ratR.mul t2 (nm (s := s) (dv R n A))) = ratR.mul t2 (su n (fun i => su n (fun j => nm (s := s) (df U i (A j))))) := by
  have c : ∀ i j, nm (s := s) (cu U A i j) = ratR.add (ratR.add (nm (s := s) (df U i (A j))) (nm (s := s) (df U j (A i)))) (ratR.mul (ratR.neg t2) (s (fun x => ratR.mul (db R i (A i) x) (db R j (A j) x)))) := fun i j => by
    have m : s (fun x => ratR.mul (db R i (A i) x) (db R j (A j) x)) = s (fun x => ratR.mul (df U i (A j) x) (df U j (A i) x)) := by
      rw [mix hs U R o cm i j (A j) (A i)]
      exact hs.ex _ _ (fun x => ratR.mul_comm _ _)
    rw [m]
    unfold nm
    rw [← hs.ml, ← hs.ad, ← hs.ad]
    refine hs.ex _ _ (fun x => ?_)
    unfold cu t2
    lib_ring
  have e : su n (fun i => su n (fun j => nm (s := s) (cu U A i j))) = ratR.add (ratR.add (su n (fun i => su n (fun j => nm (s := s) (df U i (A j))))) (su n (fun i => su n (fun j => nm (s := s) (df U j (A i))))))
      (ratR.mul (ratR.neg t2) (su n (fun i => su n (fun j => s (fun x => ratR.mul (db R i (A i) x) (db R j (A j) x)))))) := by
    rw [← su_mul, ← su_add, ← su_add]
    refine su_ext n _ _ (fun i _ => ?_)
    rw [← su_mul, ← su_add, ← su_add]
    exact su_ext n _ _ (fun j _ => c i j)
  have w : su n (fun i => su n (fun j => nm (s := s) (df U j (A i)))) = su n (fun i => su n (fun j => nm (s := s) (df U i (A j)))) := su_swap _ _ _
  have d : nm (s := s) (dv R n A) = su n (fun i => su n (fun j => s (fun x => ratR.mul (db R i (A i) x) (db R j (A j) x)))) := nm_su hs n (fun i x => db R i (A i) x)
  rw [e, w, d]
  generalize su n (fun i => su n (fun j => nm (s := s) (df U i (A j)))) = x
  generalize su n (fun i => su n (fun j => s (fun x => ratR.mul (db R i (A i) x) (db R j (A j) x)))) = y
  unfold t2
  lib_ring

include hs o in
/-- **the Laplacian is positive** -/
theorem lap (φ : X → Q) : s (fun x => ratR.mul (lp U R n φ x) (φ x)) = su n (fun i => nm (s := s) (df U i φ)) := by
  have e : ∀ x, ratR.mul (lp U R n φ x) (φ x) = su n (fun i => ratR.mul (db R i (df U i φ) x) (φ x)) := fun x => by
    unfold lp
    rw [ratR.mul_comm, ← su_mul]
    exact su_ext n _ _ (fun i _ => ratR.mul_comm _ _)
  rw [hs.ex _ _ e, s_su hs (fun i x => ratR.mul (db R i (df U i φ) x) (φ x)) n]
  exact su_ext n _ _ (fun i _ => adj' hs U R o i (df U i φ) φ)

include hs o in
/-- **the mass of B + dφ** -/
theorem mass (B : Nat → X → Q) (φ : X → Q) : su n (fun i => nm (s := s) (gg U B φ i)) =
    ratR.add (su n (fun i => nm (s := s) (B i))) (ratR.add (ratR.mul t2 (s (fun x => ratR.mul (dv R n B x) (φ x)))) (s (fun x => ratR.mul (lp U R n φ x) (φ x)))) := by
  have e : ∀ x, ratR.mul (dv R n B x) (φ x) = su n (fun i => ratR.mul (db R i (B i) x) (φ x)) := fun x => by
    unfold dv
    rw [ratR.mul_comm, ← su_mul]
    exact su_ext n _ _ (fun i _ => ratR.mul_comm _ _)
  have d : s (fun x => ratR.mul (dv R n B x) (φ x)) = su n (fun i => s (fun x => ratR.mul (B i x) (df U i φ x))) := by
    rw [hs.ex _ _ e, s_su hs (fun i x => ratR.mul (db R i (B i) x) (φ x)) n]
    exact su_ext n _ _ (fun i _ => adj' hs U R o i (B i) φ)
  rw [d, lap hs U R o n φ, ← su_mul, ← su_add, ← su_add]
  refine su_ext n _ _ (fun i _ => ?_)
  unfold nm
  rw [← hs.ml, ← hs.ad, ← hs.ad]
  refine hs.ex _ _ (fun x => ?_)
  unfold gg t2
  lib_ring
end

end OpHodge
#print axioms OpHodge.ln_sub
#print axioms OpHodge.ln_add
#print axioms OpHodge.s_zero
#print axioms OpHodge.s_su
#print axioms OpHodge.adj
#print axioms OpHodge.adj'
#print axioms OpHodge.cr
#print axioms OpHodge.dc
#print axioms OpHodge.dd
#print axioms OpHodge.mix
#print axioms OpHodge.cu_g
#print axioms OpHodge.dv_g
#print axioms OpHodge.nm_su
#print axioms OpHodge.hodge
#print axioms OpHodge.lap
#print axioms OpHodge.mass
