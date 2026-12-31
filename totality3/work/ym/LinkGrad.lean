/-
  ym/LinkGrad — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l4): integration by parts on one SU(2) link with the staple A.
  The part of the action which contains the link u is Re (u A), A the sum of the staples; its gradient has the components − 2 X_e, X_e = the component of Im (u A) along e.  The field X is gauge
  covariant, so nothing has to be fixed (compare ym/LinkPart, where Im u was not).
    ex_A, zero_A, byp_A, size_A    ym/LinkPart for the polynomials in the coordinates of u A
    mom        **Σ (Re u A)^(n+2) = (n + 1) Σ X_e² (Re u A)^n for every unit e**
    grad       **β Σ |Im u A|² E_N(Re u A) = 3 Σ (Re u A) E_(N+1)(Re u A)**, E_N the sum of the terms of exp(β x) up to the order N
  The sums are the finite sums of ym/LinkInv.one, exact up to the degree D.  This is the first step of the route by the gradient; by itself it does not bound the difference of the two boxes.
  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkPart

namespace LinkGrad

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss CubeMono TwistGap SheetSum GroupMv SliceGp PolyInv LinkInv LinkPart
open HaarPart (Ex ex_c ex_smul ex_add ex_mul ex_one part)
open CubLink (DegLe)
open Open.YangMillsC.HaarScale Open.YangMillsC.GaussRotS LeftInv
open LinkIntegral (pwR)
open SU2Char (cN)

/-! ## the products with A -/

section
variable (e : V3 Q) (he : nr ratR e = ratR.one) (A : H4 Q)

theorem ex_coA (v : Nat) : Ex (mv e he) 1 (fun u => co (qm ratR u.1 A) v) (fun u => dl e (qm ratR u.1 A) v) :=
  ⟨1, fun u => [ratR.neg (co (qm ratR u.1 A) v)], fun _ => Nat.le_refl _, fun t u => line t (iv t) _ _ _ (dn_iv t) (by
    show co (qm ratR (qm ratR (gq e t) u.1) A) v = _
    rw [RectStokes.qm_assoc]
    exact co_mv e t (qm ratR u.1 A) v)⟩

theorem ex_MA : ∀ m : List Nat, ∃ k, Ex (mv e he) k (fun u => evMono (co (qm ratR u.1 A)) m) (fun u => dM (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) m)
  | [] => ⟨0, ex_one (mv e he) 0⟩
  | v :: m => by
    obtain ⟨k, h⟩ := ex_MA m
    exact ⟨1 + k, ex_mul (mv e he) 1 k _ _ _ _ (ex_coA e he A v) h⟩

theorem ex_A : ∀ P : MP, ∃ k, Ex (mv e he) k (fun u => evP (co (qm ratR u.1 A)) P) (fun u => dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) P)
  | [] => ⟨0, ex_c (mv e he) 0 ratR.zero⟩
  | (c, m) :: r => by
    obtain ⟨k, h⟩ := ex_MA e he A m
    obtain ⟨k', h'⟩ := ex_A r
    exact ⟨k + k', ex_add (mv e he) k k' _ _ _ _ (ex_smul (mv e he) k c _ _ h) h'⟩

/-- a polynomial in the coordinates of u A is one in the coordinates of u -/
theorem pd_A (D : Nat) (P : MP) (v : MPIdent.VarsLt 4 P) (d : DegLe D P) : Pd D (fun u => evP (co (qm ratR u.1 A)) P) :=
  ⟨subst (Lsub (GaussQuat.qR ratR (co A 0) (co A 1) (co A 2) (co A 3))) P, MPIdent.vl_subst (fun k => HaarInv.vl_L _ k) P, dg_sub _ (dg_L _) D P d, fun u => by
    rw [evP_subst]
    exact (MPIdent.evP_agree (co_r u.1 A) P v).symm⟩

variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hw : ∀ f, Pd D f → Li ratR (unG ratR) w l f)

include hw he in
theorem zero_A (P : MP) (v : MPIdent.VarsLt 4 P) (d : DegLe D P) : I ratR w l (fun u => dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) P) = ratR.zero := by
  obtain ⟨k, h⟩ := ex_A e he A P
  exact part w l (mv e he) k _ _ h (fun t => hw _ (pd_A A D P v d) (gt e he t))

include hw he in
theorem byp_A (a b : Nat) (P S : MP) (vP : MPIdent.VarsLt 4 P) (vS : MPIdent.VarsLt 4 S) (dP' : DegLe a P) (dS : DegLe b S) (h : a + b ≤ D) :
    I ratR w l (fun u => ratR.mul (dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) P) (evP (co (qm ratR u.1 A)) S)) =
      ratR.neg (I ratR w l (fun u => ratR.mul (evP (co (qm ratR u.1 A)) P) (dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) S))) := by
  obtain ⟨k, hp⟩ := ex_A e he A P
  obtain ⟨k', hs⟩ := ex_A e he A S
  refine HaarPart.byp w l (mv e he) k k' _ _ _ _ hp hs (fun t => hw (fun u => ratR.mul (evP (co (qm ratR u.1 A)) P) (evP (co (qm ratR u.1 A)) S)) ?_ (gt e he t))
  obtain ⟨T, vT, dT, eT⟩ := pd_A A D (mpMul P S) (MPIdent.vl_mul vS vP) (PolyMap.dg_le _ _ h _ (dg_mul a b S dS P dP'))
  exact ⟨T, vT, dT, fun u => (evP_mul (co (qm ratR u.1 A)) P S).symm.trans (eT u)⟩

theorem vX : MPIdent.VarsLt 4 (Xe e) := fun t ht v hv => by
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

theorem dX : DegLe 1 (Xe e) := fun t ht => by
  rcases mem3 ht with q | q | q
  · rw [q]
    exact Nat.le_refl 1
  · rw [q]
    exact Nat.le_refl 1
  · rw [q]
    exact Nat.le_refl 1

include hw he in
/-- **the gradient against a polynomial S of u A** -/
theorem size_A (b : Nat) (S : MP) (vS : MPIdent.VarsLt 4 S) (dS : DegLe b S) (h : 1 + b ≤ D) :
    I ratR w l (fun u => ratR.mul (dot ratR e (qm ratR u.1 A).v) (dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) S)) =
      ratR.neg (I ratR w l (fun u => ratR.mul (ratR.add (qm ratR u.1 A).w (qm ratR u.1 A).w) (evP (co (qm ratR u.1 A)) S))) := by
  have q := byp_A e he A w l D hw 1 b (Xe e) S (vX e) vS (dX e) dS h
  have a : I ratR w l (fun u => ratR.mul (dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) (Xe e)) (evP (co (qm ratR u.1 A)) S)) =
      I ratR w l (fun u => ratR.mul (ratR.add (qm ratR u.1 A).w (qm ratR u.1 A).w) (evP (co (qm ratR u.1 A)) S)) :=
    I_cg ratR w l _ _ (fun u => by rw [xe_d e he (qm ratR u.1 A)])
  have c : I ratR w l (fun u => ratR.mul (evP (co (qm ratR u.1 A)) (Xe e)) (dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) S)) =
      I ratR w l (fun u => ratR.mul (dot ratR e (qm ratR u.1 A).v) (dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) S)) :=
    I_cg ratR w l _ _ (fun u => by rw [xe_ev e (qm ratR u.1 A)])
  rw [a, c] at q
  rw [q]
  generalize I ratR w l (fun u => ratR.mul (dot ratR e (qm ratR u.1 A).v) (dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) S)) = x
  lib_ring
end

/-! ## the powers of Re (u A) -/

def rp : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: rp n

theorem len_rp : ∀ n, (rp n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_rp n)

theorem mem_rp (v : Nat) : ∀ n, v ∈ rp n → v = 0
  | 0, h => nomatch h
  | n + 1, h => by
    cases h with
    | head => rfl
    | tail _ h => exact mem_rp v n h

theorem ev_rp (ρ : Nat → Q) : ∀ n, evMono ρ (rp n) = pwR ratR (ρ 0) n
  | 0 => rfl
  | n + 1 => by
    show ratR.mul (ρ 0) (evMono ρ (rp n)) = ratR.mul (pwR ratR (ρ 0) n) (ρ 0)
    rw [ev_rp ρ n]
    exact ratR.mul_comm _ _

theorem d_rp (ρ δ : Nat → Q) : ∀ n, dM ρ δ (rp (n + 1)) = ratR.mul (cN ratR (n + 1)) (ratR.mul (pwR ratR (ρ 0) n) (δ 0))
  | 0 => by
    show ratR.add (ratR.mul (ρ 0) ratR.zero) (ratR.mul (δ 0) ratR.one) = ratR.mul (ratR.add ratR.one ratR.zero) (ratR.mul ratR.one (δ 0))
    lib_ring
  | n + 1 => by
    show ratR.add (ratR.mul (ρ 0) (dM ρ δ (rp (n + 1)))) (ratR.mul (δ 0) (evMono ρ (rp (n + 1)))) =
      ratR.mul (ratR.add ratR.one (cN ratR (n + 1))) (ratR.mul (ratR.mul (pwR ratR (ρ 0) n) (ρ 0)) (δ 0))
    rw [d_rp ρ δ n, ev_rp]
    show ratR.add _ (ratR.mul (δ 0) (ratR.mul (pwR ratR (ρ 0) n) (ρ 0))) = _
    generalize cN ratR (n + 1) = c
    generalize pwR ratR (ρ 0) n = p
    lib_ring

/-- the monomial w^n -/
def Wn (n : Nat) : MP := [(ratR.one, rp n)]

theorem mem1' {A : Type} {t a : A} (h : t ∈ [a]) : t = a := by
  cases h with
  | head => rfl
  | tail _ h => exact nomatch h

theorem v_Wn (n : Nat) : MPIdent.VarsLt 4 (Wn n) := fun t ht v hv => by
  rw [mem1' ht] at hv
  rw [mem_rp v n hv]
  exact Nat.le_add_left 1 3

theorem d_Wn (n : Nat) : DegLe n (Wn n) := fun t ht => by
  rw [mem1' ht]
  exact Nat.le_of_eq (len_rp n)

theorem ev_Wn (q : H4 Q) (n : Nat) : evP (co q) (Wn n) = pwR ratR q.w n := by
  show ratR.add (ratR.mul ratR.one (evMono (co q) (rp n))) ratR.zero = _
  rw [ev_rp]
  show ratR.add (ratR.mul ratR.one (pwR ratR q.w n)) ratR.zero = _
  generalize pwR ratR q.w n = p
  lib_ring

/-- the derivative of w^(n+1) is − 2 (n + 1) w^n X_e -/
theorem dv_Wn (e : V3 Q) (q : H4 Q) (n : Nat) : dP (co q) (dl e q) (Wn (n + 1)) =
    ratR.neg (ratR.mul (cN ratR (n + 1)) (ratR.mul (pwR ratR q.w n) (ratR.add (dot ratR e q.v) (dot ratR e q.v)))) := by
  show ratR.add (ratR.mul ratR.one (dM (co q) (dl e q) (rp (n + 1)))) ratR.zero = _
  rw [d_rp]
  have a : dl e q 0 = ratR.neg (ratR.add (dot ratR e q.v) (dot ratR e q.v)) := by
    show ratR.add (ratR.add (ratR.mul ratR.zero q.w) (ratR.neg (dot ratR e q.v))) (ratR.add (ratR.mul ratR.zero q.w) (ratR.neg (dot ratR e q.v))) = _
    generalize dot ratR e q.v = d
    generalize q.w = y
    lib_ring
  rw [a]
  show ratR.add (ratR.mul ratR.one (ratR.mul (cN ratR (n + 1)) (ratR.mul (pwR ratR q.w n) _))) ratR.zero = _
  generalize dot ratR e q.v = d
  generalize pwR ratR q.w n = p
  generalize cN ratR (n + 1) = c
  lib_ring

theorem halve (a b : Q) (h : ratR.add a a = ratR.add b b) : a = b := by
  have i : ratR.mul (ratR.add ratR.one ratR.one) (invQ (ratR.add ratR.one ratR.one)) = ratR.one := mul_invQ _ LimLe.two_pos.2
  have k : ∀ x : Q, x = ratR.mul (invQ (ratR.add ratR.one ratR.one)) (ratR.add x x) := fun x => by
    have p : ratR.mul (invQ (ratR.add ratR.one ratR.one)) (ratR.add x x) = ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (invQ (ratR.add ratR.one ratR.one))) x := by
      generalize invQ (ratR.add ratR.one ratR.one) = y
      lib_ring
    rw [p, i]
    exact (ratR.one_mul x).symm
  rw [k a, h, ← k b]

section
variable (A : H4 Q) (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hw : ∀ f, Pd D f → Li ratR (unG ratR) w l f)

/-- Σ (Re u A)^n -/
def Mw (n : Nat) : Q := I ratR w l (fun u => pwR ratR (qm ratR u.1 A).w n)
/-- Σ |Im u A|² (Re u A)^n -/
def Mv (n : Nat) : Q := I ratR w l (fun u => ratR.mul (nr ratR (qm ratR u.1 A).v) (pwR ratR (qm ratR u.1 A).w n))

include hw in
/-- **the moments, one direction** -/
theorem mom (e : V3 Q) (he : nr ratR e = ratR.one) (n : Nat) (h : n + 2 ≤ D) :
    Mw A w l (n + 2) = ratR.mul (cN ratR (n + 1)) (I ratR w l (fun u => ratR.mul (ratR.mul (dot ratR e (qm ratR u.1 A).v) (dot ratR e (qm ratR u.1 A).v)) (pwR ratR (qm ratR u.1 A).w n))) := by
  have q := size_A e he A w l D hw (n + 1) (Wn (n + 1)) (v_Wn _) (d_Wn _) (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 (n + 1))) h)
  have a : I ratR w l (fun u => ratR.mul (dot ratR e (qm ratR u.1 A).v) (dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) (Wn (n + 1)))) =
      ratR.mul (ratR.neg (ratR.add (cN ratR (n + 1)) (cN ratR (n + 1)))) (I ratR w l (fun u => ratR.mul (ratR.mul (dot ratR e (qm ratR u.1 A).v) (dot ratR e (qm ratR u.1 A).v)) (pwR ratR (qm ratR u.1 A).w n))) := by
    rw [← I_c]
    refine I_cg ratR w l _ _ (fun u => ?_)
    rw [dv_Wn]
    generalize dot ratR e (qm ratR u.1 A).v = d
    generalize pwR ratR (qm ratR u.1 A).w n = p
    generalize cN ratR (n + 1) = c
    lib_ring
  have b : I ratR w l (fun u => ratR.mul (ratR.add (qm ratR u.1 A).w (qm ratR u.1 A).w) (evP (co (qm ratR u.1 A)) (Wn (n + 1)))) = ratR.mul (ratR.add ratR.one ratR.one) (Mw A w l (n + 2)) := by
    unfold Mw
    rw [← I_c]
    refine I_cg ratR w l _ _ (fun u => ?_)
    rw [ev_Wn]
    show ratR.mul _ (pwR ratR (qm ratR u.1 A).w (n + 1)) = ratR.mul _ (ratR.mul (pwR ratR (qm ratR u.1 A).w (n + 1)) (qm ratR u.1 A).w)
    generalize pwR ratR (qm ratR u.1 A).w (n + 1) = p
    generalize (qm ratR u.1 A).w = y
    lib_ring
  rw [a, b] at q
  apply halve
  revert q
  generalize I ratR w l (fun u => ratR.mul (ratR.mul (dot ratR e (qm ratR u.1 A).v) (dot ratR e (qm ratR u.1 A).v)) (pwR ratR (qm ratR u.1 A).w n)) = x
  generalize Mw A w l (n + 2) = y
  generalize cN ratR (n + 1) = c
  intro q
  have r : ratR.add y y = ratR.neg (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) y)) := by lib_ring
  rw [r, ← q]
  lib_ring

def e1 : V3 Q := ⟨ratR.one, ratR.zero, ratR.zero⟩
def e2 : V3 Q := ⟨ratR.zero, ratR.one, ratR.zero⟩
def e3 : V3 Q := ⟨ratR.zero, ratR.zero, ratR.one⟩
theorem h1 : nr ratR e1 = ratR.one := by
  dsimp only [nr, dot, e1]
  lib_ring
theorem h2 : nr ratR e2 = ratR.one := by
  dsimp only [nr, dot, e2]
  lib_ring
theorem h3 : nr ratR e3 = ratR.one := by
  dsimp only [nr, dot, e3]
  lib_ring

/-- the number 3 -/
def t3 : Q := ratR.add ratR.one (ratR.add ratR.one ratR.one)

include hw in
/-- **the moments, the three directions together** -/
theorem mom3 (n : Nat) (h : n + 2 ≤ D) : ratR.mul t3 (Mw A w l (n + 2)) = ratR.mul (cN ratR (n + 1)) (Mv A w l n) := by
  have a := mom A w l D hw e1 h1 n h
  have b := mom A w l D hw e2 h2 n h
  have c := mom A w l D hw e3 h3 n h
  have s : ratR.mul t3 (Mw A w l (n + 2)) = ratR.add (Mw A w l (n + 2)) (ratR.add (Mw A w l (n + 2)) (Mw A w l (n + 2))) := by
    unfold t3
    generalize Mw A w l (n + 2) = y
    lib_ring
  rw [s]
  refine (congr (congrArg ratR.add a) (congr (congrArg ratR.add b) c)).trans ?_
  have f : ∀ c x y z : Q, ratR.add (ratR.mul c x) (ratR.add (ratR.mul c y) (ratR.mul c z)) = ratR.mul c (ratR.add x (ratR.add y z)) := fun c x y z => by lib_ring
  rw [f, ← I_ad, ← I_ad]
  refine congrArg _ (I_cg ratR w l _ _ (fun u => ?_))
  cases qm ratR u.1 A with | mk q0 qv =>
  cases qv with | mk x y z =>
  dsimp only [nr, dot, e1, e2, e3]
  generalize pwR ratR q0 n = p
  lib_ring

include hw in
/-- the mean of Re (u A) without a weight is 0 -/
theorem mom1 (h : 1 ≤ D) : Mw A w l 1 = ratR.zero := by
  have q := zero_A e1 h1 A w l D hw (Xe e1) (vX e1) (PolyMap.dg_le _ _ h _ (dX e1))
  apply halve
  have a : I ratR w l (fun u => dP (co (qm ratR u.1 A)) (dl e1 (qm ratR u.1 A)) (Xe e1)) = ratR.add (Mw A w l 1) (Mw A w l 1) := by
    unfold Mw
    rw [← I_ad]
    refine I_cg ratR w l _ _ (fun u => ?_)
    rw [xe_d e1 h1]
    show _ = ratR.add (ratR.mul ratR.one _) (ratR.mul ratR.one _)
    rw [ratR.one_mul]
  rw [← a, q]
  exact (ratR.zero_add _).symm

/-! ## the weight -/

/-- the partial sums of a power series -/
def se (c : Nat → Q) (x : Q) : Nat → Q
  | 0 => c 0
  | n + 1 => ratR.add (se c x n) (ratR.mul (c (n + 1)) (pwR ratR x (n + 1)))

include hw in
/-- **the gradient of the action against the action itself, with the weight exp(β Re (u A)) up to any order** -/
theorem grad (β : Q) (c : Nat → Q) (hc : ∀ n, ratR.mul (cN ratR (n + 1)) (c (n + 1)) = ratR.mul β (c n)) : ∀ N, N + 2 ≤ D →
    ratR.mul t3 (I ratR w l (fun u => ratR.mul (qm ratR u.1 A).w (se c (qm ratR u.1 A).w (N + 1)))) =
      ratR.mul β (I ratR w l (fun u => ratR.mul (nr ratR (qm ratR u.1 A).v) (se c (qm ratR u.1 A).w N))) := by
  have st : ∀ N, I ratR w l (fun u => ratR.mul (qm ratR u.1 A).w (se c (qm ratR u.1 A).w (N + 1))) =
      ratR.add (I ratR w l (fun u => ratR.mul (qm ratR u.1 A).w (se c (qm ratR u.1 A).w N))) (ratR.mul (c (N + 1)) (Mw A w l (N + 2))) := fun N => by
    unfold Mw
    rw [← I_c, ← I_ad]
    refine I_cg ratR w l _ _ (fun u => ?_)
    show ratR.mul _ (ratR.add (se c (qm ratR u.1 A).w N) (ratR.mul (c (N + 1)) (pwR ratR (qm ratR u.1 A).w (N + 1)))) = ratR.add _ (ratR.mul _ (ratR.mul (pwR ratR (qm ratR u.1 A).w (N + 1)) (qm ratR u.1 A).w))
    generalize pwR ratR (qm ratR u.1 A).w (N + 1) = p
    generalize se c (qm ratR u.1 A).w N = s
    generalize (qm ratR u.1 A).w = y
    generalize c (N + 1) = d
    lib_ring
  have co : ∀ N, N + 2 ≤ D → ratR.mul t3 (ratR.mul (c (N + 1)) (Mw A w l (N + 2))) = ratR.mul β (ratR.mul (c N) (Mv A w l N)) := fun N h => by
    have a : ratR.mul t3 (ratR.mul (c (N + 1)) (Mw A w l (N + 2))) = ratR.mul (c (N + 1)) (ratR.mul t3 (Mw A w l (N + 2))) := by
      generalize Mw A w l (N + 2) = y
      generalize t3 = t
      lib_ring
    have b : ratR.mul (c (N + 1)) (ratR.mul (cN ratR (N + 1)) (Mv A w l N)) = ratR.mul (ratR.mul (cN ratR (N + 1)) (c (N + 1))) (Mv A w l N) := by
      generalize Mv A w l N = y
      generalize cN ratR (N + 1) = t
      lib_ring
    rw [a, mom3 A w l D hw N h, b, hc]
    generalize Mv A w l N = y
    lib_ring
  intro N
  induction N with
  | zero => 
    intro h
    have z : I ratR w l (fun u => ratR.mul (qm ratR u.1 A).w (se c (qm ratR u.1 A).w 0)) = ratR.zero := by
      have a : I ratR w l (fun u => ratR.mul (qm ratR u.1 A).w (se c (qm ratR u.1 A).w 0)) = ratR.mul (c 0) (Mw A w l 1) := by
        unfold Mw
        rw [← I_c]
        refine I_cg ratR w l _ _ (fun u => ?_)
        show ratR.mul _ (c 0) = ratR.mul (c 0) (ratR.mul ratR.one _)
        generalize (qm ratR u.1 A).w = y
        lib_ring
      rw [a, mom1 A w l D hw (Nat.le_trans (Nat.le_add_left 1 1) h)]
      generalize c 0 = d
      lib_ring
    have v : I ratR w l (fun u => ratR.mul (nr ratR (qm ratR u.1 A).v) (se c (qm ratR u.1 A).w 0)) = ratR.mul (c 0) (Mv A w l 0) := by
      unfold Mv
      rw [← I_c]
      refine I_cg ratR w l _ _ (fun u => ?_)
      show ratR.mul _ (c 0) = ratR.mul (c 0) (ratR.mul _ ratR.one)
      generalize nr ratR (qm ratR u.1 A).v = y
      lib_ring
    rw [st 0, z, ratR.zero_add, v]
    exact co 0 h
  | succ N ih => 
    intro h
    have v : I ratR w l (fun u => ratR.mul (nr ratR (qm ratR u.1 A).v) (se c (qm ratR u.1 A).w (N + 1))) =
        ratR.add (I ratR w l (fun u => ratR.mul (nr ratR (qm ratR u.1 A).v) (se c (qm ratR u.1 A).w N))) (ratR.mul (c (N + 1)) (Mv A w l (N + 1))) := by
      unfold Mv
      rw [← I_c, ← I_ad]
      refine I_cg ratR w l _ _ (fun u => ?_)
      show ratR.mul _ (ratR.add (se c (qm ratR u.1 A).w N) (ratR.mul (c (N + 1)) (pwR ratR (qm ratR u.1 A).w (N + 1)))) = _
      generalize pwR ratR (qm ratR u.1 A).w (N + 1) = p
      generalize se c (qm ratR u.1 A).w N = s
      generalize nr ratR (qm ratR u.1 A).v = y
      generalize c (N + 1) = d
      lib_ring
    have k := ih (Nat.le_trans (Nat.le_succ _) h)
    have k2 := co (N + 1) h
    have di : ∀ t x y : Q, ratR.mul t (ratR.add x y) = ratR.add (ratR.mul t x) (ratR.mul t y) := fun t x y => by lib_ring
    rw [st (N + 1), v, di, di, k, k2]
end

end LinkGrad
#print axioms LinkGrad.ex_coA
#print axioms LinkGrad.ex_MA
#print axioms LinkGrad.ex_A
#print axioms LinkGrad.pd_A
#print axioms LinkGrad.zero_A
#print axioms LinkGrad.byp_A
#print axioms LinkGrad.vX
#print axioms LinkGrad.dX
#print axioms LinkGrad.size_A
#print axioms LinkGrad.len_rp
#print axioms LinkGrad.mem_rp
#print axioms LinkGrad.ev_rp
#print axioms LinkGrad.d_rp
#print axioms LinkGrad.mem1'
#print axioms LinkGrad.v_Wn
#print axioms LinkGrad.d_Wn
#print axioms LinkGrad.ev_Wn
#print axioms LinkGrad.dv_Wn
#print axioms LinkGrad.halve
#print axioms LinkGrad.mom
#print axioms LinkGrad.h1
#print axioms LinkGrad.h2
#print axioms LinkGrad.h3
#print axioms LinkGrad.mom3
#print axioms LinkGrad.mom1
#print axioms LinkGrad.grad
