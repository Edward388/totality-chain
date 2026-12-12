/-
  lang/SplitA11 — T51 / G4 (b2), (E1b uniform) step (U1′) for the class A at a split prime p = 2m + 3: **every
  (α, β) ≠ 0 in (O/p)² with H₂(α, β) = 0 lies in exactly one of the p − 1 ideals I_c (Q(c) = 0) and the two
  π-lattices {φ₁(α′) = φ₂(β) = 0}, {φ₂(α′) = φ₁(β) = 0}, α′ = α + h θ β, h = (p + 1)/2**:
    count_A   Σ_c [Q(c) = 0][c β = α] + [φ₁ α′ = 0 ∧ φ₂ β = 0] + [φ₂ α′ = 0 ∧ φ₁ β = 0] = 1
    wsum2     Σ_c [Q(c) = 0] = p − 1.
  The local isometry G(α, β) = (t α′, t′ β), Φ(t) = (2, 1), Φ(t′) = (h, 1), carries H₂ to N ⊕ N (N(tα′) + N(t′β) =
  H₂(α, β)) and the conic Q(c) = 0 to N c″ = −1 by c″ = t² (c + h θ); lang/SplitAsm11.split_asm finishes.
  All identities are checked in the Φ-coordinates (φ₁, φ₂) with 2h = 1 and r² − r + 3 = 0.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.SplitSum11
import lang.PiA11
import lang.CountC11b
import lib.RingTac
import lib.IntRing

namespace SplitA11

open FTAChain ZMod YMChain FiniteRecChain
open LibRing (castZ)
open SplitPhi11 (phi1 phi2)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

abbrev V := Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)

/-- h = (p + 1)/2, the inverse of 2 mod p. -/
def h : Zp (2 * m + 1 + 1) := castZ (𝔽) (PiA11.tt m + 1)

theorem two_h : (𝔽).mul (castZ (𝔽) 2) (h m) = (𝔽).one := by
  unfold h
  rw [← RedO11.cz_mul, show (2 : Int) * (PiA11.tt m + 1) = ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 by
    rw [PiA11.p_eq]; generalize PiA11.tt m = t; lib_int]
  rw [RedO11.cz_add, LiftC11.cz_p]
  lib_ring

theorem h21 : (𝔽).add ((𝔽).mul (castZ (𝔽) 2) (h m)) ((𝔽).neg (𝔽).one) = (𝔽).zero := by
  rw [two_h]; lib_ring

def ws : V m := ((𝔽).zero, h m)
def addV (x y : V m) : V m := ((𝔽).add x.1 y.1, (𝔽).add x.2 y.2)
def negV (x : V m) : V m := ((𝔽).neg x.1, (𝔽).neg x.2)
def zV : V m := ((𝔽).zero, (𝔽).zero)

/-- t with Φ(t) = (2, 1), t′ with Φ(t′) = (h, 1). -/
def t (r e : Zp (2 * m + 1 + 1)) : V m := SplitAsm11.Psi m r e (castZ (𝔽) 2, (𝔽).one)
def t' (r e : Zp (2 * m + 1 + 1)) : V m := SplitAsm11.Psi m r e (h m, (𝔽).one)

/-- α′ = α + h θ β, A″ = t α′, B″ = t′ β. -/
def ap (a b : V m) : V m := addV m a (CUnique11.mO m (ws m) b)
def A2 (r e : Zp (2 * m + 1 + 1)) (a b : V m) : V m := CUnique11.mO m (t m r e) (ap m a b)
def B2 (r e : Zp (2 * m + 1 + 1)) (b : V m) : V m := CUnique11.mO m (t' m r e) b

/-- c ↦ t² (c + h θ) and its inverse. -/
def sg (r e : Zp (2 * m + 1 + 1)) (c : V m) : V m :=
  CUnique11.mO m (CUnique11.mO m (t m r e) (t m r e)) (addV m c (ws m))
def tu (r e : Zp (2 * m + 1 + 1)) (d : V m) : V m :=
  addV m (CUnique11.mO m (CUnique11.mO m (t' m r e) (t' m r e)) d) (negV m (ws m))

section phi
variable (r : Zp (2 * m + 1 + 1))

theorem p1_add (x y : V m) : phi1 (𝔽) r (addV m x y) = (𝔽).add (phi1 (𝔽) r x) (phi1 (𝔽) r y) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  show (𝔽).add ((𝔽).add x1 y1) ((𝔽).mul ((𝔽).add x2 y2) r)
    = (𝔽).add ((𝔽).add x1 ((𝔽).mul x2 r)) ((𝔽).add y1 ((𝔽).mul y2 r))
  lib_ring

theorem p2_add (x y : V m) : phi2 (𝔽) r (addV m x y) = (𝔽).add (phi2 (𝔽) r x) (phi2 (𝔽) r y) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  show (𝔽).add ((𝔽).add x1 y1) ((𝔽).mul ((𝔽).add x2 y2) ((𝔽).add (𝔽).one ((𝔽).neg r)))
    = (𝔽).add ((𝔽).add x1 ((𝔽).mul x2 ((𝔽).add (𝔽).one ((𝔽).neg r))))
        ((𝔽).add y1 ((𝔽).mul y2 ((𝔽).add (𝔽).one ((𝔽).neg r))))
  lib_ring

theorem p1_neg (x : V m) : phi1 (𝔽) r (negV m x) = (𝔽).neg (phi1 (𝔽) r x) := by
  obtain ⟨x1, x2⟩ := x
  show (𝔽).add ((𝔽).neg x1) ((𝔽).mul ((𝔽).neg x2) r) = (𝔽).neg ((𝔽).add x1 ((𝔽).mul x2 r))
  lib_ring

theorem p2_neg (x : V m) : phi2 (𝔽) r (negV m x) = (𝔽).neg (phi2 (𝔽) r x) := by
  obtain ⟨x1, x2⟩ := x
  show (𝔽).add ((𝔽).neg x1) ((𝔽).mul ((𝔽).neg x2) ((𝔽).add (𝔽).one ((𝔽).neg r)))
    = (𝔽).neg ((𝔽).add x1 ((𝔽).mul x2 ((𝔽).add (𝔽).one ((𝔽).neg r))))
  lib_ring

theorem p1_ws : phi1 (𝔽) r (ws m) = (𝔽).mul (h m) r := by
  show (𝔽).add (𝔽).zero ((𝔽).mul (h m) r) = (𝔽).mul (h m) r
  lib_ring

theorem p2_ws : phi2 (𝔽) r (ws m) = (𝔽).mul (h m) ((𝔽).add (𝔽).one ((𝔽).neg r)) := by
  show (𝔽).add (𝔽).zero ((𝔽).mul (h m) ((𝔽).add (𝔽).one ((𝔽).neg r))) = (𝔽).mul (h m) ((𝔽).add (𝔽).one ((𝔽).neg r))
  lib_ring

theorem p1_th : phi1 (𝔽) r (CountC11b.th m) = r := by
  show (𝔽).add (𝔽).zero ((𝔽).mul (𝔽).one r) = r
  lib_ring

theorem p2_th : phi2 (𝔽) r (CountC11b.th m) = (𝔽).add (𝔽).one ((𝔽).neg r) := by
  show (𝔽).add (𝔽).zero ((𝔽).mul (𝔽).one ((𝔽).add (𝔽).one ((𝔽).neg r))) = (𝔽).add (𝔽).one ((𝔽).neg r)
  lib_ring

theorem p1_z : phi1 (𝔽) r (zV m) = (𝔽).zero := by
  show (𝔽).add (𝔽).zero ((𝔽).mul (𝔽).zero r) = (𝔽).zero
  lib_ring

theorem p2_z : phi2 (𝔽) r (zV m) = (𝔽).zero := by
  show (𝔽).add (𝔽).zero ((𝔽).mul (𝔽).zero ((𝔽).add (𝔽).one ((𝔽).neg r))) = (𝔽).zero
  lib_ring

theorem tr_phi (z : V m) : CountC11b.trO m z = (𝔽).add (phi1 (𝔽) r z) (phi2 (𝔽) r z) := by
  obtain ⟨z1, z2⟩ := z
  show (𝔽).add ((𝔽).mul (castZ (𝔽) 2) z1) z2
    = (𝔽).add ((𝔽).add z1 ((𝔽).mul z2 r)) ((𝔽).add z1 ((𝔽).mul z2 ((𝔽).add (𝔽).one ((𝔽).neg r))))
  lib_ring

end phi

section main

theorem pm1 (r : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (x y : V m) : phi1 (𝔽) r (CUnique11.mO m x y) = (𝔽).mul (phi1 (𝔽) r x) (phi1 (𝔽) r y) :=
  SplitPhi11.phi1_mul (𝔽) r hr x y
theorem pm2 (r : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (x y : V m) : phi2 (𝔽) r (CUnique11.mO m x y) = (𝔽).mul (phi2 (𝔽) r x) (phi2 (𝔽) r y) :=
  SplitPhi11.phi2_mul (𝔽) r hr x y
theorem pn (r : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (x : V m) : CUnique11.nO m x = (𝔽).mul (phi1 (𝔽) r x) (phi2 (𝔽) r x) :=
  SplitPhi11.phi_norm (𝔽) r hr x

theorem phi_inj (r e : Zp (2 * m + 1 + 1)) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (x y : V m) (h1 : phi1 (𝔽) r x = phi1 (𝔽) r y) (h2 : phi2 (𝔽) r x = phi2 (𝔽) r y) : x = y :=
  calc x = SplitAsm11.Psi m r e (SplitAsm11.Phi m r x) := (SplitAsm11.psi_phi m r e he x).symm
    _ = SplitAsm11.Psi m r e (SplitAsm11.Phi m r y) := by
        show SplitAsm11.Psi m r e (phi1 (𝔽) r x, phi2 (𝔽) r x) = SplitAsm11.Psi m r e (phi1 (𝔽) r y, phi2 (𝔽) r y)
        rw [h1, h2]
    _ = y := SplitAsm11.psi_phi m r e he y

theorem t1 (r e : Zp (2 * m + 1 + 1)) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) : phi1 (𝔽) r (t m r e) = castZ (𝔽) 2 := congrArg Prod.fst (SplitAsm11.phi_psi m r e he _)
theorem t2 (r e : Zp (2 * m + 1 + 1)) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) : phi2 (𝔽) r (t m r e) = (𝔽).one := congrArg Prod.snd (SplitAsm11.phi_psi m r e he _)
theorem t1' (r e : Zp (2 * m + 1 + 1)) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) : phi1 (𝔽) r (t' m r e) = h m := congrArg Prod.fst (SplitAsm11.phi_psi m r e he _)
theorem t2' (r e : Zp (2 * m + 1 + 1)) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) : phi2 (𝔽) r (t' m r e) = (𝔽).one := congrArg Prod.snd (SplitAsm11.phi_psi m r e he _)

/-- k x = 0 ⇔ x = 0 for a unit k. -/
theorem zero_of (k ki x : Zp (2 * m + 1 + 1)) (hk : (𝔽).mul ki k = (𝔽).one) (hx : (𝔽).mul k x = (𝔽).zero) :
    x = (𝔽).zero :=
  calc x = (𝔽).mul ((𝔽).mul ki k) x := by rw [hk]; lib_ring
    _ = (𝔽).mul ki ((𝔽).mul k x) := by lib_ring
    _ = (𝔽).zero := by rw [hx]; lib_ring

theorem dzs (k1 k1i k2 k2i x y : Zp (2 * m + 1 + 1)) (hk1 : (𝔽).mul k1i k1 = (𝔽).one)
    (hk2 : (𝔽).mul k2i k2 = (𝔽).one) :
    SplitCnt11.dz m ((𝔽).mul k1 x) ((𝔽).mul k2 y) = SplitCnt11.dz m x y := by
  by_cases hx : x = (𝔽).zero
  · by_cases hy : y = (𝔽).zero
    · have e1 : (𝔽).mul k1 x = (𝔽).zero := by rw [hx]; lib_ring
      have e2 : (𝔽).mul k2 y = (𝔽).zero := by rw [hy]; lib_ring
      rw [SplitCnt11.dz_one m _ _ e1 e2, SplitCnt11.dz_one m x y hx hy]
    · rw [SplitCnt11.dz_r m _ _ (fun k => hy (zero_of m k2 k2i y hk2 k)), SplitCnt11.dz_r m x y hy]
  · rw [SplitCnt11.dz_l m _ _ (fun k => hx (zero_of m k1 k1i x hk1 k)), SplitCnt11.dz_l m x y hx]

theorem ki2 : (𝔽).mul (h m) (castZ (𝔽) 2) = (𝔽).one := by
  rw [show (𝔽).mul (h m) (castZ (𝔽) 2) = (𝔽).mul (castZ (𝔽) 2) (h m) by lib_ring]; exact two_h m
theorem ki1 : (𝔽).mul (𝔽).one (𝔽).one = (𝔽).one := by lib_ring

theorem pa1 (r : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (a b : V m) : phi1 (𝔽) r (ap m a b)
    = (𝔽).add (phi1 (𝔽) r a) ((𝔽).mul ((𝔽).mul (h m) r) (phi1 (𝔽) r b)) := by
  unfold ap; rw [p1_add, pm1 m r hr, p1_ws]
theorem pa2 (r : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (a b : V m) : phi2 (𝔽) r (ap m a b)
    = (𝔽).add (phi2 (𝔽) r a) ((𝔽).mul ((𝔽).mul (h m) ((𝔽).add (𝔽).one ((𝔽).neg r))) (phi2 (𝔽) r b)) := by
  unfold ap; rw [p2_add, pm2 m r hr, p2_ws]

/-- the first π-indicator is preserved by G. -/
theorem dz_a (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (a b : V m) :
    SplitCnt11.dz m (phi1 (𝔽) r (A2 m r e a b)) (phi2 (𝔽) r (B2 m r e b))
      = SplitCnt11.dz m (phi1 (𝔽) r (ap m a b)) (phi2 (𝔽) r b) := by
  unfold A2 B2
  rw [pm1 m r hr, pm2 m r hr, t1 m r e he, t2' m r e he]
  exact dzs m _ (h m) _ (𝔽).one _ _ (ki2 m) (ki1 m)

theorem dz_b (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (a b : V m) :
    SplitCnt11.dz m (phi2 (𝔽) r (A2 m r e a b)) (phi1 (𝔽) r (B2 m r e b))
      = SplitCnt11.dz m (phi2 (𝔽) r (ap m a b)) (phi1 (𝔽) r b) := by
  unfold A2 B2
  rw [pm2 m r hr, pm1 m r hr, t2 m r e he, t1' m r e he]
  exact dzs m _ (𝔽).one _ (castZ (𝔽) 2) _ _ (ki1 m) (two_h m)

/-- **N(A″) + N(B″) = 0** from H₂(α, β) = 0. -/
theorem iso_G (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (a b : V m) (hH : CountC11b.h2O m a b = (𝔽).zero) :
    (𝔽).add (CUnique11.nO m (A2 m r e a b)) (CUnique11.nO m (B2 m r e b)) = (𝔽).zero := by
  unfold CountC11b.h2O at hH
  rw [pn m r hr a, pn m r hr b, tr_phi m r, pm1 m r hr, pm2 m r hr, PiRed11.phi1_cj, PiRed11.phi2_cj,
    pm1 m r hr, pm2 m r hr, p1_th, p2_th] at hH
  rw [pn m r hr, pn m r hr]
  unfold A2 B2
  rw [pm1 m r hr, pm2 m r hr, pm1 m r hr, pm2 m r hr, t1 m r e he, t2 m r e he, t1' m r e he, t2' m r e he,
    pa1 m r hr, pa2 m r hr]
  generalize phi1 (𝔽) r a = A1 at hH ⊢
  generalize phi2 (𝔽) r a = A2 at hH ⊢
  generalize phi1 (𝔽) r b = B1 at hH ⊢
  generalize phi2 (𝔽) r b = B2 at hH ⊢
  calc _ = (𝔽).add ((𝔽).add
            ((𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).mul A1 A2))
              ((𝔽).add ((𝔽).mul A2 ((𝔽).mul r B1)) ((𝔽).mul A1 ((𝔽).mul ((𝔽).add (𝔽).one ((𝔽).neg r)) B2))))
              ((𝔽).mul (castZ (𝔽) 2) ((𝔽).mul B1 B2)))
            ((𝔽).mul ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) (h m)) ((𝔽).neg (𝔽).one))
              ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).add (𝔽).one ((𝔽).neg r)) ((𝔽).mul A1 B2)) ((𝔽).mul r ((𝔽).mul A2 B1)))
                ((𝔽).mul ((𝔽).add ((𝔽).mul (castZ (𝔽) 3) (h m)) (castZ (𝔽) 2)) ((𝔽).mul B1 B2)))))
          ((𝔽).neg ((𝔽).mul ((𝔽).mul (castZ (𝔽) 2) ((𝔽).mul (h m) (h m)))
            ((𝔽).mul ((𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3)) ((𝔽).mul B1 B2)))) := by lib_ring
    _ = (𝔽).zero := by rw [hH, h21 m, hr]; lib_ring

/-- the inverse map. -/
theorem p_sg1 (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (c : V m) : phi1 (𝔽) r (sg m r e c)
    = (𝔽).mul ((𝔽).mul (castZ (𝔽) 2) (castZ (𝔽) 2)) ((𝔽).add (phi1 (𝔽) r c) ((𝔽).mul (h m) r)) := by
  unfold sg; rw [pm1 m r hr, pm1 m r hr, t1 m r e he, p1_add, p1_ws]
theorem p_sg2 (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (c : V m) : phi2 (𝔽) r (sg m r e c)
    = (𝔽).mul ((𝔽).mul (𝔽).one (𝔽).one) ((𝔽).add (phi2 (𝔽) r c) ((𝔽).mul (h m) ((𝔽).add (𝔽).one ((𝔽).neg r)))) := by
  unfold sg; rw [pm2 m r hr, pm2 m r hr, t2 m r e he, p2_add, p2_ws]
theorem p_tu1 (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (d : V m) : phi1 (𝔽) r (tu m r e d)
    = (𝔽).add ((𝔽).mul ((𝔽).mul (h m) (h m)) (phi1 (𝔽) r d)) ((𝔽).neg ((𝔽).mul (h m) r)) := by
  unfold tu; rw [p1_add, pm1 m r hr, pm1 m r hr, t1' m r e he, p1_neg, p1_ws]
theorem p_tu2 (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (d : V m) : phi2 (𝔽) r (tu m r e d)
    = (𝔽).add ((𝔽).mul ((𝔽).mul (𝔽).one (𝔽).one) (phi2 (𝔽) r d))
        ((𝔽).neg ((𝔽).mul (h m) ((𝔽).add (𝔽).one ((𝔽).neg r)))) := by
  unfold tu; rw [p2_add, pm2 m r hr, pm2 m r hr, t2' m r e he, p2_neg, p2_ws]

theorem four_hh (x : Zp (2 * m + 1 + 1)) :
    (𝔽).mul ((𝔽).mul (castZ (𝔽) 2) (castZ (𝔽) 2)) ((𝔽).mul ((𝔽).mul (h m) (h m)) x) = x := by
  calc _ = (𝔽).add x ((𝔽).mul ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) (h m)) ((𝔽).neg (𝔽).one))
            ((𝔽).mul ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) (h m)) (𝔽).one) x)) := by lib_ring
    _ = x := by rw [h21 m]; lib_ring

theorem sg_tu (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (d : V m) : sg m r e (tu m r e d) = d := by
  apply phi_inj m r e he
  · rw [p_sg1 m r e hr he, p_tu1 m r e hr he]
    rw [show (𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).mul (h m) (h m)) (phi1 (𝔽) r d)) ((𝔽).neg ((𝔽).mul (h m) r)))
        ((𝔽).mul (h m) r) = (𝔽).mul ((𝔽).mul (h m) (h m)) (phi1 (𝔽) r d) by lib_ring]
    exact four_hh m _
  · rw [p_sg2 m r e hr he, p_tu2 m r e hr he]
    lib_ring

theorem tu_sg (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (c : V m) : tu m r e (sg m r e c) = c := by
  apply phi_inj m r e he
  · rw [p_tu1 m r e hr he, p_sg1 m r e hr he]
    rw [show (𝔽).mul ((𝔽).mul (h m) (h m)) ((𝔽).mul ((𝔽).mul (castZ (𝔽) 2) (castZ (𝔽) 2))
          ((𝔽).add (phi1 (𝔽) r c) ((𝔽).mul (h m) r)))
        = (𝔽).mul ((𝔽).mul (castZ (𝔽) 2) (castZ (𝔽) 2)) ((𝔽).mul ((𝔽).mul (h m) (h m))
          ((𝔽).add (phi1 (𝔽) r c) ((𝔽).mul (h m) r))) by lib_ring, four_hh m]
    lib_ring
  · rw [p_tu2 m r e hr he, p_sg2 m r e hr he]
    lib_ring

/-- 2 q = 0 ⇔ q = 0. -/
theorem dl2 (q : Zp (2 * m + 1 + 1)) :
    delta LibInt.intR ((𝔽).mul (castZ (𝔽) 2) q) (𝔽).zero = delta LibInt.intR q (𝔽).zero := by
  by_cases hq : q = (𝔽).zero
  · have e2 : (𝔽).mul (castZ (𝔽) 2) q = (𝔽).zero := by rw [hq]; lib_ring
    rw [Pairs.dg_one _ _ hq, Pairs.dg_one _ _ e2]
  · rw [Pairs.dg_zero _ _ hq, Pairs.dg_zero _ _ (fun k => hq (zero_of m _ (h m) q (ki2 m) k))]

/-- **the conic goes to the norm −1 locus: wc(c″) = [Q(c) = 0].** -/
theorem wc_sg (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (c : V m) : CountC11.wc m (sg m r e c) = CountC11b.wc2 m c := by
  have key : (𝔽).add (CUnique11.nO m (sg m r e c)) (𝔽).one = (𝔽).mul (castZ (𝔽) 2) (CountC11b.qO m c) := by
    unfold CountC11b.qO
    rw [pn m r hr (sg m r e c), p_sg1 m r e hr he, p_sg2 m r e hr he, pn m r hr c, tr_phi m r, pm1 m r hr, pm2 m r hr,
      PiRed11.phi1_cj, PiRed11.phi2_cj, p1_th, p2_th]
    generalize phi1 (𝔽) r c = C1
    generalize phi2 (𝔽) r c = C2
    calc _ = (𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).mul C1 C2))
              ((𝔽).add ((𝔽).mul C2 r) ((𝔽).mul C1 ((𝔽).add (𝔽).one ((𝔽).neg r))))) (castZ (𝔽) 2)))
            ((𝔽).mul ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) (h m)) ((𝔽).neg (𝔽).one))
              ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).mul (castZ (𝔽) 2) ((𝔽).add (𝔽).one ((𝔽).neg r))) C1)
                ((𝔽).mul ((𝔽).mul (castZ (𝔽) 2) r) C2))
                ((𝔽).mul (castZ (𝔽) 3) ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) (h m)) (𝔽).one)))))
          ((𝔽).neg ((𝔽).mul ((𝔽).mul (castZ (𝔽) 4) ((𝔽).mul (h m) (h m)))
            ((𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3)))) := by lib_ring
      _ = _ := by rw [h21 m, hr]; lib_ring
  unfold CountC11.wc CountC11b.wc2
  rw [key]
  exact dl2 m _

theorem lin_iff (k ki u v E : Zp (2 * m + 1 + 1)) (hk : (𝔽).mul ki k = (𝔽).one) :
    (𝔽).add ((𝔽).mul k u) E = (𝔽).add ((𝔽).mul k v) E ↔ u = v := by
  constructor
  · intro hE
    have hd : (𝔽).mul k ((𝔽).add u ((𝔽).neg v)) = (𝔽).zero := by
      calc _ = (𝔽).add ((𝔽).add ((𝔽).mul k u) E) ((𝔽).neg ((𝔽).add ((𝔽).mul k v) E)) := by lib_ring
        _ = (𝔽).zero := by rw [hE]; lib_ring
    have h0 := zero_of m k ki _ hk hd
    calc u = (𝔽).add ((𝔽).add u ((𝔽).neg v)) v := by lib_ring
      _ = v := by rw [h0]; lib_ring
  · intro huv; rw [huv]

/-- **G carries c β = α to c″ β″ = α″.** -/
theorem eq_sg (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (a b c : V m) :
    CUnique11.mO m (sg m r e c) (B2 m r e b) = A2 m r e a b ↔ CUnique11.mO m c b = a := by
  have e1 : phi1 (𝔽) r (CUnique11.mO m (sg m r e c) (B2 m r e b))
      = (𝔽).add ((𝔽).mul (castZ (𝔽) 2) (phi1 (𝔽) r (CUnique11.mO m c b)))
          ((𝔽).mul (castZ (𝔽) 2) ((𝔽).mul ((𝔽).mul (h m) r) (phi1 (𝔽) r b))) := by
    unfold B2
    rw [pm1 m r hr (sg m r e c) (CUnique11.mO m (t' m r e) b), p_sg1 m r e hr he, pm1 m r hr (t' m r e) b, t1' m r e he,
      pm1 m r hr c b]
    generalize phi1 (𝔽) r c = C1
    generalize phi1 (𝔽) r b = B1
    calc _ = (𝔽).add ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).mul C1 B1))
            ((𝔽).mul (castZ (𝔽) 2) ((𝔽).mul ((𝔽).mul (h m) r) B1)))
          ((𝔽).mul ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) (h m)) ((𝔽).neg (𝔽).one))
            ((𝔽).add ((𝔽).mul (castZ (𝔽) 2) ((𝔽).mul C1 B1)) ((𝔽).mul (castZ (𝔽) 2) ((𝔽).mul ((𝔽).mul (h m) r) B1)))) := by
          lib_ring
      _ = _ := by rw [h21 m]; lib_ring
  have e2 : phi1 (𝔽) r (A2 m r e a b)
      = (𝔽).add ((𝔽).mul (castZ (𝔽) 2) (phi1 (𝔽) r a))
          ((𝔽).mul (castZ (𝔽) 2) ((𝔽).mul ((𝔽).mul (h m) r) (phi1 (𝔽) r b))) := by
    unfold A2
    rw [pm1 m r hr, t1 m r e he, pa1 m r hr]
    lib_ring
  have f1 : phi2 (𝔽) r (CUnique11.mO m (sg m r e c) (B2 m r e b))
      = (𝔽).add ((𝔽).mul (𝔽).one (phi2 (𝔽) r (CUnique11.mO m c b)))
          ((𝔽).mul ((𝔽).mul (h m) ((𝔽).add (𝔽).one ((𝔽).neg r))) (phi2 (𝔽) r b)) := by
    unfold B2
    rw [pm2 m r hr (sg m r e c) (CUnique11.mO m (t' m r e) b), p_sg2 m r e hr he, pm2 m r hr (t' m r e) b, t2' m r e he,
      pm2 m r hr c b]
    lib_ring
  have f2 : phi2 (𝔽) r (A2 m r e a b)
      = (𝔽).add ((𝔽).mul (𝔽).one (phi2 (𝔽) r a))
          ((𝔽).mul ((𝔽).mul (h m) ((𝔽).add (𝔽).one ((𝔽).neg r))) (phi2 (𝔽) r b)) := by
    unfold A2
    rw [pm2 m r hr, t2 m r e he, pa2 m r hr]
    lib_ring
  constructor
  · intro hq
    apply phi_inj m r e he
    · exact (lin_iff m _ (h m) _ _ _ (ki2 m)).1 (e1.symm.trans ((congrArg (phi1 (𝔽) r) hq).trans e2))
    · exact (lin_iff m _ (𝔽).one _ _ _ (ki1 m)).1 (f1.symm.trans ((congrArg (phi2 (𝔽) r) hq).trans f2))
  · intro hq
    apply phi_inj m r e he
    · rw [e1, e2, hq]
    · rw [f1, f2, hq]

/-- **the conic count, moved by G.** -/
theorem sum_G (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (a b : V m) :
    sumK LibInt.intR (fun c => (LibInt.intR).mul (CountC11b.wc2 m c) (delta LibInt.intR (CUnique11.mO m c b) a)) (Pairs.pL m)
      = sumK LibInt.intR (fun c => (LibInt.intR).mul (CountC11.wc m c)
          (delta LibInt.intR (CUnique11.mO m c (B2 m r e b)) (A2 m r e a b))) (Pairs.pL m) := by
  have term : ∀ c, (LibInt.intR).mul (CountC11b.wc2 m c) (delta LibInt.intR (CUnique11.mO m c b) a)
      = (LibInt.intR).mul (CountC11.wc m (sg m r e c))
          (delta LibInt.intR (CUnique11.mO m (sg m r e c) (B2 m r e b)) (A2 m r e a b)) := by
    intro c
    rw [wc_sg m r e hr he]
    by_cases hq : CUnique11.mO m c b = a
    · rw [Pairs.dg_one _ _ hq, Pairs.dg_one _ _ ((eq_sg m r e hr he a b c).2 hq)]
    · rw [Pairs.dg_zero _ _ hq, Pairs.dg_zero _ _ (fun k => hq ((eq_sg m r e hr he a b c).1 k))]
  rw [sumK_ext LibInt.intR _ _ term]
  exact reindex LibInt.intR (Pairs.pL m) (Pairs.complete_prod m) (sg m r e) (tu m r e)
    (tu_sg m r e hr he) (sg_tu m r e hr he)
    (fun c => (LibInt.intR).mul (CountC11.wc m c) (delta LibInt.intR (CUnique11.mO m c (B2 m r e b)) (A2 m r e a b)))

/-- **Σ_c [Q(c) = 0] = p − 1 at a split prime.** -/
theorem wsum2 (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (CountC11b.wc2 m) (Pairs.pL m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1 := by
  rw [sumK_ext LibInt.intR _ _ (fun c => (wc_sg m r e hr he c).symm)]
  rw [reindex LibInt.intR (Pairs.pL m) (Pairs.complete_prod m) (sg m r e) (tu m r e)
    (tu_sg m r e hr he) (sg_tu m r e hr he) (CountC11.wc m)]
  exact SplitSum11.wsum_split m hpr r e hr he

/-- **the per-vector count for the class A at a split prime.** -/
theorem count_A (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero) (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (a b : V m) (hH : CountC11b.h2O m a b = (𝔽).zero) (hne : ¬ (a = ((𝔽).zero, (𝔽).zero) ∧ b = ((𝔽).zero, (𝔽).zero))) :
    sumK LibInt.intR (fun c => (LibInt.intR).mul (CountC11b.wc2 m c) (delta LibInt.intR (CUnique11.mO m c b) a)) (Pairs.pL m)
      + SplitCnt11.dz m (phi1 (𝔽) r (ap m a b)) (phi2 (𝔽) r b) + SplitCnt11.dz m (phi2 (𝔽) r (ap m a b)) (phi1 (𝔽) r b) = 1 := by
  rw [sum_G m r e hr he, ← dz_a m r e hr he, ← dz_b m r e hr he]
  refine SplitAsm11.split_asm m hpr r e hr he _ _ (iso_G m r e hr he a b hH) ?_
  intro ⟨hA, hB⟩
  have b1 : phi1 (𝔽) r b = (𝔽).zero := by
    have k : (𝔽).mul (h m) (phi1 (𝔽) r b) = (𝔽).zero := by
      have := congrArg (phi1 (𝔽) r) hB
      unfold B2 at this
      rw [pm1 m r hr, t1' m r e he] at this
      exact this.trans (p1_z m r)
    exact zero_of m _ (castZ (𝔽) 2) _ (two_h m) k
  have b2 : phi2 (𝔽) r b = (𝔽).zero := by
    have k : (𝔽).mul (𝔽).one (phi2 (𝔽) r b) = (𝔽).zero := by
      have := congrArg (phi2 (𝔽) r) hB
      unfold B2 at this
      rw [pm2 m r hr, t2' m r e he] at this
      exact this.trans (p2_z m r)
    exact zero_of m _ (𝔽).one _ (ki1 m) k
  have a1 : phi1 (𝔽) r a = (𝔽).zero := by
    have k : (𝔽).mul (castZ (𝔽) 2) (phi1 (𝔽) r (ap m a b)) = (𝔽).zero := by
      have := congrArg (phi1 (𝔽) r) hA
      unfold A2 at this
      rw [pm1 m r hr, t1 m r e he] at this
      exact this.trans (p1_z m r)
    have k2 := zero_of m _ (h m) _ (ki2 m) k
    rw [pa1 m r hr, b1] at k2
    calc phi1 (𝔽) r a = (𝔽).add (phi1 (𝔽) r a) ((𝔽).mul ((𝔽).mul (h m) r) (𝔽).zero) := by lib_ring
      _ = (𝔽).zero := k2
  have a2 : phi2 (𝔽) r a = (𝔽).zero := by
    have k : (𝔽).mul (𝔽).one (phi2 (𝔽) r (ap m a b)) = (𝔽).zero := by
      have := congrArg (phi2 (𝔽) r) hA
      unfold A2 at this
      rw [pm2 m r hr, t2 m r e he] at this
      exact this.trans (p2_z m r)
    have k2 := zero_of m _ (𝔽).one _ (ki1 m) k
    rw [pa2 m r hr, b2] at k2
    calc phi2 (𝔽) r a = (𝔽).add (phi2 (𝔽) r a)
          ((𝔽).mul ((𝔽).mul (h m) ((𝔽).add (𝔽).one ((𝔽).neg r))) (𝔽).zero) := by lib_ring
      _ = (𝔽).zero := k2
  exact hne ⟨phi_inj m r e he a (zV m) (a1.trans (p1_z m r).symm) (a2.trans (p2_z m r).symm),
    phi_inj m r e he b (zV m) (b1.trans (p1_z m r).symm) (b2.trans (p2_z m r).symm)⟩

end main

end SplitA11

#print axioms SplitA11.V
#print axioms SplitA11.h
#print axioms SplitA11.two_h
#print axioms SplitA11.h21
#print axioms SplitA11.ws
#print axioms SplitA11.addV
#print axioms SplitA11.negV
#print axioms SplitA11.zV
#print axioms SplitA11.t
#print axioms SplitA11.t'
#print axioms SplitA11.ap
#print axioms SplitA11.A2
#print axioms SplitA11.B2
#print axioms SplitA11.sg
#print axioms SplitA11.tu
#print axioms SplitA11.p1_add
#print axioms SplitA11.p2_add
#print axioms SplitA11.p1_neg
#print axioms SplitA11.p2_neg
#print axioms SplitA11.p1_ws
#print axioms SplitA11.p2_ws
#print axioms SplitA11.p1_th
#print axioms SplitA11.p2_th
#print axioms SplitA11.p1_z
#print axioms SplitA11.p2_z
#print axioms SplitA11.tr_phi
#print axioms SplitA11.pm1
#print axioms SplitA11.pm2
#print axioms SplitA11.pn
#print axioms SplitA11.phi_inj
#print axioms SplitA11.t1
#print axioms SplitA11.t2
#print axioms SplitA11.t1'
#print axioms SplitA11.t2'
#print axioms SplitA11.zero_of
#print axioms SplitA11.dzs
#print axioms SplitA11.ki2
#print axioms SplitA11.ki1
#print axioms SplitA11.pa1
#print axioms SplitA11.pa2
#print axioms SplitA11.dz_a
#print axioms SplitA11.dz_b
#print axioms SplitA11.iso_G
#print axioms SplitA11.p_sg1
#print axioms SplitA11.p_sg2
#print axioms SplitA11.p_tu1
#print axioms SplitA11.p_tu2
#print axioms SplitA11.four_hh
#print axioms SplitA11.sg_tu
#print axioms SplitA11.tu_sg
#print axioms SplitA11.dl2
#print axioms SplitA11.wc_sg
#print axioms SplitA11.lin_iff
#print axioms SplitA11.eq_sg
#print axioms SplitA11.sum_G
#print axioms SplitA11.wsum2
#print axioms SplitA11.count_A
