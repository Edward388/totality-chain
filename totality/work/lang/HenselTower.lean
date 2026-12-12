/-
  lang/HenselTower — Hensel lifting gives root sequences of AlgClos (P2d-0.b'): a simple root of g modulo (ℓ, H)
  lifts to a compatible sequence of roots modulo (ℓ^N, H), i.e. AlgClos.RootSeq ℓ g H. Computation happens in
  ZPRing.polyR (ℤ[y] with equality); the bridge to the ZP functions of AlgClos is
      nz (hcomp g s 1) = g(nz s)     and     nz a − nz b = ℓ^N x + H y  ⇒  EqW H ℓ^N a b.
    liftP g          the integer polynomial g with coefficients in ℤ[y] (constants)
    nz_hcomp         nz (hcomp g s 1) = ev (liftP g) (nz s)
    pw_cstN          (cst ℓ)^N = cst (ℓ^N) in ℤ[y]
    eqW_of           a ring identity in ℤ[y] gives EqW
    rootSeq_hensel   the Newton sequence of HenselMod is a RootSeq
  Lean 4 core plus lang/HenselMod, lang/AlgClos, lang/PDiv, lang/NFBez; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.HenselMod
import lang.AlgClos
import lang.PDiv
import lang.NFBez

namespace HenselTower

open NumField ZPDeg ZPDeg2 ZPRed ZPMod GalFin ZPRing CycAut PDiv NFBez GalRepW AlgClos LibPoly HenselPoly HenselMod

/-- g with constant coefficients in ℤ[y]. -/
def liftP (g : ZP) : List T := g.map cst

/-- Frobenius.pw and LibRing.pw agree. -/
theorem pw_eq {R : Type} (K : DetChain.CRing R) (x : R) : ∀ k, Frobenius.pw K x k = LibRing.pw K x k
  | 0 => rfl
  | k + 1 => by
    show K.mul (Frobenius.pw K x k) x = K.mul (LibRing.pw K x k) x
    rw [pw_eq K x k]

theorem one_pow : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | n + 1 => by
    show (1 : Int) ^ n * 1 = 1
    rw [one_pow n]; rfl

theorem c_one_pow (c : Int) (n : Nat) : c * (1 : Int) ^ n = c := by
  rw [one_pow]; lib_int

theorem nz_hcompAux (s : ZP) : ∀ (g : ZP) (i : Nat),
    nz (hcompAux s 1 g i) = polyR.mul (LibRing.pw polyR (nz s) i) (ev polyR (liftP g) (nz s))
  | [], i => by
    show polyR.zero = polyR.mul (LibRing.pw polyR (nz s) i) polyR.zero
    lib_ring
  | c :: e, i => by
    show nz (addZ (scZ (c * 1 ^ e.length) (powZ s i)) (hcompAux s 1 e (i + 1)))
      = polyR.mul (LibRing.pw polyR (nz s) i) (polyR.add (cst c) (polyR.mul (nz s) (ev polyR (liftP e) (nz s))))
    rw [nz_add, c_one_pow, nz_sc, nz_pow, pw_eq, nz_hcompAux s e (i + 1)]
    show polyR.add (polyR.mul (cst c) (LibRing.pw polyR (nz s) i))
        (polyR.mul (polyR.mul (LibRing.pw polyR (nz s) i) (nz s)) (ev polyR (liftP e) (nz s))) = _
    lib_ring

/-- **hcomp is evaluation**: nz (g(s)) = g(nz s) in ℤ[y]. -/
theorem nz_hcomp (g s : ZP) : nz (hcomp g s 1) = ev polyR (liftP g) (nz s) := by
  show nz (hcompAux s 1 g 0) = _
  rw [nz_hcompAux]
  show polyR.mul polyR.one _ = _
  lib_ring

/-- (cst ℓ)^N = cst (ℓ^N) in ℤ[y], with the power taken in Nat. -/
theorem pw_cstN (l : Nat) : ∀ N, LibRing.pw polyR (cst (Int.ofNat l)) N = cst (Int.ofNat (l ^ N))
  | 0 => show nz [1] = nz [Int.ofNat 1] from rfl
  | N + 1 =>
    (congrArg (fun t => polyR.mul t (cst (Int.ofNat l))) (pw_cstN l N)).trans (cst_mul _ _).symm

theorem ofNat_pow (a : Nat) : ∀ n, Int.ofNat (a ^ n) = Int.ofNat a ^ n
  | 0 => rfl
  | n + 1 => by
    show Int.ofNat (a ^ n * a) = Int.ofNat a ^ n * Int.ofNat a
    rw [← ofNat_pow a n]; rfl

theorem nz_neg (b : ZP) : nz (negZ b) = polyR.neg (nz b) := eqT _ _ fun i => by
  show cf (nz (negZ b)).1 i = cf (neg (nz b)).1 i
  rw [cf_nz, cfN, cf_nz, cf_negZ]

/-- a ring identity nz a − nz b = M x + H y in ℤ[y] gives a ≡ b in ℤ[y]/(H, M). -/
theorem eqW_of (H a b : ZP) (M : Int) (x y : T)
    (h : polyR.add (nz a) (polyR.neg (nz b)) = polyR.add (polyR.mul (cst M) x) (polyR.mul (nz H) y)) :
    EqW H M a b := by
  have hx : polyR.mul (cst M) x = nz (scZ M x.1) := by rw [nz_sc, nz_val]
  have hy : polyR.mul (nz H) y = nz (mulZ H y.1) := by rw [nz_mul, nz_val]
  rw [hx, hy, ← nz_add, ← nz_neg, ← nz_add] at h
  refine ⟨y.1, fun i => ⟨cf x.1 i, ?_⟩⟩
  have hi : cf (nz (addZ a (negZ b))).1 i = cf (nz (addZ (scZ M x.1) (mulZ H y.1))).1 i :=
    congrArg (fun t : T => cf t.1 i) h
  rw [cf_nz, cf_nz, cf_addZ, cf_addZ, cf_negZ, cf_scZ] at hi
  rw [cf_addZ, cf_negZ, hi]
  lib_int

/-- **a simple root modulo (ℓ, H) lifts to a root sequence**: if g(a_0) ∈ (ℓ, H) and g'(a_0) u ∈ 1 + (ℓ, H) in ℤ[y],
  the Newton sequence r N = (henselSeq …).1 is an AlgClos.RootSeq ℓ g H. -/
theorem rootSeq_hensel (ℓ : Nat) (g H : ZP) (a0 u c0 s0 d0 t0 : T)
    (h0 : ev polyR (liftP g) a0 = polyR.add (polyR.mul (cst (Int.ofNat ℓ)) c0) (polyR.mul (nz H) s0))
    (hu0 : polyR.mul (ev polyR (derivP polyR (liftP g)) a0) u
      = polyR.add polyR.one (polyR.add (polyR.mul (cst (Int.ofNat ℓ)) d0) (polyR.mul (nz H) t0))) :
    RootSeq ℓ g H (fun N => (henselSeq polyR (liftP g) u a0 N).1) := fun N =>
  match henselM polyR (liftP g) (nz H) (cst (Int.ofNat ℓ)) u a0 c0 s0 d0 t0 h0 hu0 N with
  | ⟨⟨c, s, hc⟩, _, ⟨e, f, he⟩⟩ =>
    have hpw : LibRing.pw polyR (cst (Int.ofNat ℓ)) N = cst (Int.ofNat (ℓ ^ N)) := by
      exact pw_cstN ℓ N
    ⟨eqW_of H _ [] _ (polyR.mul (cst (Int.ofNat ℓ)) c) s (by
        rw [nz_hcomp, nz_val, hc, ← hpw]
        show polyR.add (polyR.add (polyR.mul (polyR.mul (LibRing.pw polyR (cst (Int.ofNat ℓ)) N) (cst (Int.ofNat ℓ))) c)
          (polyR.mul (nz H) s)) (polyR.neg polyR.zero) = _
        lib_ring),
     eqW_of H _ _ _ (polyR.mul (cst (Int.ofNat ℓ)) e) f (by
        rw [nz_val, nz_val, ← hpw]
        have he' : LibRing.sub polyR (henselSeq polyR (liftP g) u a0 (N + 1)) (henselSeq polyR (liftP g) u a0 N)
            = polyR.add (polyR.mul (polyR.mul (LibRing.pw polyR (cst (Int.ofNat ℓ)) N) (cst (Int.ofNat ℓ))) e)
              (polyR.mul (nz H) f) := he
        have h2 : polyR.add (polyR.mul (polyR.mul (LibRing.pw polyR (cst (Int.ofNat ℓ)) N) (cst (Int.ofNat ℓ))) e)
              (polyR.mul (nz H) f)
            = polyR.add (polyR.mul (LibRing.pw polyR (cst (Int.ofNat ℓ)) N) (polyR.mul (cst (Int.ofNat ℓ)) e))
              (polyR.mul (nz H) f) := by lib_ring
        exact he'.trans h2)⟩

end HenselTower

#print axioms HenselTower.liftP
#print axioms HenselTower.pw_eq
#print axioms HenselTower.one_pow
#print axioms HenselTower.c_one_pow
#print axioms HenselTower.nz_hcompAux
#print axioms HenselTower.nz_hcomp
#print axioms HenselTower.pw_cstN
#print axioms HenselTower.ofNat_pow
#print axioms HenselTower.nz_neg
#print axioms HenselTower.eqW_of
#print axioms HenselTower.rootSeq_hensel
