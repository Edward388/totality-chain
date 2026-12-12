/-
  ns/StartSame.lean — T37 goal G795-C3L-3d-2: the truncated run started at the same datum. If b₀ = a₀ then the
  initial closeness Q_0(a − b) of ns/WindowClose is 0, and with the H² level A_t(b) ≤ Ab for t < n the sum
  S_A = Σ_{t<n} h·A_t(b) is at most n·(h·Ab). Both inputs then depend on a₀, h, ν and the window only.
    dot_self, q0_same, sum_below, sa_level
  Lean 4 core plus ns/WindowClose, ns/Planar3D.
-/
import ns.WindowClose
import ns.Planar3D

namespace StartSame
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  EnstGalerkin EnstGlobal EnstDiff ForceDiff EnstLipschitz CubeCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem dot_self (x : V3 R) : dot3 K (sub3 K x x) (sub3 K x x) = K.zero := by
  cases x with
  | mk p q r =>
    show K.add (K.add (K.mul (K.add p (K.neg p)) (K.add p (K.neg p))) (K.mul (K.add q (K.neg q)) (K.add q (K.neg q))))
      (K.mul (K.add r (K.neg r)) (K.add r (K.neg r))) = K.zero
    lib_ring

/-- **Same start: Q_0(a − b) = 0.** -/
theorem q0_same (l : List I) (kz : I → Mode) (ν h : R) (a b : Nat → I → V3 R) (h0 : ∀ p, b 0 p = a 0 p) :
    Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0 = K.zero := by
  have hd : ∀ p, dot3 K (dS K a b 0 p) (dS K a b 0 p) = K.zero := fun p => by
    show dot3 K (sub3 K (a 0 p) (b 0 p)) (sub3 K (a 0 p) (b 0 p)) = K.zero
    rw [h0 p]
    exact dot_self K (a 0 p)
  have hZ : Zs K l kz (dS K a b) 0 = K.zero :=
    Planar3D.lsum_zero_of K _ (fun r => by
      show K.mul (wt K kz r) (dot3 K (dS K a b 0 r) (dS K a b 0 r)) = K.zero
      rw [hd r]; lib_ring) l
  have hA : As K l kz (dS K a b) 0 = K.zero :=
    Planar3D.lsum_zero_of K _ (fun r => by
      show K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (dS K a b 0 r) (dS K a b 0 r)) = K.zero
      rw [hd r]; lib_ring) l
  show K.add (K.mul ν (Zs K l kz (dS K a b) 0)) (K.mul (K.mul h (K.mul ν ν)) (As K l kz (dS K a b) 0)) = K.zero
  rw [hZ, hA]
  lib_ring

/-- a sum of n terms each at most C (below n) is at most n·C -/
theorem sum_below (f : Nat → R) (C : R) : ∀ n, (∀ j, j < n → Le K O.toCone (f j) C) →
    Le K O.toCone (sumN K f n) (K.mul (castN K n) C)
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul K.zero C; lib_ring⟩
  | n + 1, h => by
    have ih := sum_below f C n (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have s := le_add' K O.toCone _ _ _ _ ih (h n (Nat.lt_succ_self n))
    refine le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.mul (castN K n) C) C) K.zero = K.mul (K.add K.one (castN K n)) C
    lib_ring

/-- **S_A from the level: Σ_{t<n} h·A_t(b) ≤ n·(h·Ab).** -/
theorem sa_level (l : List I) (kz : I → Mode) (h Ab : R) (hh : O.nn h) (b : Nat → I → V3 R) (n : Nat)
    (hlev : ∀ t, t < n → Le K O.toCone (As K l kz b t) Ab) :
    Le K O.toCone (sumN K (fun t => K.mul h (As K l kz b t)) n) (K.mul (castN K n) (K.mul h Ab)) :=
  sum_below K O _ _ n (fun t ht => le_mul_nn K O.toCone _ _ _ hh (hlev t ht))

end Gen

end StartSame

#print axioms StartSame.dot_self
#print axioms StartSame.q0_same
#print axioms StartSame.sum_below
#print axioms StartSame.sa_level
