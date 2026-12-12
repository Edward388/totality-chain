/-
  ns/TriEventual.lean — T37 (goal G859c2-s3q): a bound at every time after T + 1 from Leray restarts, uniform in the
  truncation, over an ordered field. If every block [m+1, m+T+1] contains a restart s after which Z ≤ Zb for Nw ≥ T
  steps, then Z_t ≤ Zb for every t ≥ T + 1 (eventual_of_restarts: t = m + T + 1 = s + d with d ≤ T). With
  TriJoint.leray_restartP (enstrophy sum c·ΣZ ≤ B, B ≤ c(T+1)Y, CFL budget with Y) this is eventualP: the discrete,
  truncation-uniform form of Leray's eventual regularity for the projected Galerkin scheme.
    cancel_r, le_add_r, le_tr, eventual_of_restarts, eventualP
  Lean 4 core plus ns/TriJoint.
-/
import ns.TriJoint

namespace TriEventual
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- right cancellation in Nat, by hand -/
theorem cancel_r : ∀ (a : Nat) {b c : Nat}, b + a = c + a → b = c
  | 0, _, _, h => h
  | a + 1, _, _, h => cancel_r a (Nat.succ.inj h)

/-- n ≤ n + k, by hand -/
theorem le_add_r (n : Nat) : ∀ k, n ≤ n + k
  | 0 => Nat.le.refl
  | k + 1 => Nat.le.step (le_add_r n k)

/-- transitivity of ≤ on Nat, by hand -/
theorem le_tr {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

/-- **Restarts in every block of T + 1 steps, each good for Nw ≥ T steps ⇒ Z ≤ Zb after T + 1.** -/
theorem eventual_of_restarts (Z : Nat → R) (Zb : R) (T Nw : Nat) (hTN : T ≤ Nw)
    (hr : ∀ m, ∃ s, m + 1 ≤ s ∧ s ≤ m + T + 1 ∧ ∀ t, t ≤ Nw → Le K O.toCone (Z (s + t)) Zb) (m : Nat) :
    Le K O.toCone (Z (m + T + 1)) Zb := by
  obtain ⟨s, hs1, hs2, hall⟩ := hr m
  obtain ⟨e, he⟩ := BadRun.le_split hs1
  obtain ⟨d, hd⟩ := BadRun.le_split hs2
  have h3 : T + (m + 1) = (e + d) + (m + 1) := by
    calc T + (m + 1) = m + T + 1 := by show (T + m) + 1 = m + T + 1; rw [Nat.add_comm T m]
      _ = s + d := hd
      _ = (m + 1 + e) + d := by rw [he]
      _ = (e + d) + (m + 1) := by
        rw [Nat.add_comm (m + 1) e, Nat.add_assoc e (m + 1) d, Nat.add_comm (m + 1) d, ← Nat.add_assoc]
  have h4 : T = e + d := cancel_r (m + 1) h3
  have hdT : d ≤ Nw := le_tr (by rw [h4, Nat.add_comm e d]; exact le_add_r d e) hTN
  rw [hd]
  exact hall d hdT

end Ring

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Z_t ≤ Zb for every t ≥ T + 1, uniform in the truncation.** -/
theorem eventualP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν κ : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hcfl : Le K O.toCone (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1)))))
      κ) (hκ : O.nn κ)
    (c B Y : R) (hc : O.nn c)
    (hsum : ∀ n, Le K O.toCone (K.mul c (sumN K (fun k => TriSum.Zf K l (wt K kz) u (k + 1)) n)) B)
    (T Nw : Nat) (hTN : T ≤ Nw) (Zb : R) (hZb : O.nn Zb)
    (hcT0 : K.mul c (castN K (T + 1)) ≠ K.zero)
    (hBY : Le K O.toCone B (K.mul (K.mul c (castN K (T + 1))) Y))
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hbud : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν Y))
          (K.mul (K.add κ κ) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) Y)))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K Nw) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb)) :
    ∀ m, Le K O.toCone (TriSum.Zf K l (wt K kz) u (m + T + 1)) Zb :=
  eventual_of_restarts K O (TriSum.Zf K l (wt K kz) u) Zb T Nw hTN (fun m =>
    TriJoint.leray_restartP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν κ hh hν hs hP hcfl hκ c B Y hc hsum m T Nw Zb hZb hcT0 hBY hc0 hbud)

end Gen

end TriEventual

#print axioms TriEventual.cancel_r
#print axioms TriEventual.le_add_r
#print axioms TriEventual.le_tr
#print axioms TriEventual.eventual_of_restarts
#print axioms TriEventual.eventualP
