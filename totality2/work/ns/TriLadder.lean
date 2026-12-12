/-
  ns/TriLadder.lean — T37 (goal G859c2-s3n, piece b): one rung of the restart ladder for the explicit Galerkin scheme,
  uniform in the truncation, over an ordered field. With c = m′ν (m′ = (ν²+ν²)(1+1)) and K₃ = (h+h)·C:
    window 1:  c·Z_0 + (h+h)ν⁴A_0 + K₃·(T+1)·Zb³ ≤ c·Zb,
    rung:      (c·Zb + c·Zb) + K₃·N′·Zb′³ ≤ c·Zb′,
  there is s ∈ [1, T+1] with Z_{s+t} ≤ Zb′ for every t ≤ N′ (and Z_s ≤ Zb): TriRestart.restart_point gives s with
  (h+h)ν⁴A_s ≤ (T+1)(h+h)ν⁴A_s ≤ c·Zb, then TriLocal.tri_local for the run t ↦ u_{s+t}.
    le_cast_mul, rung
  Lean 4 core plus ns/TriRestart.
-/
import ns.TriRestart

namespace TriLadder
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- x ≤ (T+1)·x for x ≥ 0 -/
theorem le_cast_mul (x : R) (hx : O.nn x) (T : Nat) : Le K O.toCone x (K.mul (castN K (T + 1)) x) :=
  ⟨K.mul (castN K T) x, O.nn_mul _ _ (NS3DScheme.castN_nn K O T) hx, by
    show K.add x (K.mul (castN K T) x) = K.mul (K.add K.one (castN K T)) x
    lib_ring⟩

end Ring

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **One rung: a restart s ∈ [1, T+1] after which Z ≤ Zb′ for N′ more steps.** -/
theorem rung (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r))
    (T N' : Nat) (Zb Zb' : R) (hZb : O.nn Zb) (hZb' : O.nn Zb')
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hbud : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u 0)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u 0))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K (T + 1)) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb))
    (hrung : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb)
          (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K N') (K.mul Zb' (K.mul Zb' Zb')))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb')) :
    ∃ s, 1 ≤ s ∧ s ≤ T + 1 ∧ Le K O.toCone (TriSum.Zf K l (wt K kz) u s) Zb ∧
      ∀ t, t ≤ N' → Le K O.toCone (TriSum.Zf K l (wt K kz) u (s + t)) Zb' := by
  obtain ⟨s, hs1, hsT, hZs, hAs⟩ :=
    TriRestart.restart_point K O inv mul_inv h10 l kz hd h1 ι u M hM1 hM h ν hh hν hs T Zb hZb hc0 hbud
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hA : O.nn (TriSum.Af K l (wt K kz) u s) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u s r))) l
  have hX : O.nn (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u s))) :=
    O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (O.nn_sq _) hA)
  have hm : O.nn (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
  have e1 : Le K O.toCone
      (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν (TriSum.Zf K l (wt K kz) u s)))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb) :=
    le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ hm hν) hZs)
  have e2 := le_trans' K O.toCone _ _ _ (le_cast_mul K O _ hX T) hAs
  have b2 : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) 0)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) (fun t => u (s + t)) 0))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K N') (K.mul Zb' (K.mul Zb' Zb')))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb') :=
    le_trans' K O.toCone _ _ _
      (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ e1 e2) (le_refl' K O.toCone _)) hrung
  refine ⟨s, hs1, hsT, hZs, fun t ht => ?_⟩
  exact TriLocal.tri_local K O inv mul_inv h10 l kz hd h1 ι (fun t => u (s + t)) M hM1 hM h ν hh hν
    (fun t r => hs (s + t) r) N' Zb' hZb' hc0 b2 t ht

end Gen

end TriLadder

#print axioms TriLadder.le_cast_mul
#print axioms TriLadder.rung
