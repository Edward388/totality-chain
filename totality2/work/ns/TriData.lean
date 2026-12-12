/-
  ns/TriData.lean — T37 (goal G859c2-s3x): the global bound of ns/TriModerate from the data alone in an Archimedean
  ordered field — the time T is chosen by TriArch.floor_ex. If Z_0 ≤ Y, 9·Cf·(E_0 + β·Z_0)·Y ≤ ν⁴, κν ≤ 1 and
  E_0 + β·Z_0 ≤ hν·n·Y for some n, then Z_t ≤ 3Y for every t, uniform in the truncation (Y = Z_0: the classical
  smallness E·Z ≲ ν⁴ for the projected Galerkin scheme).
    data_global
  Lean 4 core plus ns/TriModerate, ns/TriArch.
-/
import ns.TriModerate
import ns.TriArch

namespace TriData
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Global bound from the data in an Archimedean field: Z_t ≤ 3Y for every t.** -/
theorem data_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν κ : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hcfl : Le K O.toCone (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1)))))
      κ) (hκ : O.nn κ)
    (Es Y : R) (hEs : O.nn Es) (hYn : O.nn Y) (hν0 : ν ≠ K.zero)
    (hκν : Le K O.toCone (K.mul κ ν) K.one)
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (u t r)) l = K.zero)
    (hcflE : Le K O.toCone (CFLGlobal.beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) Es)
    (hhν0 : K.mul h ν ≠ K.zero)
    (harch : ∃ n, Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l)))
      (K.mul (K.mul (K.mul h ν) (castN K n)) Y))
    (hY : Le K O.toCone (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (TriClose.Cf K ι)) (K.mul (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) Y))
      (K.mul (K.mul ν ν) (K.mul ν ν)))
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hZ0 : Le K O.toCone (TriSum.Zf K l (wt K kz) u 0) Y) :
    ∀ t, Le K O.toCone (TriSum.Zf K l (wt K kz) u t) (K.mul (K.add (K.add K.one K.one) K.one) Y) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hb : O.nn (CFLGlobal.beta K M ι h ν Es) := by
    have three : O.nn (K.add (K.add K.one K.one) K.one) :=
      O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have nc := CFLStep.cM_nn K O M
    exact O.nn_mul _ _ (O.nn_sq h) (O.nn_add _ _ (O.nn_mul _ _ three (O.nn_mul _ _ (O.nn_sq ι)
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_mul _ _ (O.nn_sq _) hEs))))
      (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nc)))
  have hB0 : O.nn (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) :=
    O.nn_add _ _ (lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l)
      (O.nn_mul _ _ hb (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l))
  have nhνY : O.nn (K.mul (K.mul h ν) Y) := O.nn_mul _ _ (O.nn_mul _ _ hh hν) hYn
  have hmono : ∀ n, Le K O.toCone (K.mul (K.mul (K.mul h ν) (castN K n)) Y)
      (K.mul (K.mul (K.mul h ν) (castN K (n + 1))) Y) := fun n =>
    ⟨K.mul (K.mul h ν) Y, nhνY, by
      show K.add (K.mul (K.mul (K.mul h ν) (castN K n)) Y) (K.mul (K.mul h ν) Y) =
        K.mul (K.mul (K.mul h ν) (K.add K.one (castN K n))) Y
      lib_ring⟩
  have hg0 : Le K O.toCone (K.mul (K.mul (K.mul h ν) (castN K 0)) Y) (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) :=
    ⟨(K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))), hB0, by
      show K.add (K.mul (K.mul (K.mul h ν) K.zero) Y) (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) = (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l)))
      lib_ring⟩
  obtain ⟨n, hn⟩ := harch
  obtain ⟨T, hq, hBY⟩ := TriArch.floor_ex K O (fun n => K.mul (K.mul (K.mul h ν) (castN K n)) Y) _ hmono hg0 n hn
  have hcT0 : K.mul (K.mul h ν) (castN K (T + 1)) ≠ K.zero := fun e =>
    match O.noZD _ _ e with
    | Or.inl e1 => hhν0 e1
    | Or.inr e2 => TriArch.cast_succ_ne K O h10 T e2
  exact TriModerate.moderate_global K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν κ hh hν hs hP hcfl hκ Es Y hEs hYn hν0 hκν hneut hcflE h0
    T hcT0 hBY hq hY hc0 hZ0

end Gen

end TriData

#print axioms TriData.data_global
