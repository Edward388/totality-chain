/-
  ns/CNPalin.lean — T37 goal s6g (CN small data, piece 6): integrated palinstrophy for the projected Crank–Nicolson
  Fourier–Galerkin scheme of 3D Navier–Stokes on integer modes, truncation-uniform. With a margin in the smallness
  (2·135ι²·Z(s) ≤ ν², s = a' + a) one step gives 4νZ(a') + hν²A(s) ≤ 4νZ(a), A(s) = Σ w²|s|², and along a run
      4ν Z(a_T) + hν² Σ_{t<T} A(a_t + a_{t+1}) ≤ 4ν Z(a_0).
    palin_alg      the one-step algebra (CNYoung + force bound + margin)
    palin_step     one CN step
    palin_global   the telescoped bound
    palin_sum      hν² Σ A ≤ 4ν Z(a_0)

  Lean 4 core plus ns/CNSmall. Proofs by hand.
-/
import ns.CNSmall

namespace CNPalin
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin LerayProj PlanarCN CNYoung CNSmall

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem le_congr {x y x' y' : R} (hx : x = x') (hy : y = y') (h : Le K O.toCone x y) : Le K O.toCone x' y' := by
  rw [← hx, ← hy]
  exact h

theorem palin_alg (ν h c Z1 Z0 A FF Zs : R) (hh : O.nn h) (hA : O.nn A)
    (y : Le K O.toCone (K.add (K.mul (K.add ν ν) Z1) (K.mul (K.mul h (K.mul ν ν)) A))
      (K.add (K.mul (K.add ν ν) Z0) (K.mul h FF)))
    (fs : Le K O.toCone FF (K.mul (K.mul c Zs) A))
    (sm : Le K O.toCone (K.add (K.mul c Zs) (K.mul c Zs)) (K.mul ν ν)) :
    Le K O.toCone (K.add (K.mul (K.add (K.add ν ν) (K.add ν ν)) Z1) (K.mul (K.mul h (K.mul ν ν)) A))
      (K.mul (K.add (K.add ν ν) (K.add ν ν)) Z0) :=
  match y, fs, sm with
  | ⟨d1, hd1, e1⟩, ⟨d2, hd2, e2⟩, ⟨d3, hd3, e3⟩ =>
    ⟨K.add (K.add d1 d1) (K.add (K.mul h (K.add d2 d2)) (K.mul (K.mul h A) d3)),
      O.nn_add _ _ (O.nn_add _ _ hd1 hd1) (O.nn_add _ _ (O.nn_mul _ _ hh (O.nn_add _ _ hd2 hd2))
        (O.nn_mul _ _ (O.nn_mul _ _ hh hA) hd3)), by
      have FFeq : FF = K.add (K.mul (K.mul c Zs) A) (K.neg d2) := by
        rw [← e2]
        lib_ring
      have eZ : K.mul (K.add (K.add ν ν) (K.add ν ν)) Z0
          = K.add (K.add (K.add (K.mul (K.add ν ν) Z0) (K.mul h FF)) (K.add (K.mul (K.add ν ν) Z0) (K.mul h FF)))
            (K.neg (K.add (K.mul h FF) (K.mul h FF))) := by lib_ring
      rw [eZ, ← e1, FFeq, ← e3]
      lib_ring⟩

def Av (l : List I) (kz : I → TriadSparse.Mode) (b : I → V3 R) : R :=
  lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r) (dot3 K (b r) (b r)))) l

include mul_inv h10 in
theorem palin_step (l : List I) (kz : I → TriadSparse.Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (κ : I → R) (a a' : I → V3 R)
    (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one) (hκn : ∀ r, O.nn (κ r))
    (st : ∀ r, StepV K h ν (wt K kz r) (a' r) (a r) (proj K (κ r) (kv K kz r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a' p) (a p)) (fun p => add3 K (a' p) (a p)) r)))
    (sm : Le K O.toCone (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zv K l kz (fun p => add3 K (a' p) (a p))))
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zv K l kz (fun p => add3 K (a' p) (a p))))) (K.mul ν ν)) :
    Le K O.toCone (K.add (K.mul (K.add (K.add ν ν) (K.add ν ν)) (Zv K l kz a'))
        (K.mul (K.mul h (K.mul ν ν)) (Av K l kz (fun p => add3 K (a' p) (a p)))))
      (K.mul (K.add (K.add ν ν) (K.add ν ν)) (Zv K l kz a)) :=
  palin_alg K O ν h (K.mul (castN K 135) (K.mul ι ι)) _ _ _ _ _ hh
    (lnn K O.toCone _ (fun _ => O.nn_mul _ _ (d3nn K O.toCone _) (O.nn_mul _ _ (d3nn K O.toCone _)
      (d3nn K O.toCone _))) l)
    (cn_young K O.toCone (wt K kz) h ν hh a a' _ st l)
    (force_sq K O inv mul_inv h10 l kz hd h1 M hM ι κ (fun p => add3 K (a' p) (a p)) hκ hκn) sm

include mul_inv h10 in
/-- **Integrated palinstrophy for the 3D CN scheme** under midpoint smallness with margin. -/
theorem palin_global (l : List I) (kz : I → TriadSparse.Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (κ : I → R) (a : Nat → I → V3 R)
    (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one) (hκn : ∀ r, O.nn (κ r))
    (st : ∀ t r, StepV K h ν (wt K kz r) (a (t + 1) r) (a t r) (proj K (κ r) (kv K kz r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a (t + 1) p) (a t p))
        (fun p => add3 K (a (t + 1) p) (a t p)) r)))
    (sm : ∀ t, Le K O.toCone (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zv K l kz (fun p => add3 K (a (t + 1) p) (a t p))))
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zv K l kz (fun p => add3 K (a (t + 1) p) (a t p))))) (K.mul ν ν)) :
    ∀ T, Le K O.toCone (K.add (K.mul (K.add (K.add ν ν) (K.add ν ν)) (Zv K l kz (a T)))
        (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => Av K l kz (fun p => add3 K (a (t + 1) p) (a t p))) T)))
      (K.mul (K.add (K.add ν ν) (K.add ν ν)) (Zv K l kz (a 0)))
  | 0 => by
    refine le_congr K O ?_ rfl (le_refl' K O.toCone (K.mul (K.add (K.add ν ν) (K.add ν ν)) (Zv K l kz (a 0))))
    show _ = K.add (K.mul (K.add (K.add ν ν) (K.add ν ν)) (Zv K l kz (a 0))) (K.mul (K.mul h (K.mul ν ν)) K.zero)
    generalize Zv K l kz (a 0) = Z
    lib_ring
  | T + 1 => by
    have ih := palin_global l kz hd h1 M hM ι h ν hh κ a hκ hκn st sm T
    have s1 := palin_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh κ (a T) (a (T + 1)) hκ hκn (st T) (sm T)
    have c := le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ s1 (le_refl' K O.toCone
      (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => Av K l kz (fun p => add3 K (a (t + 1) p) (a t p))) T)))) ih
    refine le_congr K O ?_ rfl c
    show _ = K.add _ (K.mul (K.mul h (K.mul ν ν)) (K.add (sumN K (fun t => Av K l kz (fun p => add3 K (a (t + 1) p) (a t p))) T)
      (Av K l kz (fun p => add3 K (a (T + 1) p) (a T p)))))
    generalize sumN K (fun t => Av K l kz (fun p => add3 K (a (t + 1) p) (a t p))) T = S
    generalize Av K l kz (fun p => add3 K (a (T + 1) p) (a T p)) = A
    generalize Zv K l kz (a (T + 1)) = Z
    lib_ring

include mul_inv h10 in
theorem palin_sum (l : List I) (kz : I → TriadSparse.Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (κ : I → R) (a : Nat → I → V3 R)
    (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one) (hκn : ∀ r, O.nn (κ r))
    (st : ∀ t r, StepV K h ν (wt K kz r) (a (t + 1) r) (a t r) (proj K (κ r) (kv K kz r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a (t + 1) p) (a t p))
        (fun p => add3 K (a (t + 1) p) (a t p)) r)))
    (sm : ∀ t, Le K O.toCone (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zv K l kz (fun p => add3 K (a (t + 1) p) (a t p))))
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zv K l kz (fun p => add3 K (a (t + 1) p) (a t p))))) (K.mul ν ν)) (T : Nat) :
    Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => Av K l kz (fun p => add3 K (a (t + 1) p) (a t p))) T))
      (K.mul (K.add (K.add ν ν) (K.add ν ν)) (Zv K l kz (a 0))) :=
  le_trans' K O.toCone _ _ _
    ⟨K.mul (K.add (K.add ν ν) (K.add ν ν)) (Zv K l kz (a T)),
      O.nn_mul _ _ (O.nn_add _ _ (O.nn_add _ _ hν hν) (O.nn_add _ _ hν hν))
        (lnn K O.toCone _ (fun r => O.nn_mul _ _ (d3nn K O.toCone _) (d3nn K O.toCone _)) l), by
      generalize K.mul (K.add (K.add ν ν) (K.add ν ν)) (Zv K l kz (a T)) = X
      generalize K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => Av K l kz (fun p => add3 K (a (t + 1) p) (a t p))) T) = Y
      lib_ring⟩
    (palin_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh κ a hκ hκn st sm T)

end Ord
end CNPalin

#print axioms CNPalin.le_congr
#print axioms CNPalin.palin_alg
#print axioms CNPalin.palin_step
#print axioms CNPalin.palin_global
#print axioms CNPalin.palin_sum
