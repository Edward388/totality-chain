/-
  ns/EventReg.lean — T37 cycle 1319 (goal G790 — done): discrete eventual regularity for arbitrary data, over an
  ordered field. Implicit Fourier–Galerkin scheme with Leray-projected, energy-neutral force, truncation
  |k|_∞ ≤ M + 1, CFL condition β ≤ hν and E_0 + β·Z_0 ≤ E* (the cfl_global hypotheses), h, ν ≠ 0, c = 135ι²,
  W = E_0 + hν·Z_0. If the time T = (n + 1)hν satisfies
      c·(ν + hν²·c_M)·W ≤ ν³·T,
  then there is t ≤ n such that, with Q = νZ + hν²A,
    event_reg    c·Q_{t+1} ≤ ν³   and   Q_{t+1+s} ≤ Q_{t+1} for every s ≥ 0.
  So after the good time the enstrophy stays below ν²/c forever. When hν·c_M ≤ 1 (a CFL-type step bound) the
  waiting time T ≥ 2c·W/ν³ and the final bound ν²/c do not depend on the truncation — Leray's eventual regularity
  for the discrete scheme.

  Lean 4 core plus ns/EventSmall, ns/EnstProj (enst_global_gen), ns/CFLStep (A_le_Z), ns/EnstGlobal (le_of_mul_le).
-/
import ns.EventSmall
import ns.EnstProj

namespace EventReg
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include O h10 in
theorem cast_succ_ne (n : Nat) : castN K (n + 1) ≠ K.zero := by
  intro e
  have e' : K.add K.one (castN K n) = K.zero := e
  exact h10 (nn_sum_zero K O _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_cast K O.toCone n) e')

include mul_inv h10 in
theorem event_reg (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hh0 : h ≠ K.zero) (hν0 : ν ≠ K.zero) (hEs : O.nn Es)
    (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n : Nat)
    (htime : Le K O.toCone
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (K.add ν (K.mul (K.mul h (K.mul ν ν)) (cM K M)))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν (K.mul ν ν)) (K.mul (castN K (n + 1)) (K.mul h ν)))) :
    ∃ t, t < n + 1 ∧
      Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))) (K.mul ν (K.mul ν ν)) ∧
      ∀ s, Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1 + s)) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1)) := by
  have ⟨t, ht, hz⟩ := event_small K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 n
  have hc : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  have nm : O.nn (K.mul (castN K (n + 1)) (K.mul h ν)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_mul _ _ hh hν)
  have nf : O.nn (K.add ν (K.mul (K.mul h (K.mul ν ν)) (cM K M))) :=
    O.nn_add _ _ hν (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (cM_nn K O M))
  have m0 : K.mul (castN K (n + 1)) (K.mul h ν) ≠ K.zero := by
    intro e
    cases O.noZD _ _ e with
    | inl e1 => exact cast_succ_ne K O h10 n e1
    | inr e2 =>
      cases O.noZD _ _ e2 with
      | inl e3 => exact hh0 e3
      | inr e4 => exact hν0 e4
  -- Q_{t+1} ≤ (ν + hν²c_M)·Z_{t+1}
  have hA := A_le_Z K O l kz M hM (a (t + 1))
  have hQ : Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))
      (K.mul (K.add ν (K.mul (K.mul h (K.mul ν ν)) (cM K M))) (Zs K l kz a (t + 1))) := by
    have s := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Zs K l kz a (t + 1))))
      (le_mul_nn K O.toCone (K.mul h (K.mul ν ν)) _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA)
    refine le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.mul ν (Zs K l kz a (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (K.mul (cM K M) (Zs K l kz a (t + 1))))) K.zero = _
    lib_ring
  -- (n+1)hν·(c·Q_{t+1}) ≤ (n+1)hν·ν³
  have k1 := le_mul_nn K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K (n + 1)) (K.mul h ν))) _ _
    (O.nn_mul _ _ hc nm) hQ
  have k2 := le_mul_nn K O.toCone (K.mul (castN K 135) (K.mul ι ι)) _ _ hc
    (le_mul_nn K O.toCone (K.add ν (K.mul (K.mul h (K.mul ν ν)) (cM K M))) _ _ nf hz)
  have key : Le K O.toCone (K.mul (K.mul (castN K (n + 1)) (K.mul h ν)) (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))))
      (K.mul (K.mul (castN K (n + 1)) (K.mul h ν)) (K.mul ν (K.mul ν ν))) := by
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
      (le_trans' K O.toCone _ _ _ k1 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
        (le_trans' K O.toCone _ _ _ k2 (le_trans' K O.toCone _ _ _ htime ⟨K.zero, O.nn_zero, ?_⟩))))
    · lib_ring
    · show K.add (K.mul (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K (n + 1)) (K.mul h ν)))
          (K.mul (K.add ν (K.mul (K.mul h (K.mul ν ν)) (cM K M))) (Zs K l kz a (t + 1)))) K.zero
        = K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (K.add ν (K.mul (K.mul h (K.mul ν ν)) (cM K M)))
          (K.mul (castN K (n + 1)) (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l))))
      show _ = K.mul _ (K.mul _ (K.mul _ (K.mul _ (Zs K l kz a (t + 1)))))
      lib_ring
    · lib_ring
  have small := le_of_mul_le K O _ _ _ nm m0 key
  refine ⟨t, ht, small, fun s => ?_⟩
  exact EnstProj.enst_global_gen K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0
    (fun s => a (t + 1 + s)) (fun s => N (t + 1 + s)) (fun s => hP (t + 1 + s)) (fun s r => hs (t + 1 + s) r) small s

end Gen

end EventReg

#print axioms EventReg.cast_succ_ne
#print axioms EventReg.event_reg
