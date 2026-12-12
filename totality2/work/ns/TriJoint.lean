/-
  ns/TriJoint.lean — T37 (goal G859c2-s3p, piece b): the CFL restart (ns/TriCFL) and the Leray restart (ns/TriLeray)
  for a general force N_t with Σ|N_t|² ≤ Σ|Nl(u_t, u_t)|² (ns/TriProj), and the enstrophy sum of the CFL energy bound
  ns/CFLGlobal for the same run, so one Leray-projected Galerkin run satisfies both, uniform in the truncation, over an
  ordered field.
    cfl_atP, leray_restartP, zsum_of_global
  Lean 4 core plus ns/TriProj, ns/TriLeray, ns/CFLGlobal.
-/
import ns.TriProj
import ns.TriLeray
import ns.CFLGlobal

namespace TriJoint
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Under h·3(M+1)² ≤ κ: c·Z_s + (κ+κ)ν⁴Z_s + K₃N·Zb³ ≤ c·Zb ⇒ Z_{s+t} ≤ Zb for t ≤ Nw.** -/
theorem cfl_atP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν κ : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hcfl : Le K O.toCone (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1)))))
      κ)
    (s Nw : Nat) (Zb : R) (hZb : O.nn Zb)
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hbud : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u s)))
          (K.mul (K.add κ κ) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Zf K l (wt K kz) u s))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K Nw) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb))
    (t : Nat) (ht : t ≤ Nw) : Le K O.toCone (TriSum.Zf K l (wt K kz) u (s + t)) Zb := by
  have at0 := TriCFL.a_term K O l kz M hM (u s) h ν κ hh hcfl
  have b : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) 0)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) (fun t => u (s + t)) 0))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K Nw) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb) :=
    le_trans' K O.toCone _ _ _
      (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) at0) (le_refl' K O.toCone _)) hbud
  exact TriProj.tri_localP K O inv mul_inv h10 l kz hd h1 ι (fun t => u (s + t)) (fun t => N (s + t)) M hM1 hM h ν hh hν
    (fun t r => hs (s + t) r) (fun t => hP (s + t)) Nw Zb hZb hc0 b t ht

include mul_inv h10 in
/-- **Restart at a Leray good time: Z_{s+t} ≤ Zb for t ≤ Nw, some s ∈ [m+1, m+T+1].** -/
theorem leray_restartP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    (m T Nw : Nat) (Zb : R) (hZb : O.nn Zb)
    (hcT0 : K.mul c (castN K (T + 1)) ≠ K.zero)
    (hBY : Le K O.toCone B (K.mul (K.mul c (castN K (T + 1))) Y))
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hbud : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν Y))
          (K.mul (K.add κ κ) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) Y)))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K Nw) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb)) :
    ∃ s, m + 1 ≤ s ∧ s ≤ m + T + 1 ∧ ∀ t, t ≤ Nw → Le K O.toCone (TriSum.Zf K l (wt K kz) u (s + t)) Zb := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ s, O.nn (TriSum.Zf K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u s r))) l
  obtain ⟨s, hs1, hs2, hgood⟩ := TriLeray.good_time K O (TriSum.Zf K l (wt K kz) u) c B hZ hc hsum m T
  -- Z_s ≤ Y by cancelling c(T+1)
  have hcT : O.nn (K.mul c (castN K (T + 1))) := O.nn_mul _ _ hc (NS3DScheme.castN_nn K O _)
  have hZY : Le K O.toCone (TriSum.Zf K l (wt K kz) u s) Y :=
    EnstGlobal.le_of_mul_le K O _ _ _ hcT hcT0
      (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) (le_trans' K O.toCone _ _ _ hgood hBY))
  have hm : O.nn (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
  have b : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u s)))
          (K.mul (K.add κ κ) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Zf K l (wt K kz) u s))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K Nw) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb) :=
    le_trans' K O.toCone _ _ _
      (le_add' K O.toCone _ _ _ _
        (le_add' K O.toCone _ _ _ _
          (le_mul_nn K O.toCone _ _ _ hm (le_mul_nn K O.toCone ν _ _ hν hZY))
          (le_mul_nn K O.toCone _ _ _ (O.nn_add _ _ hκ hκ) (le_mul_nn K O.toCone _ _ _ (O.nn_sq _) hZY)))
        (le_refl' K O.toCone _)) hbud
  exact ⟨s, hs1, hs2, fun t ht =>
    cfl_atP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν κ hh hν hs hP hcfl s Nw Zb hZb hc0 b t ht⟩

include mul_inv h10 in
/-- **The CFLGlobal bound gives the enstrophy sum: hν·Σ_{t<n} Z_{t+1} ≤ E_0 + β·Z_0.** -/
theorem zsum_of_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (CFLGlobal.beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es)
    (n : Nat) :
    Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun t => TriSum.Zf K l (wt K kz) a (t + 1)) n))
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) := by
  have g : Le K O.toCone (K.add (K.add (lsum K (fun r => dot3 K (a n r) (a n r)) l)
        (K.mul (K.mul h ν) (sumN K (fun t => TriSum.Zf K l (wt K kz) a (t + 1)) n)))
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a n r) (a n r))) l)))
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) :=
    CFLGlobal.cfl_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 n
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hb : O.nn (CFLGlobal.beta K M ι h ν Es) := by
    have three : O.nn (K.add (K.add K.one K.one) K.one) :=
      O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have nc := CFLStep.cM_nn K O M
    exact O.nn_mul _ _ (O.nn_sq h) (O.nn_add _ _ (O.nn_mul _ _ three (O.nn_mul _ _ (O.nn_sq ι)
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_mul _ _ (O.nn_sq _) hEs))))
      (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nc)))
  exact le_trans' K O.toCone _ _ _
    ⟨K.add (lsum K (fun r => dot3 K (a n r) (a n r)) l)
      (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a n r) (a n r))) l)),
     O.nn_add _ _ (lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l)
       (O.nn_mul _ _ hb (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l)),
     by lib_ring⟩ g

end Gen

end TriJoint

#print axioms TriJoint.cfl_atP
#print axioms TriJoint.leray_restartP
#print axioms TriJoint.zsum_of_global
