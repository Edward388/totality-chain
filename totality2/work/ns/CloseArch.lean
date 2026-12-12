/-
  ns/CloseArch.lean — T37 goal G795-C3L-3d-5 (assembly): over an Archimedean ordered field the cutoffs R′, t₁, R_b
  of ns/CloseWindowA are chosen (EpsChoose.eps_choose), so for any family of truncated runs b_{R_b} started at the
  datum of the full run a, and any Y > 0, there is a cutoff R_b with Q_n(a − b_{R_b}) ≤ 4Y. The constants κ₁, κ₃,
  the Gronwall product and the levels are shown nonnegative here; what remains are hypotheses on the datum, the
  constants R_c, t₀ (see ns/C2Choose) and the window length n.
    kap1_nn, kap3_nn, gprod_nn, close_arch
  Lean 4 core plus ns/CloseWindowA, ns/EpsChoose.
-/
import ns.CloseWindowA
import ns.EpsChoose

namespace CloseArch
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  RootYoung AgmonAbsorb AgmonCollapse EnstStep EnstStepV H2LocalUniform TruncError
  EnstGlobal ForceBilin EnstDiff ForceDiff EnstGronwall EnstLipschitz TruncDefect WeightSplit TruncCloseErr ErrEps
  EnstLocal EnstLocalGalerkin WindowClose AlphaBar CloseAssemble CloseFour H2Filter LocalFilter

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem kap1_nn (ι : R) (Rb R' t1 : Nat) : O.nn (kap1 K inv ι Rb R' t1) := by
  have n1 : O.nn K.one := RatModel.nn_one' K O.toCone
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ n1 n1
  have nc : O.nn (K.mul (K.add K.one K.one) (K.mul ι ι)) := O.nn_mul _ _ n2 (O.nn_sq ι)
  have nq : O.nn (castN K (cube R')) := RatModel.nn_cast K O.toCone _
  have nf : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have nw : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nv : O.nn (iv K inv (Rb + 1)) := iv_nn K O inv mul_inv h10 Rb
  have ns : O.nn (iv K inv (t1 + 1)) := iv_nn K O inv mul_inv h10 t1
  exact O.nn_mul _ _ n2 (O.nn_add _ _
    (O.nn_mul _ _ nc (O.nn_mul _ _ (O.nn_add _ _ (O.nn_mul _ _ nq n1) (O.nn_mul _ _ nf nw)) (O.nn_mul _ _ nv nv)))
    (O.nn_mul _ _ nc (O.nn_add _ _ (O.nn_mul _ _ nq (O.nn_mul _ _ ns ns)) (O.nn_mul _ _ nf nw))))

theorem kap3_nn (ι : R) : O.nn (kap3 K ι) :=
  O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (O.nn_sq ι))
    (RatModel.nn_cast K O.toCone 135)

theorem gprod_nn (x : R) (hx : O.nn x) (n : Nat) : O.nn (GoodGron.gprod K (fun _ => K.add K.one x) n) :=
  TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone)
    (GoodGron.one_le_gprod K O (fun _ => K.add K.one x) (fun _ => ⟨x, hx, rfl⟩) n)

include mul_inv h10 in
/-- **For every precision Y there is a cutoff R_b with Q_n(a − b_{R_b}) ≤ 4Y.** -/
theorem close_arch (arch : ∀ x : R, ∃ n : Nat, Le K O.toCone x (castN K n))
    (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M0 Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M0 + 1)
    (hM2 : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2) (Rc t0 : Nat) (hRM : Rc ≤ M0)
    (ι h ν νi : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hνi : O.nn νi) (hm : K.mul νi ν = K.one)
    (a : Nat → I → V3 R) (b : Nat → Nat → I → V3 R) (n : Nat)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ Rb t r, Step K h ν (wt K kz r) (b Rb (t + 1) r) (b Rb t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b Rb t) (b Rb t) r))
    (h0 : ∀ Rb p, b Rb 0 p = a 0 p)
    (Zb : R) (hZb : O.nn Zb)
    (hβ4 : Le K O.toCone (K.mul (EnstLipschitz.two K) (K.mul (EnstLipschitz.two K) (K.mul (cc K ι (EnstLocalGalerkin.C2 K inv Rc t0)) Zb)))
      (K.mul ν ν))
    (choice : Le K O.toCone (K.mul (cc K ι (EnstLocalGalerkin.C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (hZ0 : K.mul ν Zb = K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (hn : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (e D1 D2 D3 : R) (he : O.nn e) (hD1 : O.nn D1) (hD2 : O.nn D2) (hD3 : O.nn D3)
    (H1 : Le K O.toCone (K.mul (c3 K (castN K 16)) (q5 K Zb)) (K.mul (c3 K (castN K 9)) (K.mul (four K) (K.mul (c3 K e) D1))))
    (H2 : Le K O.toCone (K.mul (castN K 16) (q5 K Zb)) (K.mul (castN K 9) (K.mul (four K) (K.mul (c3 K e) D2))))
    (H3 : Le K O.toCone (c3 K Zb) (K.mul (four K) (K.mul e D3)))
    (hε : Le K O.toCone (cE K ι e) (K.mul ν ν))
    (hcE : O.nn (cE K ι e)) (hdD : O.nn (dD K ι Zb D1 D2 D3))
    (hL : O.nn (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n))
    (hgα : O.nn (K.mul νi (K.mul h (alphaBar K inv ι Rc Zb (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n)))))
    (Y iY : R) (hY : O.nn Y) (hYi : K.mul Y iY = K.one) :
    ∃ Rb : Nat, Le K O.toCone (Q K ν h (Zs K l kz (dS K a (b Rb))) (As K l kz (dS K a (b Rb))) n)
      (K.add (K.add Y (K.add Y Y)) Y) := by
  generalize hLd : abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n = L at hL hgα
  have n2 : O.nn (EnstLipschitz.two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have ngp := gprod_nn K O _ hgα n
  have nX : O.nn (K.mul (GoodGron.gprod K (fun _ => K.add K.one (K.mul νi (K.mul h (alphaBar K inv ι Rc Zb L)))) n)
      (K.mul (EnstLipschitz.two K) (K.mul Zb (K.mul (castN K n) (K.mul h L))))) :=
    O.nn_mul _ _ ngp (O.nn_mul _ _ n2 (O.nn_mul _ _ hZb (O.nn_mul _ _ (RatModel.nn_cast K O.toCone n) (O.nn_mul _ _ hh hL))))
  have nW : O.nn (K.mul (GoodGron.gprod K (fun _ => K.add K.one (K.mul νi (K.mul h (alphaBar K inv ι Rc Zb L)))) n)
      (K.mul (EnstLipschitz.two K) (K.mul (kap3 K ι) (K.mul L (K.mul (castN K n) (K.mul h L)))))) :=
    O.nn_mul _ _ ngp (O.nn_mul _ _ n2 (O.nn_mul _ _ (kap3_nn K O ι)
      (O.nn_mul _ _ hL (O.nn_mul _ _ (RatModel.nn_cast K O.toCone n) (O.nn_mul _ _ hh hL)))))
  obtain ⟨R', t1, Rb, hX3, hW1⟩ := EpsChoose.eps_choose K O inv mul_inv h10 arch ι _ _ Y iY nX nW hY hYi
  refine ⟨Rb, ?_⟩
  -- equal data: the window hypotheses for b_{R_b}
  have hZ00 : Zs K l kz (b Rb) 0 = Zs K l kz a 0 := by
    show lsum K (fun r => K.mul (wt K kz r) (dot3 K (b Rb 0 r) (b Rb 0 r))) l
      = lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l
    exact lsum_ext K _ _ (fun r => by rw [h0 Rb r]) l
  have hA00 : As K l kz (b Rb) 0 = As K l kz a 0 := by
    show lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (b Rb 0 r) (b Rb 0 r))) l
      = lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (a 0 r) (a 0 r))) l
    exact lsum_ext K _ _ (fun r => by rw [h0 Rb r]) l
  have hQ : Q K ν h (Zs K l kz (b Rb)) (As K l kz (b Rb)) 0 = Q K ν h (Zs K l kz a) (As K l kz a) 0 := by
    show K.add (K.mul ν (Zs K l kz (b Rb) 0)) (K.mul (K.mul h (K.mul ν ν)) (As K l kz (b Rb) 0))
      = K.add (K.mul ν (Zs K l kz a 0)) (K.mul (K.mul h (K.mul ν ν)) (As K l kz a 0))
    rw [hZ00, hA00]
  have hZ0b : K.mul ν Zb = K.add (Q K ν h (Zs K l kz (b Rb)) (As K l kz (b Rb)) 0)
      (Q K ν h (Zs K l kz (b Rb)) (As K l kz (b Rb)) 0) := by
    rw [hQ]; exact hZ0
  have hnb : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz (b Rb)) (As K l kz (b Rb)) 0) := by
    rw [hQ]; exact hn
  -- the mode bound M = M0 + R′
  have hMR : ∀ p, p ∈ l → nrm (kz p) ≤ M0 + R' + 1 := fun p hp =>
    Nat.le_trans (hM p hp) (Nat.succ_le_succ (Nat.le_add_right M0 R'))
  have hRM' : Rc ≤ M0 + R' := Nat.le_trans hRM (Nat.le_add_right M0 R')
  have hR' : R' ≤ M0 + R' := Nat.le_add_left R' M0
  -- the closeness constant
  have hc : O.nn (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb)
      (K.mul (kap3 K ι) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
        (abLevel K l kz (b Rb) ν νi h ι e Zb D1 D2 D3 n)))) := by
    rw [abLevel_same K l kz a (b Rb) (h0 Rb) ν νi h ι e Zb D1 D2 D3 n, hLd]
    exact O.nn_add _ _ (O.nn_mul _ _ (kap1_nn K O inv mul_inv h10 ι Rb R' t1) hZb)
      (O.nn_mul _ _ (kap3_nn K O ι) (O.nn_mul _ _
        (O.nn_mul _ _ (iv_nn K O inv mul_inv h10 Rb) (iv_nn K O inv mul_inv h10 Rb)) hL))
  rw [← hLd] at hgα hX3 hW1
  exact CloseWindowA.close_window K O inv mul_inv h10 l kz hd h1 (M0 + R') Mm hMR hM2 Rc t0 hRM' Rb R' t1 hR'
    ι h ν νi hh hν hν0 hνi hm a (b Rb) n ha (hb Rb) Zb hZb hβ4 choice hZ0b hnb e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3
    hε hcE hdD (kap1_nn K O inv mul_inv h10 ι Rb R' t1) (kap3_nn K O ι) hc (h0 Rb) hgα Y hX3 hW1

end Gen
end CloseArch

#print axioms CloseArch.kap1_nn
#print axioms CloseArch.kap3_nn
#print axioms CloseArch.gprod_nn
#print axioms CloseArch.close_arch
