/-
  ns/ZBridge.lean — T37 map step 2½D-H1 (piece -4g): the planar quantities in the rate G_t of ns/ZH1Bound
  (integer modes kz with zero vertical part, weight wt = |kv|²) are the quantities of the planar budget
  ns/PlanarBudget (wave vectors k2 = (kz₁, kz₂), weight n2 = |k2|²) for the horizontal run hz a_t:
    k2v       the planar wave vector of an integer mode
    emb_kv    emb (k2v p) = kv p when the vertical part vanishes
    wt_n2     wt p = n2 (k2v p)
    hz_add    hz (a' + a) = hz a' + hz a, pointwise
    lsum_congr  pointwise equal summands
    ah_eq     the A-term of G_t is Adiss of the horizontal run (hz a_t)
    zh_eq     the Z-term of G_t is Zs (k2v) (hz s)
    st_planar a step of the run (integer-mode form) gives a step of its horizontal part (planar form)
    par_v, zs_par  parallelogram: Z(b' + b) ≤ 2Z(b') + 2Z(b)
    nl_congr_k  the force reads the wave vectors pointwise (used with emb_kv to pass between the two forms)
  Lean 4 core plus ns/PlanarBudget, ns/ZH1Bound, ns/Decouple25. Proofs by hand.
-/
import ns.PlanarBudget
import ns.ZH1Bound
import ns.Decouple25

namespace ZBridge
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Embed2D PlanarCN PlanarGlobal PlanarBudget EnstGalerkin
  NormCompare DyadicSmallGlobal DyadicLarge ModeCount CubeCount GalerkinForce

section Gen
variable {R : Type} (K : CRing R) {I : Type}

/-- The planar wave vector of an integer mode. -/
def k2v (kz : I → Mode) (p : I) : V2 R := ⟨castZ K (kz p).1, castZ K (kz p).2.1⟩

theorem emb_kv (kz : I → Mode) (p : I) (hk : (kv K kz p).z = K.zero) : emb K (k2v K kz p) = kv K kz p := by
  show (⟨castZ K (kz p).1, castZ K (kz p).2.1, K.zero⟩ : V3 R) = ⟨castZ K (kz p).1, castZ K (kz p).2.1, castZ K (kz p).2.2⟩
  have e : castZ K (kz p).2.2 = K.zero := hk
  rw [e]

theorem wt_n2 (kz : I → Mode) (p : I) (hk : (kv K kz p).z = K.zero) : wt K kz p = n2 K (k2v K kz p) := by
  show K.add (K.add (K.mul (kv K kz p).x (kv K kz p).x) (K.mul (kv K kz p).y (kv K kz p).y)) (K.mul (kv K kz p).z (kv K kz p).z)
    = K.add (K.mul (castZ K (kz p).1) (castZ K (kz p).1)) (K.mul (castZ K (kz p).2.1) (castZ K (kz p).2.1))
  rw [hk]
  show K.add (K.add (K.mul (castZ K (kz p).1) (castZ K (kz p).1)) (K.mul (castZ K (kz p).2.1) (castZ K (kz p).2.1)))
      (K.mul K.zero K.zero) = _
  generalize castZ K (kz p).1 = X
  generalize castZ K (kz p).2.1 = Y
  lib_ring

theorem hz_add (a a' : I → V3 R) (p : I) :
    NlHoriz.hz K (fun q => add3 K (a' q) (a q)) p = add3 K (NlHoriz.hz K a' p) (NlHoriz.hz K a p) := by
  show (⟨K.add (a' p).x (a p).x, K.add (a' p).y (a p).y, K.zero⟩ : V3 R)
    = ⟨K.add (a' p).x (a p).x, K.add (a' p).y (a p).y, K.add K.zero K.zero⟩
  rw [add_zero']

theorem lsum_congr (f g : I → R) (h : ∀ i, f i = g i) : ∀ l : List I, lsum K f l = lsum K g l
  | [] => rfl
  | i :: l => by
    show K.add (f i) (lsum K f l) = K.add (g i) (lsum K g l)
    rw [h i, lsum_congr f g h l]

/-- **The A-term of the rate G_t is the planar dissipation of the horizontal run.** -/
theorem ah_eq (l : List I) (kz : I → Mode) (hk : ∀ q, (kv K kz q).z = K.zero) (a a' : I → V3 R) :
    lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p))
        (dot3 K (NlHoriz.hz K (fun q => add3 K (a' q) (a q)) p) (NlHoriz.hz K (fun q => add3 K (a' q) (a q)) p))) l
      = Adiss K (k2v K kz) l (NlHoriz.hz K a) (NlHoriz.hz K a') := by
  apply lsum_congr K
  intro p
  show _ = K.mul (n2 K (k2v K kz p)) (K.mul (n2 K (k2v K kz p))
    (dot3 K (add3 K (NlHoriz.hz K a' p) (NlHoriz.hz K a p)) (add3 K (NlHoriz.hz K a' p) (NlHoriz.hz K a p))))
  rw [wt_n2 K kz p (hk p), hz_add K a a' p]
  generalize n2 K (k2v K kz p) = w
  generalize dot3 K (add3 K (NlHoriz.hz K a' p) (NlHoriz.hz K a p)) (add3 K (NlHoriz.hz K a' p) (NlHoriz.hz K a p)) = D
  lib_ring

/-- The Z-term of the rate G_t in the planar weight. -/
theorem zh_eq (l : List I) (kz : I → Mode) (hk : ∀ q, (kv K kz q).z = K.zero) (s : I → V3 R) :
    lsum K (fun p => K.mul (wt K kz p) (dot3 K (NlHoriz.hz K s p) (NlHoriz.hz K s p))) l
      = Zs K (k2v K kz) l (NlHoriz.hz K s) := by
  apply lsum_congr K
  intro p
  show _ = K.mul (n2 K (k2v K kz p)) (dot3 K (NlHoriz.hz K s p) (NlHoriz.hz K s p))
  rw [wt_n2 K kz p (hk p)]

/-- The force only reads the wave-vector function pointwise (no function extensionality). -/
theorem nl_congr_k (l : List I) (δ : I → I → I → R) (ι : R) (k k' u v : I → V3 R) (hk : ∀ q, k q = k' q) (r : I) :
    GalerkinForce.Nl K l δ ι k u v r = GalerkinForce.Nl K l δ ι k' u v r := by
  have hc : ∀ p q, GalerkinForce.coef K δ ι k u p q r = GalerkinForce.coef K δ ι k' u p q r := fun p q => by
    show K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q))) = K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k' q)))
    rw [hk q]
  have e1 : lsum K (fun p => lsum K (fun q => K.mul (GalerkinForce.coef K δ ι k u p q r) (v q).x) l) l
      = lsum K (fun p => lsum K (fun q => K.mul (GalerkinForce.coef K δ ι k' u p q r) (v q).x) l) l :=
    lsum_congr K _ _ (fun p => lsum_congr K _ _ (fun q => by rw [hc p q]) l) l
  have e2 : lsum K (fun p => lsum K (fun q => K.mul (GalerkinForce.coef K δ ι k u p q r) (v q).y) l) l
      = lsum K (fun p => lsum K (fun q => K.mul (GalerkinForce.coef K δ ι k' u p q r) (v q).y) l) l :=
    lsum_congr K _ _ (fun p => lsum_congr K _ _ (fun q => by rw [hc p q]) l) l
  have e3 : lsum K (fun p => lsum K (fun q => K.mul (GalerkinForce.coef K δ ι k u p q r) (v q).z) l) l
      = lsum K (fun p => lsum K (fun q => K.mul (GalerkinForce.coef K δ ι k' u p q r) (v q).z) l) l :=
    lsum_congr K _ _ (fun p => lsum_congr K _ _ (fun q => by rw [hc p q]) l) l
  unfold GalerkinForce.Nl
  rw [e1, e2, e3]

/-- **A step of the 3D run in the integer-mode form is a step of the horizontal run in the planar form.** -/
theorem st_planar (l : List I) (kz : I → Mode) (hk : ∀ q, (kv K kz q).z = K.zero) (δ : I → I → I → R) (ι h ν : R)
    (κ : I → R) (a a' : I → V3 R) (r : I)
    (st : PlanarCN.StepV K h ν (wt K kz r) (a' r) (a r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l δ ι (kv K kz)
        (fun p => add3 K (a' p) (a p)) (fun p => add3 K (a' p) (a p)) r))) :
    PlanarCN.StepV K h ν (n2 K (k2v K kz r)) (Decouple25.hz K (a' r)) (Decouple25.hz K (a r))
      (LerayProj.proj K (κ r) (emb K (k2v K kz r)) (Nl K l δ ι (fun p => emb K (k2v K kz p))
        (PlanarInv.sv K (fun p => Decouple25.hz K (a p)) (fun p => Decouple25.hz K (a' p)))
        (PlanarInv.sv K (fun p => Decouple25.hz K (a p)) (fun p => Decouple25.hz K (a' p))) r)) := by
  have st' : PlanarCN.StepV K h ν (n2 K (k2v K kz r)) (a' r) (a r)
      (LerayProj.proj K (κ r) (emb K (k2v K kz r)) (Nl K l δ ι (fun p => emb K (k2v K kz p))
        (PlanarInv.sv K a a') (PlanarInv.sv K a a') r)) := by
    rw [← wt_n2 K kz r (hk r), emb_kv K kz r (hk r),
      nl_congr_k K l δ ι (fun p => emb K (k2v K kz p)) (kv K kz) _ _ (fun q => emb_kv K kz q (hk q)) r]
    exact st
  exact Decouple25.step_hz K l δ ι h ν (n2 K (k2v K kz r)) (κ r) (k2v K kz) a a' r st'

/-- n2·|x + y|² ≤ 2 n2|x|² + 2 n2|y|² for n2 ≥ 0. -/
theorem par_v (P : Cone K) (w : R) (hw : P.nn w) (x y : V3 R) :
    Le K P (K.mul w (dot3 K (add3 K x y) (add3 K x y)))
      (K.add (K.mul (K.add K.one K.one) (K.mul w (dot3 K x x))) (K.mul (K.add K.one K.one) (K.mul w (dot3 K y y)))) := by
  refine ⟨K.mul w (dot3 K (add3 K x (neg3 K y)) (add3 K x (neg3 K y))), P.nn_mul _ _ hw (PlanarCN.d3nn K P _), ?_⟩
  show K.add (K.mul w (K.add (K.add (K.mul (K.add x.x y.x) (K.add x.x y.x)) (K.mul (K.add x.y y.y) (K.add x.y y.y)))
        (K.mul (K.add x.z y.z) (K.add x.z y.z))))
      (K.mul w (K.add (K.add (K.mul (K.add x.x (K.neg y.x)) (K.add x.x (K.neg y.x)))
        (K.mul (K.add x.y (K.neg y.y)) (K.add x.y (K.neg y.y)))) (K.mul (K.add x.z (K.neg y.z)) (K.add x.z (K.neg y.z)))))
    = K.add (K.mul (K.add K.one K.one) (K.mul w (K.add (K.add (K.mul x.x x.x) (K.mul x.y x.y)) (K.mul x.z x.z))))
        (K.mul (K.add K.one K.one) (K.mul w (K.add (K.add (K.mul y.x y.x) (K.mul y.y y.y)) (K.mul y.z y.z))))
  generalize x.x = a
  generalize x.y = b
  generalize x.z = c
  generalize y.x = d
  generalize y.y = e
  generalize y.z = f
  lib_ring

/-- **Parallelogram for the planar enstrophy**: Z(b' + b) ≤ 2Z(b') + 2Z(b). -/
theorem zs_par (P : Cone K) (k2 : I → V2 R) (l : List I) (b b' : I → V3 R) :
    Le K P (Zs K k2 l (fun p => add3 K (b' p) (b p)))
      (K.add (K.mul (K.add K.one K.one) (Zs K k2 l b')) (K.mul (K.add K.one K.one) (Zs K k2 l b))) := by
  show Le K P (lsum K (fun r => K.mul (n2 K (k2 r)) (dot3 K (add3 K (b' r) (b r)) (add3 K (b' r) (b r)))) l)
    (K.add (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (n2 K (k2 r)) (dot3 K (b' r) (b' r))) l))
      (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (n2 K (k2 r)) (dot3 K (b r) (b r))) l)))
  rw [← ZPar.lsum_two K (K.add K.one K.one) (fun r => K.mul (n2 K (k2 r)) (dot3 K (b' r) (b' r)))
    (fun r => K.mul (n2 K (k2 r)) (dot3 K (b r) (b r))) l]
  exact ForceBound.lsum_le K P _ _ (fun r => par_v K P _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (b' r) (b r)) l

end Gen
end ZBridge

#print axioms ZBridge.emb_kv
#print axioms ZBridge.wt_n2
#print axioms ZBridge.hz_add
#print axioms ZBridge.lsum_congr
#print axioms ZBridge.ah_eq
#print axioms ZBridge.zh_eq
#print axioms ZBridge.nl_congr_k
#print axioms ZBridge.st_planar
#print axioms ZBridge.par_v
#print axioms ZBridge.zs_par
