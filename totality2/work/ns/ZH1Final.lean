/-
  ns/ZH1Final.lean — T37 map step 2½D-H1 (piece -4i, first part): for a run a_t of the 3D Galerkin scheme with
  integer modes of zero vertical part, the horizontal run b_t = hz a_t is a planar run (ZBridge.st_planar), so
    hstep    b_t satisfies the planar step hypothesis of PlanarGlobal
    zh_le    Z(hz(a_{t+1} + a_t)) ≤ 4 Z(b_0)                (parallelogram + planar_global)
    ah_sum   Σ_{t<T} hν A(b_t, b_{t+1}) ≤ Z(b_0)             (PlanarBudget.z_budget)
  the two inputs of the rate sum ZRate.rate_sum.
  Lean 4 core plus ns/ZBridge. Proofs by hand.
-/
import ns.ZBridge

namespace ZH1Final
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Embed2D PlanarCN PlanarGlobal PlanarBudget EnstGalerkin
  NormCompare DyadicSmallGlobal DyadicLarge ModeCount CubeCount GalerkinForce ZBridge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem hstep (l : List I) (kz : I → Mode) (hk : ∀ q, (kv K kz q).z = K.zero) (δ : I → I → I → R) (ι h ν : R)
    (κ : I → R) (a : Nat → I → V3 R)
    (st : ∀ t r, PlanarCN.StepV K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l δ ι (kv K kz)
        (fun p => add3 K (a (t + 1) p) (a t p)) (fun p => add3 K (a (t + 1) p) (a t p)) r))) :
    ∀ t r, PlanarCN.StepV K h ν (n2 K (k2v K kz r)) (Decouple25.hz K (a (t + 1) r)) (Decouple25.hz K (a t r))
      (LerayProj.proj K (κ r) (emb K (k2v K kz r)) (Nl K l δ ι (fun p => emb K (k2v K kz p))
        (PlanarInv.sv K (fun p => Decouple25.hz K (a t p)) (fun p => Decouple25.hz K (a (t + 1) p)))
        (PlanarInv.sv K (fun p => Decouple25.hz K (a t p)) (fun p => Decouple25.hz K (a (t + 1) p))) r)) :=
  fun t r => st_planar K l kz hk δ ι h ν κ (a t) (a (t + 1)) r (st t r)

/-- **The planar Z-term of the rate stays below 4 Z(b₀).** -/
theorem zh_le (h10 : K.one ≠ K.zero) (l : List I) (hl : ∀ r, r ∈ l) (kz : I → Mode) (hk : ∀ q, (kv K kz q).z = K.zero)
    (δ : I → I → I → R) (ι h ν : R) (κ : I → R) (a : Nat → I → V3 R) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ p, K.mul (κ p) (n2 K (k2v K kz p)) = K.one)
    (hκ' : ∀ r, K.mul (dot3 K (emb K (k2v K kz r)) (emb K (k2v K kz r))) (κ r) = K.one)
    (h0d : ∀ r, K.add (K.mul (a 0 r).x (k2v K kz r).x) (K.mul (a 0 r).y (k2v K kz r).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2v K kz p) (k2v K kz q) (k2v K kz r)))
    (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero)
    (st : ∀ t r, PlanarCN.StepV K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l δ ι (kv K kz)
        (fun p => add3 K (a (t + 1) p) (a t p)) (fun p => add3 K (a (t + 1) p) (a t p)) r))) (t : Nat) :
    Le K O.toCone (Zs K (k2v K kz) l (fun p => add3 K (Decouple25.hz K (a (t + 1) p)) (Decouple25.hz K (a t p))))
      (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (Zs K (k2v K kz) l (fun p => Decouple25.hz K (a 0 p)))) := by
  have g := fun t => planar_global K O h10 (k2v K kz) κ κ δ ι h ν (fun t p => Decouple25.hz K (a t p)) l hl hh hν hκ hκ'
    (fun _ => rfl) h0d hs1 hsw htri h2 h6 (hstep K l kz hk δ ι h ν κ a st) t
  have p := zs_par K O.toCone (k2v K kz) l (fun p => Decouple25.hz K (a t p)) (fun p => Decouple25.hz K (a (t + 1) p))
  have g1 : Le K O.toCone (Zs K (k2v K kz) l (fun p => Decouple25.hz K (a (t + 1) p)))
      (Zs K (k2v K kz) l (fun p => Decouple25.hz K (a 0 p))) := g (t + 1)
  have g0 : Le K O.toCone (Zs K (k2v K kz) l (fun p => Decouple25.hz K (a t p)))
      (Zs K (k2v K kz) l (fun p => Decouple25.hz K (a 0 p))) := g t
  revert p g1 g0
  generalize Zs K (k2v K kz) l (fun p => add3 K (Decouple25.hz K (a (t + 1) p)) (Decouple25.hz K (a t p))) = S
  generalize Zs K (k2v K kz) l (fun p => Decouple25.hz K (a (t + 1) p)) = Z1
  generalize Zs K (k2v K kz) l (fun p => Decouple25.hz K (a t p)) = Zt
  generalize Zs K (k2v K kz) l (fun p => Decouple25.hz K (a 0 p)) = Z0
  intro p g1 g0
  cases p with
  | intro d hd =>
    cases g1 with
    | intro d1 h1 =>
      cases g0 with
      | intro d0 h0 =>
        refine ⟨K.add d (K.add (K.mul (K.add K.one K.one) d1) (K.mul (K.add K.one K.one) d0)),
          O.nn_add _ _ hd.1 (O.nn_add _ _ (O.nn_mul _ _ (O.nn_add _ _ (PlanarInv.one_nn K O) (PlanarInv.one_nn K O)) h1.1)
            (O.nn_mul _ _ (O.nn_add _ _ (PlanarInv.one_nn K O) (PlanarInv.one_nn K O)) h0.1)), ?_⟩
        have e : K.add S (K.add d (K.add (K.mul (K.add K.one K.one) d1) (K.mul (K.add K.one K.one) d0)))
            = K.add (K.add (K.add S d) (K.mul (K.add K.one K.one) d1)) (K.mul (K.add K.one K.one) d0) := by lib_ring
        have e2 : K.add (K.add (K.add (K.mul (K.add K.one K.one) Z1) (K.mul (K.add K.one K.one) Zt))
              (K.mul (K.add K.one K.one) d1)) (K.mul (K.add K.one K.one) d0)
            = K.add (K.mul (K.add K.one K.one) (K.add Z1 d1)) (K.mul (K.add K.one K.one) (K.add Zt d0)) := by lib_ring
        rw [e, hd.2, e2, h1.2, h0.2]
        lib_ring

/-- **The dissipation sum of the horizontal run is at most its initial enstrophy.** -/
theorem ah_sum (h10 : K.one ≠ K.zero) (l : List I) (hl : ∀ r, r ∈ l) (kz : I → Mode) (hk : ∀ q, (kv K kz q).z = K.zero)
    (δ : I → I → I → R) (ι h ν : R) (κ : I → R) (a : Nat → I → V3 R) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ p, K.mul (κ p) (n2 K (k2v K kz p)) = K.one)
    (hκ' : ∀ r, K.mul (dot3 K (emb K (k2v K kz r)) (emb K (k2v K kz r))) (κ r) = K.one)
    (h0d : ∀ r, K.add (K.mul (a 0 r).x (k2v K kz r).x) (K.mul (a 0 r).y (k2v K kz r).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2v K kz p) (k2v K kz q) (k2v K kz r)))
    (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero)
    (st : ∀ t r, PlanarCN.StepV K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l δ ι (kv K kz)
        (fun p => add3 K (a (t + 1) p) (a t p)) (fun p => add3 K (a (t + 1) p) (a t p)) r))) (T : Nat) :
    Le K O.toCone
      (PlanarBudget.sumN K (fun t => K.mul (K.mul h ν) (Adiss K (k2v K kz) l (fun p => Decouple25.hz K (a t p))
        (fun p => Decouple25.hz K (a (t + 1) p)))) T)
      (Zs K (k2v K kz) l (fun p => Decouple25.hz K (a 0 p))) := by
  have b := z_budget K O h10 (k2v K kz) κ κ δ ι h ν (fun t p => Decouple25.hz K (a t p)) l hl hh hν hκ hκ'
    (fun _ => rfl) h0d hs1 hsw htri h2 h6 (hstep K l kz hk δ ι h ν κ a st) T
  refine ⟨Zs K (k2v K kz) l (fun p => Decouple25.hz K (a T p)),
    PlanarCN.lnn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)) (PlanarCN.d3nn K O.toCone _)) l, ?_⟩
  exact (K.add_comm _ _).trans b

end Gen
end ZH1Final

#print axioms ZH1Final.hstep
#print axioms ZH1Final.zh_le
#print axioms ZH1Final.ah_sum
